"""Exact item-by-item reference implementation of stratified Advanced Harmonic."""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction as F
from pathlib import Path
from random import Random
import sys
from exact import additive_bound, tiny_layers, model, read, weights, HALF, THIRD


@dataclass(eq=False)
class Container:
    cls: int
    kind: int
    volume: F
    state: str
    load: F = F(0)
    count: int = 0
    bin: int = -1

    def add(self, s):
        self.load += s
        self.count += 1
        assert self.load <= self.volume


class Packing:
    def __init__(self, m, bands, duals):
        self.m = m
        self.b, self.p, self.cuts, self.usable, self.reserves = m
        self.neg_bounds = [-v for v in self.b]
        self.large = self.b.index(THIRD)
        self.end = len(self.b)
        self.bands = bands + [self.b[-1]]
        self.duals = duals
        self.counts = defaultdict(Counter)
        self.open = {}
        self.declared = defaultdict(list)
        self.bins = []
        self.single = {}
        self.items = []

    def choose(self, condition, best=False):
        pool = (c for c in self.single.values() if condition(c))
        return (
            max(pool, key=lambda c: c.volume, default=None)
            if best
            else next(pool, None)
        )

    def place(self, c, friend):
        if friend is None:
            c.bin = len(self.bins)
            self.bins.append([c])
            self.single[c.bin] = c
        else:
            assert friend.bin in self.single and c.volume + friend.volume <= 1
            assert (friend.volume > HALF) != (c.volume > HALF)
            c.bin = friend.bin
            self.bins[c.bin].append(c)
            del self.single[c.bin]
            if friend.state == "temporary":
                friend.state = "regular"

    def quota(self, j):
        counts = self.counts[j]
        return int(sum(counts.values()) * self.p[j][2]) - counts[2]

    def promote(self, c, state):
        assert c.state == "temporary"
        c.kind = 2
        c.volume = 2 * self.b[c.cls - 1]
        c.state = state
        self.counts[c.cls][1] -= 1
        self.counts[c.cls][2] += 1
        if state == "declared":
            self.declared[c.cls].append(c)

    def ordinary(self, s, j):
        end = self.end
        band = bisect_left(self.bands, s) if j == end else None
        key = (j, band)
        cc = self.counts[key]
        c = self.open.get(key)
        if c is None:
            i = next(
                i for i, q in sorted(self.p[j].items()) if cc[i] <= q * sum(cc.values())
            )
            cap = self.reserves[i] if j == end else i * self.b[j - 1]
            c = Container(j, i, cap, "ordinary")
            if cap > HALF:
                friend = self.choose(
                    lambda a: a.volume <= 1 - cap and a.state != "temporary"
                )
                if friend is None:
                    friend = self.choose(
                        lambda a: a.volume <= 1 - cap and a.state == "temporary", True
                    )
            else:
                friend = self.choose(lambda a: HALF < a.volume <= 1 - cap)
                if friend is None:
                    friend = self.choose(
                        lambda a: (
                            a.state == "temporary"
                            and 2 * self.b[a.cls - 1] <= 1 - cap
                            and self.quota(a.cls) > 0
                        ),
                        True,
                    )
                    if friend:
                        self.promote(friend, "declared")
            self.place(c, friend)
            cc[i] += 1
            self.open[key] = c
        c.add(s)
        if j < end:
            closed = c.count == c.kind
        elif band == 0 or self.bands[band] <= F(1, 100):
            closed = c.load > c.volume - self.bands[band]
        else:
            closed = c.count == c.volume // self.bands[band]
        if closed:
            del self.open[key]
        return c

    def add(self, s):
        assert 0 < s <= 1
        j = bisect_right(self.neg_bounds, -s)
        if j == 1:
            c = Container(j, 1, s, "huge")
            self.place(c, self.choose(lambda a: a.volume <= 1 - s, True))
            c.add(s)
        elif j > self.large:
            c = self.ordinary(s, j)
        elif self.declared[j]:
            c = self.declared[j].pop()
            c.add(s)
            c.state = "regular"
        elif self.quota(j) == 0:
            friend = self.choose(lambda a: HALF < a.volume <= 1 - s, True)
            c = Container(j, 1, s, "regular" if friend else "temporary")
            self.place(c, friend)
            self.counts[j][1] += 1
            c.add(s)
        else:
            assert self.quota(j) > 0
            vol = 2 * self.b[j - 1]
            friend = self.choose(lambda a: a.volume <= 1 - vol)
            temp = (
                None
                if friend
                else self.choose(lambda a: a.cls == j and a.state == "temporary", True)
            )
            if temp:
                c = temp
                self.promote(c, "regular")
            else:
                c = Container(j, 2, vol, "declared")
                self.declared[j].append(c)
                self.place(c, friend)
                self.counts[j][2] += 1
            c.add(s)
        bin_ = self.bins[c.bin]
        assert sum(a.load for a in bin_) <= sum(a.volume for a in bin_) <= 1
        self.items.append((j, s))

    def audit(self):
        b = self.b
        end = self.end
        minneg = min(
            (c.volume for c in self.single.values() if c.volume <= HALF), default=HALF
        )
        maxgap = max(
            (1 - c.volume for c in self.single.values() if c.volume > HALF),
            default=F(0),
        )
        assert maxgap < minneg
        # Rational threshold strictly between the margins, avoiding all scenario cuts.
        t = (maxgap + minneg) / 2
        boundaries = {r[0] for r in self.duals} | {HALF}
        while t in boundaries:
            t = (maxgap + t) / 2
        x, y, u, v, w = next(r for r in self.duals if r[0] < t < r[1])
        rho, _, _ = weights(self.m, x, y, u, v, w)
        k = bisect_left(self.neg_bounds, -x)
        total = F(0)
        allowance = F(0)
        for j, s in self.items:
            if j == 1:
                weight = 1 if s >= 1 - t else w
            elif j == k and k <= self.large:
                weight = u if s <= t else v
            elif j == end:
                fill = next(fill for lo, fill in reversed(self.layers) if lo < s)
                weight = rho * self.usable * s / fill
            else:
                row = self.p[j]
                den = sum(i * q for i, q in row.items())

                def credit(i):
                    vol = i * b[j - 1]
                    if i == 1 and j <= self.large:
                        vol = s
                    return (
                        (1 if vol >= 1 - t else w)
                        if vol > HALF
                        else (1 - w if vol <= t else 1)
                    )

                weight = sum(q * credit(i) for i, q in row.items()) / den
            total += weight
        for j in {j for j, s in self.items if 2 <= j <= self.large}:
            cc = self.counts[j]
            n = sum(cc.values())
            d = self.p[j][2]
            a = 1 - d
            assert 0 <= d * n - cc[2] <= 2 and len(self.declared[j]) <= 4
            if j == k:
                allowance += 14
            else:
                allowance += 6
        for (j, band), cc in (
            (key, cc) for key, cc in self.counts.items() if isinstance(key, tuple)
        ):
            n = sum(cc.values())
            z = len(self.p[j])
            assert all(cc[i] - n * q <= 1 for i, q in self.p[j].items())
            allowance += 3 * z if j == end else z + max(self.p[j]) * z
        assert len(self.bins) <= total + allowance
        assert sum(c.count for bin_ in self.bins for c in bin_) == len(self.items)
        assert sum(c.load for bin_ in self.bins for c in bin_) == sum(
            s for j, s in self.items
        )
        return len(self.items), len(self.bins), total, allowance


def run():
    bounds, shares, duals = sys.argv[1:4]
    bandfile = sys.argv[4]
    m = model(bounds, shares, bandfile)
    rows = [tuple(map(F, r)) for r in read(duals)]
    bands = [F(z[0]) for z in read(bandfile)]
    b = m[0]
    rng = Random(4937)
    eps = F(1, 10**8)
    harmonic = [F(1, k) + eps for k in [43, 7, 3, 2] for i in range(384)]
    mixed = [
        rng.choice([F(1, 2), F(3, 7), F(1, 3), F(1, 6), F(1, 43), F(17, 780)])
        + rng.choice([-eps, 0, eps])
        for _ in range(2800)
    ]
    random = [F(rng.randrange(1, 10001), 10000) for _ in range(2000)]
    tiny = [
        rng.choice(bands or [b[-1], b[-1] / 2, b[-1] / 8]) + rng.choice([0, eps, -eps])
        for _ in range(2300)
    ]
    endpoints = [s for x in b + bands for s in [x - eps, x, x + eps] if 0 < s <= 1] * 2

    # Table 6, first three fixed inputs, with exact finite sand and known OPT.
    def table_six(counts, copies=48):
        pattern = [
            F(1, k) + eps
            for k, number in zip((2, 3, 4, 7), counts)
            for _ in range(number)
        ]
        sand = (1 - sum(pattern)) / 64
        assert 0 < sand <= b[-1]
        return sorted(pattern * copies) + [sand] * (64 * copies)

    witness = [
        (int(z[1]), F(z[4]))
        for z in read("results/feasible-bin.txt")
        if z[0] == "multiplicity"
    ]
    assert sum(n * size for n, size in witness) == 1
    binding = [size for n, size in witness for _ in range(64 * n)]
    for name, items in [
        ("harmonic phases", harmonic),
        ("v2 binding phases (OPT=64)", binding),
        ("HvS table 6 row 1 (OPT=48)", table_six((0, 0, 3, 1))),
        ("HvS table 6 row 2 (OPT=48)", table_six((1, 1, 0, 0))),
        ("HvS table 6 row 3 (OPT=48)", table_six((1, 1, 0, 1))),
        (
            "v1 binding phases",
            [F(1, 4) + eps] * 240
            + [F(1, 43) + eps] * 800
            + [F(3, 344) - 7 * eps] * 160,
        ),
        (
            "Heydrich-van Stee sizes ascending",
            [F(1, k) + eps for k in [7, 4, 3, 2] for _ in range(360)],
        ),
        (
            "Heydrich-van Stee sizes descending",
            [F(1, k) + eps for k in [2, 3, 4, 7] for _ in range(360)],
        ),
        ("threshold stress", mixed),
        ("uniform", random),
        ("tiny bands", tiny),
        ("endpoints", endpoints),
        ("reverse endpoints", endpoints[::-1]),
    ]:
        a = Packing(m, bands, rows)
        a.layers = tiny_layers(m, bandfile)
        for index, s in enumerate(items, 1):
            a.add(s)
            if index & (index - 1) == 0:
                _, _, _, partial = a.audit()
                assert partial <= additive_bound(m, len(bands) + 1)
        n, bins, W, C = a.audit()
        assert C <= additive_bound(m, len(bands) + 1)
        if "(OPT=" in name:
            known = int(name.split("(OPT=")[1][:-1])
            assert sum(items) == known
            if name.startswith("HvS"):
                assert len(items) % known == 0
            assert bins >= known
        if name == "harmonic phases":
            assert sum(F(1, k) + eps for k in (2, 3, 7, 43)) <= 1
            assert sum(item > HALF for item in items) == 384
            name += " (OPT=384)"
        print(
            name,
            n,
            "items",
            bins,
            "bins",
            "weight floor",
            W // 1,
            "additive allowance ceiling",
            -(-C // 1),
        )

    # Section 8 binary adversary. Complement arrivals are adapted to AH's
    # observed opener count, independent of the paper's red/blue taxonomy.
    a = Packing(m, bands, rows)
    a.layers = tiny_layers(m, bandfile)
    for _ in range(128):
        a.add(F(1, 4) + eps)
    lo, hi = F(1, 3), F(1, 3) + eps
    opened = []
    reused = []
    for _ in range(384):
        size = (lo + hi) / 2
        before = len(a.bins)
        a.add(size)
        if len(a.bins) > before:
            hi = size
            opened.append(size)
        else:
            lo = size
            reused.append(size)
    pivot = (lo + hi) / 2
    assert opened and reused and max(reused) < pivot < min(opened)
    for _ in reused:
        a.add(1 - pivot)
    n, bins, W, C = a.audit()
    print(
        "HvS adaptive opener/complement",
        n,
        "items",
        bins,
        "bins",
        "weight floor",
        W // 1,
        "additive allowance ceiling",
        -(-C // 1),
    )

    legacy_bands = "inputs/v1/bands"
    old = model("inputs/v1/bounds", "inputs/v1/proportions", legacy_bands)
    cuts = [F(z[0]) for z in read(legacy_bands)]
    old_rows = [tuple(map(F, r)) for r in read("inputs/v1/duals")]
    old_packing = Packing(old, cuts, old_rows)
    old_packing.layers = tiny_layers(old, legacy_bands)
    for edge in cuts + [old[0][-1]]:
        for s in (edge - eps, edge, edge + eps):
            for _ in range(28):
                old_packing.add(s)
    n, bins, W, C = old_packing.audit()
    assert (
        len({band for (j, band) in old_packing.open if j == len(old[0])})
        <= len(cuts) + 1
    )
    used_pools = {
        key[1]
        for key in old_packing.counts
        if isinstance(key, tuple) and key[0] == len(old[0])
    }
    assert len(used_pools) == len(cuts) + 1
    print(
        "v1 tiny calibration",
        len(used_pools),
        "pools",
        n,
        "items",
        bins,
        "bins",
        "weight floor",
        W // 1,
        "additive allowance ceiling",
        -(-C // 1),
    )


if __name__ == "__main__":
    run()
