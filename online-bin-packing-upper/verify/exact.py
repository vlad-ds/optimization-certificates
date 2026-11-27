"""Verify AH scenario weights and strict-capacity multisets with rational arithmetic."""

from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
from bisect import bisect_left
import argparse
import os

if not __debug__:
    raise RuntimeError("exact checks require Python assertions")

ONE, HALF, THIRD = F(1), F(1, 2), F(1, 3)
RESERVES = {1: F(17, 60), 2: ONE}


def read(path):
    return [line.split() for line in Path(path).read_text().splitlines()]


def model(bounds, shares, bands):
    b = [F(value) for j, value in read(bounds)]
    assert all(int(j) == i for i, (j, _) in enumerate(read(bounds)))
    assert b[:2] == [ONE, HALF] and THIRD in b and b[-1] > 0
    assert all(h > l for h, l in zip(b, b[1:]))
    p = defaultdict(dict)
    for j, i, alpha in read(shares):
        j, i = int(j), int(i)
        assert i not in p[j]
        p[j][i] = F(alpha)
    end = len(b)
    assert set(p) == set(range(2, end + 1))
    cuts = {F(0), *b[1:]}
    for j, row in p.items():
        assert (
            all(i > 0 and q > 0 for i, q in row.items()) and sum(row.values()) == 1
        ), "reserve balance"
        if j == end:
            assert set(row) == set(RESERVES)
        if j <= b.index(THIRD):
            assert 2 in row
        for i in row:
            vol = RESERVES[i] if j == end else i * b[j - 1]
            assert 0 < vol <= 1
            cuts.add(min(vol, 1 - vol))
    # A band ends at hi. The lowest band uses the volume closing rule.
    edges = sorted({b[-1], *(F(z[0]) for z in read(bands))}) if bands else [b[-1]]
    assert 0 < edges[0] and edges[-1] == b[-1]
    avg = []
    for lo, hi in zip([F(0)] + edges, edges):
        loads = {
            i: (cap - hi if not lo or hi <= F(1, 100) else (cap // hi) * lo)
            for i, cap in RESERVES.items()
        }
        assert min(loads.values()) > 0
        avg.append(sum(q * loads[i] for i, q in p[end].items()))
    return b, p, sorted(cuts), min(avg)


def tiny_layers(m, bands):
    if not bands:
        return [(F(0), m[3])]
    b, p, _, _ = m
    edges = [F(row[0]) for row in read(bands)] + [b[-1]]
    assert all(x < y for x, y in zip([F(0)] + edges, edges))
    layers = []
    for lo, hi in zip([F(0)] + edges, edges):
        nf = not lo or hi <= F(1, 100)
        fill = sum(
            q * ((cap - hi) if nf else lo * (cap // hi))
            for i, q in p[len(b)].items()
            for cap in [RESERVES[i]]
        )
        if not layers or hi <= F(1, 100) or lo == F(1, 100):
            layers.append([lo, fill])
        else:
            layers[-1][1] = min(layers[-1][1], fill)
    for j in range(1, len(layers)):
        layers[j][1] = min(layers[j][1], layers[j - 1][1])
    return layers


def additive_bound(m, band_count):
    """Uniform ceiling from the class deficits in AH Lemmas 15, 16 and Corollary 23."""
    b, p, _, _ = m
    last_large = b.index(THIRD)
    base = 6 * (last_large - 1 + band_count)
    base += sum((1 + max(p[j])) * len(p[j]) for j in range(last_large + 1, len(b)))
    special = F(0)
    for j in range(2, last_large + 1):
        a, d = p[j].get(1, F(0)), p[j][2]
        if a:
            lam = 5 * a / d + 5
            special = max(special, 2 * lam + 8 + lam / a)
        else:
            special = max(special, F(3))
    return base - (-special // 1)


def weights(m, low, high, u, v, w):
    b, p, cuts, usable = m
    end = len(b)
    k = bisect_left([-z for z in b], -low)
    large = k <= b.index(THIRD)
    assert 0 <= u <= v <= 1 and 0 <= w <= 1
    if large:
        a = p[k].get(1, 0)
        d = p[k][2]
        assert u * (1 + d) + w * a >= 1, "regular singleton"
        assert u * d + v >= 1, "convenient pair"
        assert a * v + 2 * d * u + (1 - w) * d >= 1, "matched pair"
    else:
        assert u == v == 0
    unit = [(HALF, w)]
    gap = []
    for j in range(2, end + 1):
        if j == k and large:
            unit.append((low, v))
            if b[j] < low:
                unit.append((b[j], u))
            gap.append((b[j], u))
            continue
        row = p[j]
        num = F(0)
        for i, q in row.items():
            vol = RESERVES[i] if j == end else i * b[j - 1]
            if vol > HALF:
                required = 1 if vol >= 1 - low else w
            else:
                required = 1 - w if vol <= low else 1
            num += q * required
        if j == end:
            density = num / usable
        else:
            item = (b[j], num / sum(i * q for i, q in row.items()))
            unit.append(item)
            if j >= k:
                gap.append(item)
    assert 0 <= density <= 2
    return density, unit, gap


def price(items, cap, density, minimum_sand=F(0), incumbent=F(0)):
    # Drop items which can be replaced by a smaller one with greater surplus.
    best = F(0)
    entries = []
    for size, profit in sorted(
        ((s, v - s * density) for s, v in items if s < cap), key=lambda x: (x[0], -x[1])
    ):
        if profit > best:
            entries.append((profit / size, size, profit))
            best = profit
    entries.sort(reverse=True)
    # The caller already attained this total in a different family of the
    # same scenario. Its use here preserves the maximum across families.
    best = max(F(0), incumbent - cap * density)

    def walk(j, space, gain):
        nonlocal best
        best = max(best, gain)
        while j < len(entries):
            rate, s, value = entries[j]
            if gain + space * rate <= best:
                return
            count = -(-space // s) - 1  # largest multiple strictly below space
            for n in range(count, 0, -1):
                walk(j + 1, space - n * s, gain + n * value)
            j += 1

    walk(0, cap - minimum_sand, F(0))
    return cap * density + best


def check(m, rows, alter=False, layers=None):
    ends = [rows[0][0]] + [r[1] for r in rows]
    assert ends[0] == 0 and ends[-1] == HALF and set(m[2]).issubset(ends)
    assert all(x == ends[i] and x < y for i, (x, y, *_) in enumerate(rows))
    for low, high, u, v, w in rows:
        rho, unit, gap = weights(m, low, high, u, v, w)
        if alter:
            unit[0] = (HALF, F(2))
        maximum = F(0)
        for room, fill in reversed(layers or [(F(0), m[3])]):
            for offset, cap, items in ((0, ONE, unit), (1, high, gap)):
                if room < cap:
                    maximum = offset + price(
                        items, cap, rho * m[3] / fill, room, maximum - offset
                    )
        yield maximum, low, high


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for key in ["bounds", "shares", "duals", "target"]:
        parser.add_argument(key)
    parser.add_argument("--bands")
    parser.add_argument("--alter-weight", action="store_true")
    args = parser.parse_args()
    m = model(args.bounds, args.shares, args.bands)
    rows = [tuple(map(F, row)) for row in read(args.duals)]
    values = []
    target = F(args.target)
    for result in check(m, rows, args.alter_weight, tiny_layers(m, args.bands)):
        if result[0] > target:
            raise SystemExit(f"target exceeded on ({result[1]}, {result[2]})")
        values.append(result)
    if os.environ.get("VERIFY_TRACE"):
        Path(os.environ["VERIFY_TRACE"]).write_text(
            "".join(f"{x} {y} {q}\n" for q, x, y in values)
        )
    worst = max(values)
    print("scenarios", len(rows), "maximum", *worst)
    print(
        "additive constant",
        additive_bound(m, 1 + (len(read(args.bands)) if args.bands else 0)),
    )
