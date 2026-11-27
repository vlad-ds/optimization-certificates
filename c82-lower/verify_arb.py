"""Prove the bound in a C82F1 certificate with real and complex balls."""

import sys
from functools import lru_cache
from math import comb, gcd
from flint import arb, acb, arb_poly, acb_poly, fmpq, fmpz_poly, fmpq_poly, ctx

ctx.prec = 256
ctx.threads = 1
PI = arb.pi()


def require(test, reason):
    if not test:
        raise ValueError(reason)


def read_certificate(path):
    with open(path, encoding="ascii") as f:
        data = iter(f.read().split())
    require(next(data) == "C82F1", "format")

    def integer():
        return int(next(data))

    den, target, n, first, last, count, k = [integer() for _ in range(7)]
    require(den > 0 and target > 0 and (first, last) == (0, 1), "range or denominator")
    require(
        6 <= n <= 196608 and n % 6 == 0 and 0 <= k <= 4096 and 1 <= count <= 64,
        "dimensions",
    )
    polys, weights, seen = [], [], set()
    budget = 0
    for _ in range(count):
        weight, d = integer(), integer()
        require(weight > 0 and 1 <= d <= 40, "weight or degree")
        q = tuple(integer() for _ in range(d + 1))
        require(
            q[-1] > 0 and gcd(*q) == 1 and q not in seen,
            "primitive distinct polynomial",
        )
        seen.add(q)
        budget += weight * d
        polys.append(q)
        weights.append(arb(fmpq(weight, den)))
    moments = [integer() for _ in range(k + 1)]
    require(next(data, None) is None, "trailing data")
    require((k and moments[0] > 0) or (k == 0 and moments[0] == 0), "mass")
    require(budget + moments[0] < den, "degree budget")
    return (
        n,
        arb(fmpq(target, den)),
        polys,
        weights,
        [arb(fmpq(i, den)) for i in moments],
    )


def norm_poly(q):
    # On the unit circle |R(z)|^2 is an even Laurent polynomial.
    R = fmpz_poly(list(q))(fmpz_poly([0, 1, -1])).coeffs()
    d = len(R) - 1
    S = fmpz_poly([2, -1])
    old, cur = fmpz_poly([2]), S
    out = fmpz_poly([sum(v * v for v in R)])
    for j in range(1, d + 1):
        out += cur * sum(a * b for a, b in zip(R, R[j:]))
        old, cur = cur, S * cur - old
    return fmpq_poly(out)


def main(path):
    n, target, qs, c, a = read_certificate(path)
    L, k = a[0], len(a) - 1
    h = PI / n
    norm = [norm_poly(q) for q in qs]

    @lru_cache(maxsize=1024)
    def translated(j, cell):
        p = norm[j](fmpq_poly([fmpq(cell, 64), 1]))
        return tuple(
            arb_poly(v) for v in [p, p.derivative(), p.derivative().derivative()]
        )

    t = [h * i for i in range(n + 1)]
    roots = [acb(0, x).exp() for x in t]
    s = [2 - 2 * z.real for z in roots]

    def height(z):
        return abs(1 - z).max(arb(1)).log()

    b = [height(z) for z in roots]
    curvature = arb(4)
    energy = arb(0)
    if k:

        def cosine_fft(coefs):
            pad = [acb(0)] * (2 * n - len(coefs))
            return [z.real for z in acb.dft(list(coefs) + pad)[: n + 1]]

        coef = [arb(0)] + [a[j] / j for j in range(1, k + 1)]
        direct = cosine_fft(coef)
        density = cosine_fft([L] + [2 * v for v in a[1:]])
        # Rectangular splitting bounds dependency growth even on |v|=1.
        chunks = [acb_poly(coef[j : j + 16]) for j in range(0, k + 1, 16)]
        samples = []
        for i, z in enumerate(roots):
            y = 1 - z if 3 * i <= n else 1 / (1 - z)
            y16 = y**16
            acc = acb(0)
            for p in reversed(chunks):
                acc = acc * y16 + p(y)
            potential = L * b[i] - direct[i] - acc.real
            samples.append(potential * density[i])
            b[i] -= potential
        sim = (
            samples[0]
            + samples[-1]
            + 4 * sum(samples[1:-1:2])
            + 2 * sum(samples[2:-1:2])
        ) / (3 * n)
        H = [
            (L if r == 0 else arb(0))
            + 2 * sum(abs(a[j]) * j**r for j in range(1, k + 1))
            for r in range(5)
        ]
        V = [
            L * (2 * r + 1) ** r
            + sum(abs(coef[j]) * (j**r + (j + 2 * r) ** r) for j in range(1, k + 1))
            for r in range(5)
        ]
        fourth = sum(comb(4, r) * H[r] * V[4 - r] for r in range(5))
        energy = (sim - fourth * h**4 / 12) / (2 * L)
        curvature += V[2]
    # For the whole original angular panel, the smooth part exceeds its chord
    # minus this error. Its lower affine function can be bisected exactly.
    err = curvature * h * h / 8
    leaves = 0

    def certify(t0, t1, s0, s1, b0, b1, depth):
        nonlocal leaves
        span = s0.union(s1)
        cell = int(float(span.mid()) * 64)
        x = span - arb(fmpq(cell, 64))
        width = t1 - t0
        hi = arb(0)
        dd = arb(0)
        chord = True
        l0, l1 = b0, b1
        for j, weight in enumerate(c):
            p, dp, d2p = translated(j, cell)
            val = p(x)
            up = val.upper()
            require(up > 0, "invalid norm enclosure")
            hi += weight * up.log() / 2
            if chord:
                if val > 0:
                    slope = abs(dp(x)) / val
                    dd += (
                        weight
                        * (4 * abs(d2p(x)) / val + 2 * slope + 4 * slope * slope)
                        / 2
                    )
                    v0 = p(s0 - arb(fmpq(cell, 64))).upper()
                    v1 = p(s1 - arb(fmpq(cell, 64))).upper()
                    if v0 > 0 and v1 > 0:
                        l0 -= weight * v0.log() / 2
                        l1 -= weight * v1.log() / 2
                    else:
                        chord = False
                else:
                    chord = False
        if min(b0.lower(), b1.lower()) - hi > target or (
            chord and min(l0.lower(), l1.lower()) - dd * width * width / 8 > target
        ):
            leaves += 1
            return
        require(depth < 36, "unresolved or false height bound")
        mid = (t0 + t1) / 2
        sm = 2 - 2 * mid.cos()
        if k:
            bm = (b0 + b1) / 2
        else:
            # For the pure-polynomial cases refresh the base height per child.
            child_err = 4 * (width / 2) ** 2 / 8
            bm = sm.max(arb(1)).log() / 2 - child_err
            b0 = s0.max(arb(1)).log() / 2 - child_err
            b1 = s1.max(arb(1)).log() / 2 - child_err
        certify(t0, mid, s0, sm, b0, bm, depth + 1)
        certify(mid, t1, sm, s1, bm, b1, depth + 1)

    for i in range(n):
        certify(
            t[i],
            t[i + 1],
            s[i],
            s[i + 1],
            b[i] + energy - err,
            b[i + 1] + energy - err,
            0,
        )
    print("Arb PASS", path, "target", target.str(12), "panels", leaves, flush=True)


if __name__ == "__main__":
    try:
        main(sys.argv[1])
    except (ValueError, StopIteration, OverflowError) as e:
        print("Arb REJECT", e, file=sys.stderr)
        sys.exit(1)
