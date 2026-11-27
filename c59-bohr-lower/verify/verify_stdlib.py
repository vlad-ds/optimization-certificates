"""Exact standalone verifier. Default encloses every exact rational LDL pivot using integer interval arithmetic.
Use --bareiss for unrounded fraction-free elimination. No third-party modules."""

import json, sys, time
from math import isqrt, lcm
from fractions import Fraction as F


def require(condition, message):
    if not condition:
        raise ValueError(message)


def positive(A, literal=False):
    n = len(A)
    require(
        all(A[i][j] == A[j][i] for i in range(n) for j in range(i)), "asymmetric LMI"
    )
    if literal:
        # Scale the two diagonal blocks first. Positive diagonal congruence
        # clears the remaining cross-block denominators without unnecessarily
        # inflating the first group of leading minors.
        split = n // 2
        den = lcm(
            *(
                A[i][j].denominator
                for i in range(n)
                for j in range(n)
                if (i < split) == (j < split)
            )
        )
        cross = lcm(*((den * x).denominator for row in A[:split] for x in row[split:]))
        factors = [1] * split + [cross] * (n - split)
        M = [
            [int(x * den * factors[i] * factors[j]) for j, x in enumerate(row)]
            for i, row in enumerate(A)
        ]
        prev = 1
        for k in range(n):
            pivot = M[k][k]
            require(pivot > 0, f"nonpositive Bareiss pivot {k}")
            # The Sylvester identity makes every Bareiss division exact. Do
            # many divisions by this pivot via one modular inverse. Each
            # numerator has absolute value < 2^(2*b+1), so the signed
            # quotient is unique in the selected residue class.
            b = max(abs(x).bit_length() for i in range(k, n) for x in M[i][i:])
            bits = max(2, 2 * b + 4 - prev.bit_length())
            modulus = 1 << bits
            mask = modulus - 1
            half = modulus // 2
            twos = (prev & -prev).bit_length() - 1
            inverse = pow(prev >> twos, -1, modulus)
            for i in range(k + 1, n):
                edge = M[k][i]
                numerators = (pivot * v - edge * w for v, w in zip(M[i][i:], M[k][i:]))
                M[i][i:] = [
                    ((((z >> twos) & mask) * inverse + half) & mask) - half
                    for z in numerators
                ]
            prev = pivot
        return
    # Midpoint-radius balls on the integer grid 2^-bits. The bound on
    # |a*b/p - A*B/P| below is evaluated entirely as integer inequalities.
    scale = 1 << (160 + 2 * n)
    M = [[round(x * scale) for x in row] for row in A]
    E = [[int(x * scale != m) for x, m in zip(row, mrow)] for row, mrow in zip(A, M)]
    for k in range(n):
        p = M[k][k]
        e = E[k][k]
        require(p > e, f"LDL pivot {k} not certified positive")
        for i in range(k + 1, n):
            a = M[k][i]
            f = E[k][i]
            for j in range(i, n):
                b = M[k][j]
                g = E[k][j]
                q = a * b // p
                # |ab/p-q|<1 in grid units. For the true centers
                # A,B,P, |AB/P-q| <= (|ab-qp|+|a|g+|b|f+fg+|q|e)/(p-e).
                err = (
                    a * b
                    - q * p
                    + abs(a) * g
                    + abs(b) * f
                    + f * g
                    + abs(q) * e
                    + p
                    - e
                    - 1
                ) // (p - e)
                M[i][j] -= q
                E[i][j] += err


def run(path, bareiss=False, pool=None):
    pending = []

    def check(matrix):
        if pool is None:
            positive(matrix, bareiss)
        else:
            pending.append(pool.submit(positive, matrix, bareiss))
            if len(pending) >= 2 * workers:
                pending.pop(0).result()

    with open(path) as stream:
        d = json.load(stream)
    K = d["K"]
    r = F(d["r"])
    B = F(d["B"])
    den = d["scale"]
    require(
        type(K) == int
        and K >= 2
        and type(den) == int
        and den > 0
        and 0 < r < 1
        and B > 0,
        "invalid header",
    )
    I = [(a, k - a) for k in range(K + 1) for a in range(k, -1, -1)]
    N = len(I)
    perm = [I.index((b, a)) for a, b in I]

    def read(a):
        require(
            len(a) == N
            and all(len(row) == N and all(type(x) == int for x in row) for row in a),
            "bad matrix",
        )
        return [[F(x, den) for x in row] for row in a]

    def invariant(a, b):
        require(
            all(a[i][j] == b[perm[i]][perm[j]] for i in range(N) for j in range(N)),
            "swap mismatch",
        )

    def blank(a):
        require(
            not any(a[0]) and not any(row[0] for row in a),
            "nonzero reserved column or row",
        )

    z = read(d["Z0"])
    blank(z)
    invariant(z, z)
    require(
        all(z[i][j] == z[j][i] for i in range(N) for j in range(N)), "Z0 not symmetric"
    )
    z[0][0] = -B / 2
    z[0][1] = z[1][0] = z[0][2] = z[2][0] = r / 2
    require(
        len(d["Z"]) == N - 3
        and all(
            len(d[t]) == 2 and all(len(h) == N - 3 for h in d[t]) for t in ["P", "Q"]
        ),
        "bad block count",
    )
    mode = d.get("tail", "elementary")
    require(mode in ("elementary", "newman"), "tail mode")
    offset = int(mode == "elementary")
    sc = 10**24
    M = 52
    T = sum(2 * F(isqrt((n + offset) * sc**2) + 1, sc) * r**n for n in range(K + 1, M))
    T += 2 * r**M * (M + 1 - M * r) / (1 - r) ** 2
    T = F(-((-T * 10**16) // 1), 10**16)
    require(B + T < 1, "tail budget exceeded")
    for axis in (0, 1):
        up = [
            I.index((a + (axis == 0), b + (axis == 1))) if a + b < K else None
            for a, b in I
        ]

        def diff(a):
            return [
                [
                    (a[x][y] if x is not None and y is not None else 0) - a[i][j]
                    for j, y in enumerate(up)
                ]
                for i, x in enumerate(up)
            ]

        base = diff(z)
        diagonal_cost = sum(
            block[0][0] for label in ("P", "Q") for block in d[label][axis]
        )
        require(base[0][0] > F(diagonal_cost, den), "nonpositive main diagonal")
        for m in range(3, N):
            raw = d["Z"][m - 3]
            invariant(raw, d["Z"][perm[m] - 3])
            a = read(raw)
            require(
                not any(a[0])
                and all(
                    row[0] == (F(1, 2) if i == m else 0) for i, row in enumerate(a)
                ),
                "Z border",
            )
            p, q = [read(d[t][axis][m - 3]) for t in ["P", "Q"]]
            for t in ["P", "Q"]:
                invariant(d[t][axis][m - 3], d[t][1 - axis][perm[m] - 3])
            u = [[x * r ** sum(I[m]) for x in row] for row in diff(a)]
            cube = [i + j for i, j in zip(p, u)] + [
                list(i) + j for i, j in zip(zip(*u), q)
            ]
            check(cube)
            for i in range(N):
                for j in range(N):
                    base[i][j] -= p[i][j] + q[i][j]
        check(base)
    for future in pending:
        future.result()
    print(
        f"PASS K={K} r={r} cubes={2 * (N - 3)} mains=2 B={B} tail<={T} slack>={1 - B - T} elapsed={time.monotonic() - START:.3f}s"
    )


if __name__ == "__main__":
    START = time.monotonic()
    import argparse
    from concurrent.futures import ProcessPoolExecutor

    parser = argparse.ArgumentParser()
    parser.add_argument("certificate")
    parser.add_argument("--bareiss", action="store_true")
    parser.add_argument("--jobs", type=int, choices=range(1, 7), default=1)
    options = parser.parse_args()
    workers = options.jobs
    if workers == 1:
        run(options.certificate, options.bareiss)
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            run(options.certificate, options.bareiss, pool)
