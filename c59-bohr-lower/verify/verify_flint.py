"""Independent expanded checker. Integer characteristic polynomials plus an Arb witness-family bound."""

import json, sys, time
from math import lcm
from flint import arb, acb, ctx, fmpz_mat, fmpq as Q


def insist(ok, msg):
    if not ok:
        raise ValueError(msg)


def rat(s):
    n, sep, d = s.partition("/")
    return Q(int(n), int(d) if sep else 1)


def pd(M):
    insist(M == M.transpose(), "matrix asymmetric")
    poly = M.charpoly()
    # Real symmetry gives reality of all roots. The sign rule excludes roots <=0.
    insist(
        all(((-1) ** (M.nrows() - j)) * v > 0 for j, v in enumerate(poly)),
        "characteristic polynomial sign",
    )


def witness(K, r, B):
    # Issue 390 convention. Certify the whole interval containing its reported theta.
    theta = arb("0.683834403631", "0.00000000002")
    c = theta.cos()
    L = acb(c, theta.sin()) / 2
    h = {}
    total = arb(0)
    for deg in range(1, K + 1):
        for j in range(deg + 1):
            k = deg - j
            base = L if deg == 1 else (-1 if (j, k) == (1, 1) else 0)
            h[j, k] = (
                base
                + c * (h.get((j - 1, k), 0) + h.get((j, k - 1), 0))
                - h.get((j - 1, k - 1), 0)
            )
            total += 2 * abs(h[j, k]) * arb(r) ** deg
    insist(total < B, "above witness budget")
    return total


def family_envelope(K, r, B):
    weights = [2 * arb(r) ** n for n in range(K + 1)]

    def evaluate(angle, slopes):
        c = angle.cos()
        s = angle.sin()
        L = acb(c, s) / 2
        dL = acb(-s, c) / 2
        h = {}
        dh = {}
        value = arb(0)
        for n in range(1, K + 1):
            for i in range(n + 1):
                j = n - i
                left = (i - 1, j)
                up = (i, j - 1)
                diag = (i - 1, j - 1)
                a = h.get(left, 0) + h.get(up, 0)
                h[i, j] = (
                    (L if n == 1 else (-1 if i == j == 1 else 0))
                    + c * a
                    - h.get(diag, 0)
                )
                m = abs(h[i, j])
                if slopes:
                    dh[i, j] = (
                        (dL if n == 1 else 0)
                        - s * a
                        + c * (dh.get(left, 0) + dh.get(up, 0))
                        - dh.get(diag, 0)
                    )
                    deriv = (
                        (h[i, j].conjugate() * dh[i, j]).real / m
                        if m > 0
                        else arb(0, abs(dh[i, j]).upper())
                    )
                    value += weights[n] * deriv
                else:
                    value += weights[n] * m
        return value

    # All angles modulo 2*pi are covered by [-4,4].
    stack = [(arb(0), arb(4))]
    count = 0
    while stack:
        m, w = stack.pop()
        count += 1
        bound = evaluate(m, False) + w * abs(evaluate(arb(m, w), True))
        if bound < B:
            continue
        if w < arb("1e-17"):
            raise ValueError("family bound inconclusive")
        w /= 2
        stack.extend([(m - w, w), (m + w, w)])
    return count


def run(file):
    with open(file) as inp:
        o = json.load(inp)
    K = o["K"]
    unit = o["scale"]
    r = rat(o["r"])
    B = rat(o["B"])
    insist(
        type(K) == int
        and K > 1
        and type(unit) == int
        and unit > 0
        and 0 < r < 1
        and B > 0,
        "bad parameters",
    )
    mons = [(d - v, v) for d in range(K + 1) for v in range(d + 1)]
    n = len(mons)
    swap = [mons.index((j, i)) for i, j in mons]

    def to_int(M):
        insist(
            len(M) == n
            and all(len(x) == n and all(type(y) == int for y in x) for x in M),
            "bad integer array",
        )
        return fmpz_mat(M)

    def swapped(M):
        return fmpz_mat([[M[x, y] for y in swap] for x in swap])

    ctx.prec = 180
    w = witness(K, r, B)
    intervals = family_envelope(K, r, B)
    print(
        f"All real witness angles: PASS ({intervals} intervals tested)", file=sys.stderr
    )
    # Cauchy-Schwarz on the geometric weights gives a rigorous remainder after 40 terms.
    J = K + 41
    kind = o.get("tail", "elementary")
    insist(kind in ("elementary", "newman"), "unknown tail method")
    offset = 1 if kind == "elementary" else 0
    T = sum(2 * arb(r) ** j * arb(j + offset).sqrt() for j in range(K + 1, J))
    T += (
        2
        * arb(r) ** J
        / (1 - arb(r))
        * (arb(J + offset) + arb(r) / (1 - arb(r))).sqrt()
    )
    # Format a common conservative rational ceiling, independently rounded.
    ceiling = Q(int((T * 10**16).upper().ceil().unique_fmpz()), 10**16)
    insist(B + ceiling < 1, "tail budget exceeded")
    base = to_int(o["Z0"])
    insist(base == base.transpose() and base == swapped(base), "Z0 symmetry")
    insist(all(base[i, 0] == 0 for i in range(n)), "Z0 reserved border")
    bd = lcm(unit, 2 * int(B.q), 2 * int(r.q))
    base *= bd // unit
    base[0, 0] = int(-B * bd / 2)
    for v in (1, 2):
        base[v, 0] = base[0, v] = int(r * bd / 2)
    shift = []
    for e in [(1, 0), (0, 1)]:
        Jm = fmpz_mat(n, n)
        for i, (a, b) in enumerate(mons):
            target = (a + e[0], b + e[1])
            if target in mons:
                Jm[mons.index(target), i] = 1
        shift.append(Jm)
    blocks = n - 3
    insist(
        len(o["Z"]) == blocks
        and all(len(o[t]) == 2 and all(len(y) == blocks for y in o[t]) for t in "PQ"),
        "block counts",
    )
    for s, Jm in enumerate(shift):
        main = Jm.transpose() * base * Jm - base
        first_entry = main[0, 0] - (bd // unit) * sum(
            a[0][0] for key in "PQ" for a in o[key][s]
        )
        insist(first_entry > 0, "nonpositive main diagonal")
        for i in range(3, n):
            h = to_int(o["Z"][i - 3])
            insist(h == swapped(to_int(o["Z"][swap[i] - 3])), "Z swap")
            insist(
                all(
                    h[0, k] == 0 and 2 * h[k, 0] == (unit if k == i else 0)
                    for k in range(n)
                ),
                "Z border",
            )
            p, q = [to_int(o[t][s][i - 3]) for t in "PQ"]
            for t, m in zip("PQ", (p, q)):
                insist(m == swapped(to_int(o[t][1 - s][swap[i] - 3])), "P/Q swap")
            c = r ** sum(mons[i])
            off = (Jm.transpose() * h * Jm - h) * int(c.p)
            main -= (p + q) * (bd // unit)
            ps = p * int(c.q)
            qs = q * int(c.q)
            M = fmpz_mat(
                [x + y for x, y in zip(ps.tolist(), off.tolist())]
                + [x + y for x, y in zip(off.transpose().tolist(), qs.tolist())]
            )
            pd(M)
        pd(main)
    print(
        f"PASS K={K} r={r} cubes={2 * blocks} mains=2 B={B} tail<={ceiling} slack>={1 - B - ceiling} witness={w.str(17)} elapsed={time.monotonic() - start:.3f}s"
    )


if __name__ == "__main__":
    start = time.monotonic()
    run(sys.argv[1])
