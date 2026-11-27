"""Certificate generator (untrusted; the verifiers re-check everything).

Rule: u_x = lam * r_2(x).  Lower bound (PROOF.md, Theorem 1 and Proposition 3)
    beta >= B(lam) = 3 lam/2 - lam^3/4 - pi lam^3 J(lam),   J(lam) = int_0^1 G(sigma) d sigma.
The certificate lists a partition of [0,1] into cells, each labelled with its piece and an
upper bound for the integral of G over the cell.  Usage:
    python make_cert.py LAM_NUM/LAM_DEN CLAIM_NUM/CLAIM_DEN CELLS_PER_PIECE OUT.json
"""
import json, sys
from fractions import Fraction as Q
from flint import arb, fmpq, ctx

ctx.prec = 160
PI = arb.pi()
SQPI = PI.sqrt()


def A(q):
    return arb(fmpq(q.numerator, q.denominator))


def hull(lo, hi):
    return lo.union(hi)


class D:
    """(value, derivative) pair of arb enclosures."""
    __slots__ = ("v", "d")

    def __init__(s, v, d):
        s.v, s.d = v, d

    def __add__(s, o):
        return D(s.v + o.v, s.d + o.d) if isinstance(o, D) else D(s.v + o, s.d)

    __radd__ = __add__

    def __sub__(s, o):
        return D(s.v - o.v, s.d - o.d) if isinstance(o, D) else D(s.v - o, s.d)

    def __rsub__(s, o):
        return D(o - s.v, -s.d)

    def __mul__(s, o):
        return D(s.v * o.v, s.d * o.v + s.v * o.d) if isinstance(o, D) else D(s.v * o, s.d * o)

    __rmul__ = __mul__


def negpow(x, k):
    """x^(-k/2) for odd k, x > 0, with derivative."""
    r = x.v.rsqrt()  # x^(-1/2)
    v = r ** k
    return D(v, (-arb(k) / 2) * v / x.v * x.d)


def acos_enc(x):
    lo, hi = x.lower(), x.upper()
    one = arb(1)
    if hi > one:
        hi = one
    if lo < -one:
        lo = -one
    return hull(hi.acos(), lo.acos())


def sqrt_enc(x):
    lo, hi = x.lower(), x.upper()
    if lo < 0:
        lo = arb(0)
    return hull(lo.sqrt(), hi.sqrt())


def lens_dual(sig, lam, piece):
    """Lens area L(sigma) of discs of radii sigma, 1-sigma at distance lam, and dL/dsigma."""
    s, t = sig, 1 - sig
    if piece == "C10":
        return D(PI * s * s, 2 * PI * s)
    if piece == "C01":
        return D(PI * t * t, -2 * PI * t)
    l2 = lam * lam
    a1 = acos_enc((l2 + 2 * s - 1) / (2 * lam * s))
    a2 = acos_enc((l2 + 1 - 2 * s) / (2 * lam * t))
    kite = sqrt_enc((1 - l2) * (l2 - (1 - 2 * s) ** 2)) / 2
    return D(s * s * a1 + t * t * a2 - kite, 2 * s * a1 - 2 * t * a2)


def G_dual(sig, lam, piece):
    sd = D(sig, arb(1))
    L = lens_dual(sig, lam, piece)
    a = PI * sd * sd - L
    b = PI * (1 - sd) * (1 - sd) - L
    u = a + b + L
    c1, c2, c3 = SQPI / 4, 3 * SQPI / 8, 15 * SQPI / 16
    g = c1 * negpow(u, 3)
    if piece == "L10":
        g = g + c2 * a * negpow(u, 5)
    elif piece == "L01":
        g = g + c2 * b * negpow(u, 5)
    elif piece == "L11":
        g = g + c2 * u * negpow(u, 5) + c3 * a * b * negpow(u, 7)
    return g


def cell_bound(p, q, lam, piece):
    w = A(q - p)
    m = A((p + q) / 2)
    Gm = G_dual(m, lam, piece).v
    box = A(p).union(A(q))
    Gp = G_dual(box, lam, piece).d
    osc = Gp.upper() - Gp.lower()
    return w * Gm + w * w / 8 * osc, w * w / 8 * osc


def pieces(lam):
    b = [Q(0), (1 - lam) / 2, 1 - lam, lam, (1 + lam) / 2, Q(1)]
    return list(zip(b[:-1], b[1:], ["C10", "L10", "L11", "L01", "C01"]))


def up_rational(x, den=2 ** 64):
    """A rational >= the upper end of arb x."""
    m = x.upper().mid().man_exp()
    v = Q(int(m[0])) * (Q(2) ** int(m[1]))
    import math
    return Q(math.ceil(v * den), den)


def main():
    lam = Q(sys.argv[1]); claim = Q(sys.argv[2]); n = int(sys.argv[3]); out = sys.argv[4]
    lamA = A(lam)
    cells = []; total = Q(0); slack_total = Q(0)
    for (lo, hi, lab) in pieces(lam):
        if lo == hi:
            continue
        for k in range(n):
            p = lo + (hi - lo) * k / n
            q = lo + (hi - lo) * (k + 1) / n
            bnd, osc = cell_bound(p, q, lamA, lab)
            # slack so that an independently rounded verifier also accepts
            r = up_rational(bnd + osc + A(q - p) * arb("1e-12"))
            cells.append([str(p), str(q), lab, str(r)])
            total += r
    B = 3 * lamA / 2 - lamA ** 3 / 4 - PI * lamA ** 3 * A(total)
    print("lambda", lam, "cells", len(cells), "J_up ~", float(total), "B >=", B.lower(), "claim", float(claim))
    assert B.lower() >= A(claim), "claim not certified"
    json.dump({"rule": "u = lambda * r2", "lambda": str(lam), "claim": str(claim), "cells": cells},
              open(out, "w"), indent=0)


if __name__ == "__main__":
    main()
