"""Verifier B (mpmath.iv interval arithmetic + exact fractions).  Shares no code with verify_flint.py.

Same theorem as verifier A (PROOF.md, Theorem 1 and Proposition 3):
    beta_2 >= 3*lam/2 - lam^3/4 - pi*lam^3 * J,   J = int_0^1 G(sigma) d sigma.
Differences from verifier A, on purpose:
  * forward-mode differentiation with an interval dual-number class instead of hand-written G';
  * the law-of-cosines arguments are simplified using s + t = 1;
  * acos is evaluated as atan2(sqrt(1-x^2), x) at the clamped interval endpoints;
  * on the two containment pieces G(sigma) = 1/(4 pi (1-sigma)^3), resp. 1/(4 pi sigma^3), and the
    cell integral is evaluated in closed form instead of by the midpoint/oscillation rule.
Exit status 0 iff every check passes.
"""
import json, sys
from fractions import Fraction
from mpmath import iv, mpf

iv.prec = 160
PI = iv.pi


def I(fr):
    fr = Fraction(fr)
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def exact(x):
    """mpf -> Fraction, exactly."""
    m, e = mpf(x).man_exp
    return Fraction(m) * (Fraction(2) ** e) if e >= 0 else Fraction(m, 2 ** (-e))


def hi_of(x):
    return exact(x.b)


def lo_of(x):
    return exact(x.a)


class Dual:
    def __init__(self, v, d):
        self.v, self.d = v, d

    @staticmethod
    def lift(x):
        return x if isinstance(x, Dual) else Dual(x, iv.mpf(0))

    def __add__(self, o):
        o = Dual.lift(o); return Dual(self.v + o.v, self.d + o.d)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.v, -self.d)

    def __sub__(self, o):
        o = Dual.lift(o); return Dual(self.v - o.v, self.d - o.d)

    def __rsub__(self, o):
        return Dual.lift(o) - self

    def __mul__(self, o):
        o = Dual.lift(o); return Dual(self.v * o.v, self.v * o.d + self.d * o.v)

    __rmul__ = __mul__

    def inv_sqrt_pow(self, k):
        """self^(-k/2)."""
        p = iv.mpf(1) / iv.sqrt(self.v) ** k
        return Dual(p, iv.mpf(-k) / 2 * p / self.v * self.d)


def acos_point(x):
    X = iv.mpf(x)
    return iv.atan2(iv.sqrt(1 - X * X), X)


def acos_iv(x):
    a, b = x.a, x.b
    if a > 1 or b < -1:
        raise ValueError("acos argument outside [-1,1]")
    a = max(a, mpf(-1)); b = min(b, mpf(1))
    return iv.mpf([acos_point(b).a, acos_point(a).b])


def sqrt_iv(x):
    a, b = x.a, x.b
    if b < 0:
        raise ValueError("negative radicand")
    a = max(a, mpf(0))
    return iv.mpf([iv.sqrt(iv.mpf(a)).a, iv.sqrt(iv.mpf(b)).b])


def G_dual(sig, lam, kind):
    """G and dG/dsigma over the interval sig, for lens kinds L10, L11, L01."""
    s = Dual(sig, iv.mpf(1))
    t = 1 - s
    l2 = lam * lam
    c1 = acos_iv((l2 + 2 * sig - 1) / (2 * lam * sig))
    c2 = acos_iv((l2 + 1 - 2 * sig) / (2 * lam * (1 - sig)))
    kite = sqrt_iv((1 - l2) * (l2 - (1 - 2 * sig) ** 2)) / 2
    L = Dual(sig * sig * c1 + (1 - sig) * (1 - sig) * c2 - kite,
             2 * sig * c1 - 2 * (1 - sig) * c2)
    a = s * s * PI - L
    b = t * t * PI - L
    u = a + b + L
    rp = iv.sqrt(PI)
    G = u.inv_sqrt_pow(3) * (rp / 4)
    if kind == "L10":
        G = G + a * u.inv_sqrt_pow(5) * (3 * rp / 8)
    elif kind == "L01":
        G = G + b * u.inv_sqrt_pow(5) * (3 * rp / 8)
    elif kind == "L11":
        # Poisson weights (1+A)(1+B)+C = 1 + (A+B+C) + AB with A+B+C = u
        G = G + u * u.inv_sqrt_pow(5) * (3 * rp / 8) + a * b * u.inv_sqrt_pow(7) * (15 * rp / 16)
    else:
        raise ValueError(kind)
    return G


def cell_upper(p, q, lam, kind):
    if kind == "C10":   # G = 1/(4 pi (1-s)^3): exact antiderivative 1/(8 pi (1-s)^2)
        return (1 / (I(1 - q) ** 2) - 1 / (I(1 - p) ** 2)) / (8 * PI)
    if kind == "C01":   # G = 1/(4 pi s^3): exact antiderivative -1/(8 pi s^2)
        return (1 / (I(p) ** 2) - 1 / (I(q) ** 2)) / (8 * PI)
    w = I(q - p)
    Gm = G_dual(I((p + q) / 2), lam, kind).v
    dG = G_dual(iv.mpf([I(p).a, I(q).b]), lam, kind).d
    return w * Gm + w * w / 8 * (iv.mpf(dG.b) - iv.mpf(dG.a))


def main(path):
    C = json.load(open(path))
    lam_q = Fraction(C["lambda"]); claim = Fraction(C["claim"])
    if not (Fraction(1, 2) <= lam_q < 1):
        print("FAIL: lambda must lie in [1/2,1)"); return 1
    pieces = [(Fraction(0), (1 - lam_q) / 2, "C10"), ((1 - lam_q) / 2, 1 - lam_q, "L10"),
              (1 - lam_q, lam_q, "L11"), (lam_q, (1 + lam_q) / 2, "L01"), ((1 + lam_q) / 2, Fraction(1), "C01")]
    lam = I(lam_q)
    cursor = Fraction(0); S = Fraction(0); own = Fraction(0)
    for n, cell in enumerate(C["cells"]):
        p, q, kind, bnd = Fraction(cell[0]), Fraction(cell[1]), cell[2], Fraction(cell[3])
        if p != cursor or q <= p:
            print(f"FAIL: gap or overlap at cell {n}"); return 1
        cursor = q
        if not any(lo <= p and q <= hi and lab == kind for lo, hi, lab in pieces):
            print(f"FAIL: cell {n} [{p},{q}] is not contained in a piece labelled {kind}"); return 1
        up = cell_upper(p, q, lam, kind)
        if not hi_of(up) <= bnd:
            print(f"FAIL: cell {n}: interval bound {up} exceeds listed {float(bnd)}"); return 1
        S += bnd
        own += hi_of(up)
    if cursor != 1:
        print(f"FAIL: cells cover only [0,{cursor}]"); return 1
    Bv = 3 * lam / 2 - lam ** 3 / 4 - PI * lam ** 3 * I(S)
    print(f"cells={len(C['cells'])} lambda={lam_q} J<= {float(S):.12f} (listed);  own interval sum {float(own):.12f}")
    print(f"B(lambda) in {Bv}")
    if not lo_of(Bv) >= claim:
        print("FAIL: claim not reached"); return 1
    print(f"PASS (mpmath.iv): beta_2 >= {claim} = {float(claim)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
