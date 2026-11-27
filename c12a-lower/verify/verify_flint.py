"""Verifier A (python-flint / Arb ball arithmetic).  Shares no code with verify_mpmath.py.

Checks a certificate for   beta_2 >= claim   where (PROOF.md, Theorem 1 and Proposition 3)
    beta_2 >= 3*lam/2 - lam^3/4 - pi*lam^3 * J,   J = int_0^1 G_lam(sigma) d sigma,
and J <= sum of the certified cell bounds.  For every cell [p,q] (width w, midpoint m),
    int_p^q G <= w*G(m) + (w^2/8) * (sup G' - inf G')   (PROOF.md, Lemma 5),
with G(m) and G' over [p,q] enclosed in ball arithmetic.  G' uses the exact derivative of the
lens area, dL/dsigma = 2 sigma alpha_1 - 2 (1-sigma) alpha_2 (PROOF.md, Lemma 4).
Exit status 0 iff every check passes.
"""
import json, sys
from fractions import Fraction
from flint import arb, fmpq, ctx

ctx.prec = 192
PI = arb.pi()
RT_PI = arb.const_sqrt_pi()


def rat(fr):
    return arb(fmpq(fr.numerator, fr.denominator))


def acos_ball(x):
    # acos is decreasing on [-1,1]; the exact argument lies in [-1,1] (PROOF.md, Lemma 4)
    one = arb(1)
    hi = x.upper(); lo = x.lower()
    hi = one if hi > one else hi
    lo = -one if lo < -one else lo
    if hi < -one or lo > one:
        raise ValueError("acos argument outside [-1,1]")
    return hi.acos().union(lo.acos())


def sqrt_ball(x):
    lo = x.lower(); hi = x.upper()
    lo = arb(0) if lo < 0 else lo
    if hi < 0:
        raise ValueError("negative radicand")
    return lo.sqrt().union(hi.sqrt())


def lens(sig, lam, kind):
    """Return (L, dL/dsigma) for discs of radii sigma, 1-sigma at centre distance lam."""
    t = 1 - sig
    if kind == "C10":          # disc of radius sigma inside the other one
        return PI * sig ** 2, 2 * PI * sig
    if kind == "C01":          # disc of radius 1-sigma inside the other one
        return PI * t ** 2, -2 * PI * t
    al1 = acos_ball((lam ** 2 + sig ** 2 - t ** 2) / (2 * lam * sig))
    al2 = acos_ball((lam ** 2 + t ** 2 - sig ** 2) / (2 * lam * t))
    tri = sqrt_ball((-lam + sig + t) * (lam + sig - t) * (lam - sig + t) * (lam + sig + t)) / 2
    return sig ** 2 * al1 + t ** 2 * al2 - tri, 2 * sig * al1 - 2 * t * al2


def G_and_dG(sig, lam, kind):
    t = 1 - sig
    L, dL = lens(sig, lam, kind)
    a = PI * sig ** 2 - L;  da = 2 * PI * sig - dL
    b = PI * t ** 2 - L;    db = -2 * PI * t - dL
    u = PI * sig ** 2 + PI * t ** 2 - L
    du = 2 * PI * sig - 2 * PI * t - dL
    k1, k2, k3 = RT_PI / 4, 3 * RT_PI / 8, 15 * RT_PI / 16
    if kind in ("C10", "C01"):
        m1 = dm1 = m2 = dm2 = arb(0)
    elif kind == "L10":
        m1, dm1, m2, dm2 = a, da, arb(0), arb(0)
    elif kind == "L01":
        m1, dm1, m2, dm2 = b, db, arb(0), arb(0)
    elif kind == "L11":
        m1, dm1, m2, dm2 = u, du, a * b, da * b + a * db
    else:
        raise ValueError(kind)
    r = u.rsqrt()
    u3, u5, u7, u9 = r ** 3, r ** 5, r ** 7, r ** 9
    G = k1 * u3 + k2 * m1 * u5 + k3 * m2 * u7
    dG = (k1 * (-arb(3) / 2) * u5 * du
          + k2 * (dm1 * u5 - arb(5) / 2 * m1 * u7 * du)
          + k3 * (dm2 * u7 - arb(7) / 2 * m2 * u9 * du))
    return G, dG


def arb_le_rational(x, fr):
    """True iff every point of ball x is <= fr (rigorous)."""
    return bool(x <= rat(fr))


def main(path):
    C = json.load(open(path))
    lam = Fraction(C["lambda"]); claim = Fraction(C["claim"])
    ok = True
    if not (Fraction(1, 2) <= lam < 1):
        print("FAIL: lambda must lie in [1/2,1)"); return 1
    br = [Fraction(0), (1 - lam) / 2, 1 - lam, lam, (1 + lam) / 2, Fraction(1)]
    kinds = ["C10", "L10", "L11", "L01", "C01"]
    cells = C["cells"]
    lamb = rat(lam)
    prev = Fraction(0)
    total = Fraction(0)
    own = arb(0)
    for idx, (ps, qs, kind, bs) in enumerate(cells):
        p, q, bnd = Fraction(ps), Fraction(qs), Fraction(bs)
        if p != prev or not p < q:
            print(f"FAIL: cell {idx} does not continue the partition ({p} after {prev})"); return 1
        prev = q
        j = [k for k in range(5) if br[k] <= p and q <= br[k + 1]]
        if not j or kinds[j[0]] != kind:
            print(f"FAIL: cell {idx} [{p},{q}] labelled {kind} is not inside that piece"); return 1
        w = rat(q - p)
        Gm, _ = G_and_dG(rat((p + q) / 2), lamb, kind)
        box = rat(p).union(rat(q))
        _, dG = G_and_dG(box, lamb, kind)
        if not (dG.is_finite() and Gm.is_finite()):
            print(f"FAIL: non-finite enclosure in cell {idx}"); return 1
        upper = w * Gm + w * w / 8 * (dG.upper() - dG.lower())
        if not arb_le_rational(upper, bnd):
            print(f"FAIL: cell {idx} [{p},{q}]: certified integral bound {upper} exceeds listed {float(bnd)}")
            return 1
        total += bnd
        own += upper
    if prev != 1:
        print(f"FAIL: partition stops at {prev} < 1"); return 1
    Bval = 3 * lamb / 2 - lamb ** 3 / 4 - PI * lamb ** 3 * rat(total)
    print(f"cells={len(cells)} lambda={lam} J<= {float(total):.12f} (listed);  own enclosure sum {own.upper()}")
    print(f"B(lambda) >= {Bval.lower()}")
    if not bool(Bval >= rat(claim)):
        print(f"FAIL: bound {Bval} does not reach claim {claim}"); return 1
    print(f"PASS (flint/Arb): beta_2 >= {claim} = {float(claim)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
