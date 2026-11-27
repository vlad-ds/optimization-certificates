"""Self-test (not part of the proof): each verifier's G' against a central finite difference of its own G,
and verifier A's G against verifier B's G, at 25 points spread over the five pieces."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "verify"))
import verify_flint as A, verify_mpmath as B
from fractions import Fraction as F
lam = F(1113, 2000); h = F(1, 10 ** 9); worst = 0.0
pieces = {"C10": (0.05, 0.2), "L10": (0.25, 0.4), "L11": (0.45, 0.55), "L01": (0.6, 0.75), "C01": (0.8, 0.95)}
for k, (lo, hi) in pieces.items():
    for j in range(5):
        s = F(lo + (hi - lo) * j / 4).limit_denominator(10 ** 6)
        Ga = lambda x: A.G_and_dG(A.rat(x), A.rat(lam), k)
        ea = float(((Ga(s + h)[0] - Ga(s - h)[0]) / (2 * A.rat(h)) - Ga(s)[1]).mid())
        eb = gab = 0.0
        if k.startswith("L"):
            Gb = lambda x: B.G_dual(B.I(x), B.I(lam), k)
            eb = float(((Gb(s + h).v - Gb(s - h).v) / (2 * B.I(h)) - Gb(s).d).mid)
            gab = float(Ga(s)[0].mid()) - float(Gb(s).v.mid)
        worst = max(worst, abs(ea), abs(eb), abs(gab))
        print(f"{k} sigma={float(s):.4f} G={float(Ga(s)[0].mid()):.12f} G'={float(Ga(s)[1].mid()):+.12f} "
              f"fdA-G'A={ea:+.1e} fdB-G'B={eb:+.1e} GA-GB={gab:+.1e}")
print("worst discrepancy", worst); sys.exit(0 if worst < 1e-12 else 1)
