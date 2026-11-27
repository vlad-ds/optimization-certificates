"""Calibration against the literature and cross-checks of the reduction (numerical, not part of the proof).
Writes results/calibration.json."""
import json, sys, os
import mpmath as mp
from flint import arb, fmpq, ctx

ctx.prec = 128
out = {}

# 1. BHH 1959:  (E r1 + E r2)/2 with E r_k = Gamma(k+1/2)/(Gamma(k) sqrt(pi)) for unit intensity.
Er1 = arb(fmpq(3, 2)).gamma() / (arb(1).gamma() * arb.pi().sqrt())
Er2 = arb(fmpq(5, 2)).gamma() / (arb(2).gamma() * arb.pi().sqrt())
out["BHH_E_r1"] = str(Er1); out["BHH_E_r2"] = str(Er2)
out["BHH_5/8"] = str((Er1 + Er2) / 2)

# 2. Gaudio-Jaillet 2020, Theorems 3 and 4 (closed forms), and the two triple integrals behind them.
gj3 = arb(fmpq(5, 8)) + arb(fmpq(19, 10368))
gj4 = arb(fmpq(5, 8)) + arb(fmpq(19, 10368)) / 2 + (3072 * arb(2).sqrt() - 4325) / 5376 / 2
out["GJ_theorem3"] = str(gj3); out["GJ_theorem4"] = str(gj4)
mp.mp.dps = 20
pi = mp.pi
from scipy import integrate
import math


def lemma4():
    f = lambda r3, r2, r1: (r3 - 1.5 * r1 - 1.5 * r2) * math.exp(-math.pi * r3 ** 2) * r1 * r2 * r3
    # region r1 < r2, r3 > r1 + 2 r2 (integrand negligible beyond r3 = 8)
    return integrate.tplquad(f, 0, 8, lambda r1: r1, lambda r1: 8, lambda r1, r2: r1 + 2 * r2, lambda r1, r2: max(8.0, r1 + 2 * r2),
                             epsabs=1e-14, epsrel=1e-11)[0]


def lemma5():
    f = lambda r3, r2, r1: (r3 - r1 / 2 - r2 / 2 - math.sqrt(r1 ** 2 + r2 ** 2)) * math.exp(-math.pi * r3 ** 2) * r1 * r2 * r3
    lo = lambda r1, r2: r2 + math.sqrt(r1 ** 2 + r2 ** 2)
    return integrate.tplquad(f, 0, 8, lambda r1: r1, lambda r1: 8, lo, lambda r1, r2: max(8.0, lo(r1, r2)),
                             epsabs=1e-14, epsrel=1e-11)[0]


I4 = mp.mpf(lemma4()); I5 = mp.mpf(lemma5())
out["GJ_lemma4_numeric"] = mp.nstr(I4, 15)
out["GJ_lemma4_closed"] = mp.nstr(mp.mpf(19) / (27648 * pi ** 3), 15)
out["GJ_increment_thm3_numeric"] = mp.nstr((2 * pi) ** 3 / 3 * I4, 15)
out["GJ_increment_thm4_numeric"] = mp.nstr((2 * pi) ** 3 / 3 * I5, 15)
out["GJ_increment_thm4_closed"] = mp.nstr((3072 * mp.sqrt(2) - 4325) / 5376, 15)
out["GJ_thm4_from_numeric"] = mp.nstr(mp.mpf(5) / 8 + (2 * pi) ** 3 / 3 * (I4 + I5) / 2, 15)

# 3. Cross-check of the 1-D reduction J(lam) against the 3-D form (d, s) of Proposition 2 (floats).
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from formula_r2 import B as B3d   # 2-D (d,s) quadrature of the pair term
from formula1d import B as B1d    # 1-D sigma quadrature
for lam in (0.5, 0.5565):
    out[f"B_{lam}_via_(d,s)_quadrature"] = B3d(lam)[0]
    out[f"B_{lam}_via_sigma_quadrature"] = B1d(lam)[0]
json.dump(out, open(sys.argv[1], "w"), indent=1)
print(json.dumps(out, indent=1))
