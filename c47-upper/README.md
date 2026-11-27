# C₄₇ (Centered Square Maximal Constant in ℝ²) Upper Bound Certificate

Certified upper bound for the weak-type `(1, 1)` constant `C₄₇ = c₂` of the centered Hardy–Littlewood maximal operator over axis-parallel squares in `ℝ²`:

`C₄₇ = c₂ < 3590869 / 1000000 = 3.590869` (certified half-mass `3.59086883149213462394...`).

This improves on `[Lin2026]` (`3.879`) and Tomar (`3.59123`) by `3.61 × 10⁻⁴` via an exact `1000000 / 1000099` rescaling of Tomar's spline + radial comparison kernel.

## Contents

- `PROOF.md`: Full mathematical proof covering Lin's comparison principle, exact generator formulas, continuum coverage schemes, explicit `C²`-tapered axis representative for extended-real pointwise and distributional positivity, quadrature comparison, and negative controls.
- `results/C47-upper.json`: Exact rational parameters (`α = 47/40`, `R = 33/20`, `h = 1/32`, `bound = 3590869/1000000`, `c`, and sparse spline weights `a[i,j]`, SHA-256 `9e27eec49d6f9d4b6802575fa4247786fba6b234bfd79aa871f30563e10c99c0`).
- `verify/verify_arb.py`: Continuum certificate checker using 96-bit `python-flint` Arb balls and Bernstein control nets (`26,313` C4 operator boxes, `ACCEPT` in ~5.7–5.9 s).
- `verify/verify_mpmath.py`: Independent continuum checker using `mpmath.iv` (61 dps) and 172-bit outward-rounded integer intervals (`33,769` C4 operator boxes, `ACCEPT` in ~27–28 s).
- `verify/spot_checks.py`: Direct 63-dps `mpmath` numerical quadrature comparison against closed-form formulas at 9 test points (`absolute_difference < 1e-56`).
- `verify/controls.py`: Negative-control suite (both verifiers reject mutated C1, C2, C3, and C4 certificates).
- `verify/replay.sh`: End-to-end replay script.

## Reproduction

```sh
sh verify/replay.sh
```

Override `C47_PYTHON=/path/to/python` (with `python-flint` and `mpmath`) if needed.
