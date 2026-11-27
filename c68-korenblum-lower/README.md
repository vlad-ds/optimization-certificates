# Certified Lower Bound $\kappa \ge \frac{901}{2000} = 0.4505$ for Korenblum's Constant ($C_{68}$)

This directory contains a completely self-contained first-principles proof, exact rational certificates, two zero-code-sharing rigorous interval verifiers, historical baseline calibrations, and a 12-case negative-control suite certifying the new lower bound
$$\kappa = C_{68} \ge \frac{901}{2000} = 0.4505$$
for Korenblum's maximum-principle constant in the unweighted Bergman space $\mathcal{A}^2(\mathbb{D})$.

## Contents

- `PROOF.md`: Complete first-principles derivation from basic Bergman-space definitions, covering-strip Green's function & concavity, hyperbolic Kirszbraun theorem via Minkowski reverse Cauchy–Schwarz, extreme-point contact characterization, Minkowski–Jensen $p_0$-bonus inequality, unified moment duality (M0, M1, M2), and elementary analytic tail bounds.
- `certificates/record_0.4505.json`: Main 12-atom exact rational certificate for $c = 901/2000 = 0.4505$ ($R = 999/1000$, $K_1 = 14510$, $K_2 = 27308$, 5 Minkowski–Jensen bonus atoms).
- `certificates/cal_wikstrom_0.4263.json`: Calibration certificate reproducing the $0.4263$ benchmark.
- `certificates/cal_pinho_0.432.json`: Calibration certificate reproducing Pinho's exact 12-atom $54/125 = 0.432$ construction.
- `certificates/cal_kirszbraun_0.446.json`: Calibration certificate reproducing the $223/500 = 0.446$ exact-$d_A$ + Kirszbraun benchmark without $p_0$-bonus.
- `verify_arb.py`: Independent Verifier A (Python + `python-flint` `flint.arb`, 256-bit ball arithmetic).
- `verify_mpfr.c`: Independent Verifier B (pure C99 + GMP + MPFR, 320-bit directed-rounding `[lo, hi]` interval arithmetic, zero shared code with Verifier A).
- `optimize_certificate.py`: Certificate search and exact rational quantization script.
- `run_negative_controls.py` & `negative_controls/`: 12 tampered certificates testing every mathematical hypothesis; both verifiers must reject 12/12.
- `replay.sh`: End-to-end verification script compiling `verify_mpfr.c`, running both verifiers on all 4 positive certificates, running all 12 negative controls, and verifying `SHA256SUMS`.
- `SHA256SUMS`: SHA-256 manifest of all source, proof, and certificate files.

## Replay

```bash
./replay.sh
```
