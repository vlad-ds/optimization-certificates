# C12a lower bound: beta_2 >= 0.643016

The proof is in [PROOF.md](PROOF.md). The bound is the Lagrangian dual of the degree-2 constraints with the local
rule u_x = lambda * r_2(x), lambda = 1113/2000. Its Poisson expectation reduces exactly to a one-dimensional integral of
elementary functions, which is bounded by a 10 000-cell certificate and checked by two verifiers that share no code.

| path | contents |
|---|---|
| `verify/verify_flint.py` | verifier A (python-flint Arb balls) |
| `verify/verify_mpmath.py` | verifier B (mpmath.iv intervals + exact fractions) |
| `verify/controls.py` | ten negative controls, each must be rejected by both verifiers |
| `verify/replay.sh` | end-to-end replay (`PY=/path/to/python sh verify/replay.sh`) |
| `results/cert_main_0.643016.json` | main certificate |
| `results/cert_calib_half_0.6303.json` | calibration certificate for the plain rule u = r_2/2 |
| `results/calibration.json` | 5/8 (BHH), Gaudio-Jaillet 0.627727 reproduced, cross-check of the reduction |
| `results/mc_big.log` | Monte Carlo check of the Palm expectation (12 tori, 2e6 points each) |
| `results/empirical.json` | instance-level dual, 2-matching LP, 2-factor, subtour LP, 2-opt tour |
| `src/` | untrusted generator and the numerical/empirical scripts |
