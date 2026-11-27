# Optimization Constants Certificates

Verified certificates, independent checkers, and formal proofs for entries in [teorth/optimizationproblems](https://github.com/teorth/optimizationproblems).

| Constant | Bound | Method & Verification | Directory |
| --- | --- | --- | --- |
| **59a** (`K₂`, bidisc Bohr radius) | `K₂ ≥ 4192 / 13843 = 0.302824532254...` | Degree-10 Agler–Herglotz SDP with Newman `2√n` tail (and `0.3028243` with elementary `2√(n+1)` tail); checked by exact stdlib LDL/Bareiss and `python-flint` characteristic polynomials, plus 12 negative controls | [`c59-bohr-lower/`](c59-bohr-lower/) |
| **1a** (Sidon autoconvolution) | `C₁ₐ ≤ 24440309691768679463247675392 / 16264647129627086646956500225 = 1.5026646134393598...` | 262,144-step witness refined from PR #408; dual exact integer checks (Python Kronecker + C 4-prime NTT/CRT), 3 negative controls, and Lean 4.33.1 `decide +kernel` proof against `Constant1a.C1a` | [`c1a-upper/`](c1a-upper/) |
| **1b** (Erdős minimum overlap) | `C₁b ≥ 0.38059` | Exact-bathtub / autocorrelation-measure dual with branch-and-bound across 92 boxes (`N = 700`, `K = 24`); checked by `python-flint` Arb, `mpmath.iv` + `fractions`, exact rational coverage, and 14 negative controls | [`c1b-lower/`](c1b-lower/) |
| **1d** (Signed autoconvolution) | `C₁d ≥ 32/25 = 1.28` (standalone) and `1000000000081 / 750000000000 = 4/3 + 1.08e-10` (extending Tomar `4/3`) | Adaptive 673-contour LP duals (`32/25` standalone), single-contour barrier `[1.20390, 1.20396]`, and two-frequency exact-moment mass-removal transfer above `4/3`; dual Arb and `mpmath.iv` checks + negative controls | [`c1d-lower/`](c1d-lower/) |

## Dependencies

Most scripts use only the Python 3 standard library. The interval-arithmetic and FLINT checkers additionally use:

```sh
pip install numpy mpmath python-flint==0.9.0
```

Every `SHA256SUMS` file can be verified from its package subdirectory with `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`).
