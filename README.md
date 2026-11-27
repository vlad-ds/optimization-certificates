# Optimization Constants Certificates

Verified certificates, independent checkers, and formal proofs for entries in [teorth/optimizationproblems](https://github.com/teorth/optimizationproblems).

| Constant | Bound | Method & Verification | Directory |
| --- | --- | --- | --- |
| **59a** (`K₂`, bidisc Bohr radius) | `K₂ ≥ 4192 / 13843 = 0.302824532254...` | Degree-10 Agler–Herglotz SDP with Newman `2√n` tail (and `0.3028243` with elementary `2√(n+1)` tail); checked by exact stdlib LDL/Bareiss and `python-flint` characteristic polynomials, plus 12 negative controls | [`c59-bohr-lower/`](c59-bohr-lower/) |
| **1a** (Sidon autoconvolution) | `C₁ₐ ≤ 24440309691768679463247675392 / 16264647129627086646956500225 = 1.5026646134393598...` | 262,144-step witness refined from PR #408; dual exact integer checks (Python Kronecker + C 4-prime NTT/CRT), 3 negative controls, and Lean 4.33.1 `decide +kernel` proof against `Constant1a.C1a` | [`c1a-upper/`](c1a-upper/) |
| **1b** (Erdős minimum overlap, upper) | `C₁b ≤ 270730612195671389820648367 / 710848381933401954727231488 = 0.3808556354300538...` | 18,816-cell (`D = 2⁴⁰`) witness plus compact 4,704-cell (`D = 10⁸`, all sums `< 2⁶³`) and 9,408-cell (`D = 10⁹`) witnesses; checked by 3 independent exact integer verifiers (Python Kronecker, C 3-prime NTT/CRT, and direct `O(N²)` `__int128`) + negative controls | [`c1b-upper/`](c1b-upper/) |
| **1b** (Erdős minimum overlap, lower) | `C₁b ≥ 0.38059` (and Lean 4 `19/50 = 0.3800`) | Exact-bathtub / autocorrelation-measure dual across 92 boxes (`N = 700`, `K = 24`) checked by `python-flint` Arb, `mpmath.iv`, exact coverage, and 14 negative controls; companion Lean 4.33.1 formalization of `MinOverlapQuotient n ≥ 19/50` | [`c1b-lower/`](c1b-lower/) |
| **1d** (Signed autoconvolution, upper) | `C₁d ≤ 19291150480085680495421615589274176716800 / 13292279957849158449339313585182370853769 = 1.4513048582530161...` | 1,638,400-cell witness plus 204,800-cell witnesses refined from PR #411; dual exact integer checks (`python-flint` `fmpz_poly` + C 4-prime 64-bit NTT/CRT) + negative controls | [`c1d-upper/`](c1d-upper/) |
| **1d** (Signed autoconvolution, lower) | `C₁d ≥ 32/25 = 1.28` (standalone) and `1000000000081 / 750000000000 = 4/3 + 1.08e-10` (extending Tomar `4/3`) | Adaptive 673-contour LP duals (`32/25` standalone), single-contour barrier `[1.20390, 1.20396]`, and two-frequency exact-moment mass-removal transfer above `4/3`; dual Arb and `mpmath.iv` checks + negative controls | [`c1d-lower/`](c1d-lower/) |
| **47a** (Centered square maximal, upper) | `C₄₇ = c₂ < 3590869 / 1000000 = 3.590869` (certified half-mass `3.5908688314921346...`) | Exact `1000000/1000099` rescaling of Tomar's spline + radial kernel; dual Arb and `mpmath.iv` continuum verification across `26,313` / `33,769` operator boxes, 9 direct quadrature checks (`< 1e-56`), and 8 negative controls | [`c47-upper/`](c47-upper/) |

## Dependencies

Most scripts use only the Python 3 standard library. The interval-arithmetic and FLINT checkers additionally use:

```sh
pip install numpy mpmath python-flint==0.9.0
```

Every `SHA256SUMS` file can be verified from its package subdirectory with `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`).
