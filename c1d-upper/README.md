# C₁d (Signed Third Autoconvolution) Upper Bound Certificates

Certified upper bounds for the signed third autoconvolution constant `C₁d`:

| Certificate | Cells | Exact Reduced Fraction | Upward-Rounded Bound | SHA-256 |
| --- | ---: | --- | --- | --- |
| `results/record.i64le.gz` | `1,638,400` | `19291150480085680495421615589274176716800 / 13292279957849158449339313585182370853769` | `1.451304858253017` | `5c518363c8897f908e9127389c195f7e7134606aced9c7f3fc55c7b2a2c1dd3a` |
| `results/compact-full.i64le.gz` | `204,800` | `4709753535616128585913454464929740800 / 3245185536584267192171086465938227641` | `1.451304858388282` | `c3c62b53e1fbea854964666231cced9b68c03253c69f757fe98407b6a6ada413` |
| `results/compact.i64le.gz` | `204,800` | `261443925128509030400 / 180143985175350476809` | `1.451305325981448` | `6025faefb92b6bee61158afb920a260c9eaa515663573b084e8596489d516f07` |

All three witnesses strictly beat `[Can2026b]` (`1.4513061918499*`) and PR #411 (`1949516888592680059852669907037867980800 / 1343285009105095348743847474054775337361 = 1.4513054752925889347...`) by up to `6.1704 × 10⁻⁷`.

## Contents

- `PROOF.md`: Mathematical proof of the two-sided knot ratio formula, exact NTT/FLINT verifier details, negative controls, and search methodology.
- `results/*.i64le.gz` and `results/*.fraction`: Gzipped little-endian signed 64-bit height vectors and exact reduced fractions.
- `verify/exact.py`: Independent verifier using `python-flint` `fmpz_poly`.
- `verify/ntt.c`: Independent C verifier using four 64-bit prime NTTs (with Pocklington primality check and Cauchy–Schwarz range check), Garner CRT, and GMP mixed-radix exact fraction reduction.
- `verify/controls.py`: Negative control runner (inflated claims, single-cell tampering, and signed negative-peak check).
- `verify/replay.sh`: End-to-end replay script checking `SHA256SUMS`, compiling `ntt.c`, running both verifiers on all three witnesses, verifying PR #411 comparison, and executing all negative controls.

## Reproduction

```sh
sh verify/replay.sh
```

Override `PYTHON=/path/to/python` (with `python-flint`) or `GMP_PREFIX=/path/to/gmp` if needed.
