# C₁d (Signed Third Autoconvolution) Lower Bounds

Certificates, independent interval verifiers (`python-flint` Arb and `mpmath.iv`), and full derivations (`PROOF.md`).

| Result | Value | Certificate | Status |
| --- | --- | --- | --- |
| Transfer extension above Tomar's `4/3` | `1000000000081 / 750000000000 = 4/3 + 1.08 × 10⁻¹⁰` | `results/transfer.json.gz` | Conditional on Tomar's 2,048-part Prop. 6.12 certificate (`doi:10.5281/zenodo.23715661`); local two-frequency mass-removal transfer verified on all `107,200` frequency-box pairs and `122` excluded primary arcs |
| Standalone adaptive contours | `32/25 = 1.28` | `results/oddloops_1.28.json.gz` | Standalone from scratch (`673` odd-winding contours, `37,016` excluded arcs) |
| Single-contour lower bound | `12039 / 10000 = 1.2039` | `results/contour.json` | Standalone from scratch (`88` edges) |
| Single-contour obstruction | `30099 / 25000 = 1.20396` | `results/bridge.json` | Proves no fixed contour avoiding transform zeros of `|g| ≤ M` can exceed `1.20396` |

## Reproduction

Run the standalone verification suite (zero external downloads required):

```sh
sh verify/replay.sh
```

To also run the `4/3 + 1.08 × 10⁻¹⁰` transfer replay against Tomar's archived input, place `cert_t25_sub_000.json.gz` from [Zenodo record `23715661`](https://doi.org/10.5281/zenodo.23715661) (SHA-256 `fcab49afcbbfce900a814dd97828755bf3546645740d0d251f37f5171f79e30b`) at `src/cert_t25_sub_000.json.gz` before running `sh verify/replay.sh` (both `verify/transfer_arb.py` and `verify/transfer_mpmath.py` enforce the SHA-256 check). Pre-recorded full logs (`transfer_arb.log`, `transfer_mpmath.log`, `controls.log`, `witness.log`, etc.) are included in `results/`.
