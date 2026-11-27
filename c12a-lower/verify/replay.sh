#!/bin/sh
# Replay every check of PROOF.md.  Run from the directory that contains PROOF.md:
#     sh verify/replay.sh            (uses $PY, default: python3)
# PY must provide python-flint (0.9.0) and mpmath (1.4.1).  No solver or network access is needed.
set -eu
PY="${PY:-python3}"
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 VECLIB_MAXIMUM_THREADS=4
for c in results/cert_main_0.643016.json results/cert_calib_half_0.6303.json; do
  echo "== $c"
  "$PY" -I verify/verify_flint.py "$c"
  "$PY" -I verify/verify_mpmath.py "$c"
done
echo "== negative controls"
"$PY" -I verify/controls.py results/cert_main_0.643016.json "$PY"
echo "== checksums"
shasum -a 256 -c results/SHA256SUMS
echo "REPLAY OK"
