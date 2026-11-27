#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
py="${PYTHON:-python3}"

for engine in arb mpmath
do
    if [ -f src/cert_t25_sub_000.json.gz ]; then
        "$py" "verify/transfer_$engine.py" results/transfer.json.gz src/cert_t25_sub_000.json.gz
    fi
    "$py" "verify/loops_$engine.py" results/oddloops_1.28.json.gz
    "$py" "verify/verify_$engine.py" results/contour.json
    "$py" "verify/bridge_$engine.py" results/bridge.json
done

if [ ! -f src/cert_t25_sub_000.json.gz ]; then
    echo "Note: skipped transfer_${engine:-arb/mpmath}.py because Tomar's cert_t25_sub_000.json.gz is not placed at src/cert_t25_sub_000.json.gz."
    echo "Fetch cert_t25_sub_000.json.gz from doi:10.5281/zenodo.23715661 (expected SHA-256 fcab49afcbbfce900a814dd97828755bf3546645740d0d251f37f5171f79e30b) to replay the transfer step."
fi

"$py" src/quadrature_sanity.py
"$py" verify/controls.py
