#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p search/output
cc -std=c11 -O3 -shared -fPIC search/pricing.c -o search/pricing.so
"${PYTHON:-python3}" search/optimize.py
VERIFY_TRACE=search/output/scenarios "${PYTHON:-python3}" verify/exact.py certificate/bounds search/output/proportions search/output/duals 2 --bands certificate/bands
"${PYTHON:-python3}" search/polish.py
VERIFY_TRACE=search/output/scenarios "${PYTHON:-python3}" verify/exact.py certificate/bounds search/output/proportions search/output/duals 2 --bands certificate/bands
