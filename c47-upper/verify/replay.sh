#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"

export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
python="${C47_PYTHON:-python3}"
certificate=results/C47-upper.json

shasum -a 256 -c SHA256SUMS
"$python" -B -c 'import sys, flint, mpmath; print(f"Python {sys.version.split()[0]} | python-flint {flint.__version__} | mpmath {mpmath.__version__}")'

printf '\nArb verifier\n'
"$python" -B verify/verify_arb.py "$certificate"

printf '\nmpmath interval verifier\n'
"$python" -B verify/verify_mpmath.py "$certificate"

printf '\nDirect quadrature\n'
"$python" -B verify/spot_checks.py "$certificate"

printf '\nNegative controls\n'
"$python" -B verify/controls.py "$certificate"
printf '\nREPLAY PASS\n'
