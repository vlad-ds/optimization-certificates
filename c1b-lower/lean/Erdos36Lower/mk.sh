#!/bin/zsh
set -eu
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=6 OPENBLAS_NUM_THREADS=6 LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1} LEAN_IMPORT_WORKERS=1
LP="$(lake env printenv LEAN_PATH):$PWD"
LEAN_PATH="$LP" ${LEAN:-lean} -o "Erdos36Lower/$1.olean" "Erdos36Lower/$1.lean"
