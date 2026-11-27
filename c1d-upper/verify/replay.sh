#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
PYTHON=${PYTHON:-python3}
trap 'rm -rf work' EXIT
mkdir -p work

shasum -a 256 -c SHA256SUMS
if [ -z "${GMP_PREFIX:-}" ] && command -v brew >/dev/null 2>&1; then
    GMP_PREFIX=$(brew --prefix gmp)
fi
cc -O3 -Wall ${GMP_PREFIX:+-I"$GMP_PREFIX/include"} verify/ntt.c ${GMP_PREFIX:+-L"$GMP_PREFIX/lib"} -lgmp -o work/ntt
base=1949516888592680059852669907037867980800/1343285009105095348743847474054775337361

for fraction in results/*.fraction; do
    name=$(basename "$fraction" .fraction)
    file=work/"$name".bin
    gzip -dc "results/$name.i64le.gz" > "$file"
    claim=$(cat "$fraction")
    "$PYTHON" -B verify/exact.py "$file" "$claim"
    work/ntt "$file" "$claim"
    "$PYTHON" -B -c 'import sys; from fractions import Fraction as F; assert F(sys.argv[1]) < F(sys.argv[2])' "$claim" "$base"
    "$PYTHON" -B verify/controls.py "$file" "$claim"
done
