#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
out=$(mktemp -d "$root/design.XXXXXX")
p=$(command -v "${PYTHON:-python3}")
p=$(cd "$(dirname "$p")" && pwd)/$(basename "$p")
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
mkdir -p "$out/work" "$out/certificate" "$out/search/output"
cc -O3 -shared -fPIC "$root/search/pricing.c" -o "$out/work/pricing.so"
export PRICING_LIBRARY="$out/work/pricing.so"
echo "Candidate directory ${out##*/}"
cd "$out"
"$p" -Bu "$root/search/design.py"
