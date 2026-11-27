#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
root=$(pwd)
run=$(mktemp -d ./design-run.XXXXXX)
mkdir -p "$run/work" "$run/certificate" "$run/search/output"
ln -s ../inputs "$run/inputs"
cp search/seed/start.npy "$run/work/state.npy"
for hist in search/seed/history*.npy; do
    if [ -f "$hist" ]; then cp "$hist" "$run/work/"; fi
done
cc -O3 -std=c11 -shared -fPIC search/pricing.c -o "$run/pricing.so"
echo "Design output in $run/search/output"
cd "$run"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export PRICING_LIBRARY="$PWD/pricing.so"
"${PYTHON:-python3}" "$root/search/design.py"
