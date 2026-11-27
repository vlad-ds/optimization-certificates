#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
[ "$#" -eq 3 ] || { echo "usage: search/finish.sh design-directory dual-target tiny-target" >&2; exit 2; }
case "$1" in design.*) ;; *) exit 2;; esac
case "$1" in */*) exit 2;; esac
raw=$root/$1
test -f "$raw/search/output/proportions"
out=$(mktemp -d "$root/candidate.XXXXXX")
p=$(command -v "${PYTHON:-python3}")
p=$(cd "$(dirname "$p")" && pwd)/$(basename "$p")
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PRICING_LIBRARY="$raw/work/pricing.so"
echo "Rounded certificate directory ${out##*/}"
mkdir -p "$out/search/output"
ln -s "$root/verify" "$out/verify"
"$p" -B "$root/search/convert.py" "$raw" "$out/certificate"
"$p" -Bu "$root/search/row_opt.py" "$out/certificate" "$2"
"$p" -B "$root/search/tiny_weights.py" "$out/certificate" "$3"
cd "$out"
cp certificate/duals certificate/proportions search/output/
V4_REQUIRED=1 VERIFY_TRACE=search/output/scenarios "$p" -B verify/exact.py certificate/bounds certificate/proportions certificate/duals 2 --bands certificate/bands
"$p" -Bu "$root/search/polish.py"
cp search/output/duals certificate/duals
V4_REQUIRED=1 VERIFY_TRACE=search/output/scenarios "$p" -B verify/exact.py certificate/bounds certificate/proportions certificate/duals 2 --bands certificate/bands
