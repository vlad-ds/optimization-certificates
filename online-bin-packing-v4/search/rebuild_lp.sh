#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
p=$(command -v "${PYTHON:-python3}")
p=$(cd "$(dirname "$p")" && pwd)/$(basename "$p")
work=$(mktemp -d "$root/lp.XXXXXX")
trap 'rm -r -- "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
cd "$work"
ln -s "$root/verify" verify
ln -s "$root/certificate" certificate
mkdir -p search/output
cp certificate/proportions certificate/duals search/output/
cp "$root/results/new.scenarios" search/output/scenarios
"$p" -B "$root/search/polish.py"
target=$(awk '$1=="new" { print $5 }' "$root/results/certificates")
V4_REQUIRED=1 VERIFY_NATURAL_LOWER=1 "$p" -B verify/lp.py search/output/fixed-table-lp certificate/bounds certificate/proportions certificate/bands search/output/duals "$target"
