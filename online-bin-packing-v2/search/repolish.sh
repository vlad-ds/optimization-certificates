#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
root=$(pwd)
temp=$(mktemp -d .polish.XXXXXX)
trap 'rm -r -- "$temp"' EXIT
mkdir -p "$temp/search/output"
ln -s ../verify "$temp/verify"
ln -s ../certificate "$temp/certificate"
cp certificate/proportions "$temp/search/output/proportions"
cp search/seed/prepolish-duals "$temp/search/output/duals"
(
  cd "$temp"
  export PYTHONDONTWRITEBYTECODE=1
  VERIFY_TRACE=search/output/scenarios "${PYTHON:-python3}" verify/exact.py certificate/bounds search/output/proportions search/output/duals 2 --bands certificate/bands
  "${PYTHON:-python3}" "$root/search/polish.py"
  cmp search/output/duals certificate/duals
  cmp search/output/fixed-table-lp "$root/results/fixed-table-lp"
)
echo "Exact duals and lower certificate reproduced."
