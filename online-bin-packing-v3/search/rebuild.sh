#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
root=$(pwd)
temp=$(mktemp -d .rebuild.XXXXXX)
trap 'rm -r -- "$temp"' EXIT
mkdir -p "$temp/input/search/output" "$temp/input/certificate"
cp certificate/bounds certificate/reserves "$temp/input/certificate/"
cp search/seed/duals search/seed/proportions "$temp/input/search/output/"
search/finish.sh "$temp/input" "$temp/final"
for a in bounds reserves bands closure duals proportions tiny-weights; do
    cmp "$temp/final/certificate/$a" "certificate/$a"
done
cmp "$temp/final/search/output/fixed-table-lp" results/fixed-table-lp
cmp "$temp/final/final.scenarios" results/new.scenarios
echo "Rounded table, all duals, exact maxima and lower certificate reproduced."
