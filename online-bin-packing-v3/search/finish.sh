#!/bin/sh
# Convert a discovery checkpoint to an exact table in a fresh directory.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
source_dir=$(cd "$1" && pwd)
mkdir "$2"
dest=$(cd "$2" && pwd)
case "${PYTHON:-python3}" in
    /*) p=$PYTHON;;
    *) p=$(command -v "${PYTHON:-python3}");;
esac
export PYTHONDONTWRITEBYTECODE=1
mkdir -p "$dest/certificate" "$dest/search/output"
ln -s "$root/verify" "$dest/verify"
cp "$source_dir/certificate/bounds" "$source_dir/certificate/reserves" "$dest/certificate/"
: > "$dest/certificate/bands"
cc -std=c11 -O3 -shared -fPIC "$root/search/pricing.c" -o "$dest/pricing.so"
export PRICING_LIBRARY="$dest/pricing.so"
"$p" "$root/search/round_table.py" "$dest/certificate" "$source_dir/search/output" "$dest/certificate" 100000000
peak=$("$p" "$root/search/guess_peak.py" "$dest/certificate")
"$p" "$root/search/regular_slack.py" "$dest/certificate" "$peak"
"$p" "$root/search/bands.py" "$dest/certificate"
"$p" "$root/search/tiny_weights.py" "$dest/certificate" "$peak"
cp "$dest/certificate/duals" "$dest/prepolish-duals"
cp "$dest/certificate/duals" "$dest/certificate/proportions" "$dest/search/output/"
cd "$dest"
VERIFY_TRACE=search/output/scenarios "$p" verify/exact.py certificate/bounds certificate/proportions certificate/duals 2 --bands certificate/bands
"$p" "$root/search/polish.py"
cp search/output/duals certificate/duals
VERIFY_TRACE=final.scenarios "$p" verify/exact.py certificate/bounds certificate/proportions certificate/duals 2 --bands certificate/bands
