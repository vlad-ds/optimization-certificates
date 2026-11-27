#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
unset VERIFY_HISTORICAL V4_REQUIRED HISTORICAL_ONLY PYTHONOPTIMIZE VERIFY_FIRST VERIFY_NATURAL_LOWER VERIFY_TRACE VERIFY_LOWER CLAIM_C
work=$(mktemp -d .replay.XXXXXX)
trap 'rm -r -- "$work"' EXIT
export TMPDIR="$PWD/$work"
p=${PYTHON:-python3}
if command -v pkg-config >/dev/null && pkg-config --exists gmp; then
    flags=$(pkg-config --cflags --libs gmp)
elif [ -e /opt/homebrew/include/gmp.h ]; then
    flags="-I/opt/homebrew/include -L/opt/homebrew/lib -lgmp"
else
    flags="-lgmp"
fi
cc -O2 -std=c11 -Wall -Wextra verify/v4.c $flags -o "$work/v4"
"$p" verify/run_tables.py "$work" "$work/v4"
V4_REQUIRED=1 VERIFY_NATURAL_LOWER=1 "$p" verify/lp.py
"$p" verify/controls.py "$work" "$work/v4"
"$p" verify/anchor.py inputs/v2/bounds inputs/v2/proportions inputs/v2/duals inputs/v2/bands results/anchor-case > "$work/anchor-a"
VERIFY_HISTORICAL=1 "$work/v4" inputs/v2/bounds inputs/v2/proportions inputs/v2/duals 2 inputs/v2/bands --anchor results/anchor-case > "$work/anchor-b"
cmp "$work/anchor-a" "$work/anchor-b"
"$p" search/witness.py > "$work/bin-proxies"
cmp "$work/bin-proxies" results/binding.txt
"$p" verify/feasible_bin.py > "$work/realization"
cmp "$work/realization" results/feasible-bin.txt
"$p" verify/simulate.py certificate/bounds certificate/proportions certificate/duals certificate/bands > "$work/streams"
cmp "$work/streams" results/streams.txt
cat "$work/streams"
shasum -a 256 -c SHA256SUMS
