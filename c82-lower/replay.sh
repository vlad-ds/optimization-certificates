#!/bin/sh
set -eu
cd "$(dirname "$0")"
if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
PY=${PYTHON:-python3}
build=$(mktemp -d ./.replay-XXXXXX)
trap 'rm -f "$build/check"; rmdir "$build"' EXIT
if command -v pkg-config >/dev/null 2>&1 && pkg-config --exists mpfr gmp; then
    cflags=$(pkg-config --cflags mpfr gmp)
    libs=$(pkg-config --libs mpfr gmp)
elif command -v brew >/dev/null 2>&1; then
    mp=$(brew --prefix mpfr)
    gm=$(brew --prefix gmp)
    cflags="-I$mp/include -I$gm/include"
    libs="-L$mp/lib -L$gm/lib -lmpfr -lgmp"
else
    cflags=""
    libs="-lmpfr -lgmp"
fi
TMPDIR="$build" ${CC:-cc} -std=c99 -O3 $cflags verify_mpfr.c $libs -lm -o "$build/check"
for cert in zagier.cert doche.cert flammang.cert record.cert; do
    "$PY" -I -B verify_arb.py "$cert"
    "$build/check" "$cert"
done
"$PY" -I -B controls.py "$build/check"
