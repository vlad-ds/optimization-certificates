#!/bin/sh
set -eu
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 RAYON_NUM_THREADS=1
export MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d ./.replay.XXXXXXXX)
pids=''
cleanup() {
    for pid in $pids; do kill "$pid" 2>/dev/null || true; done
    rm -rf -- "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
shasum -a 256 -c SHA256SUMS
${CC:-cc} -std=c99 -O3 -Wall -Wextra -Werror verify_mpfr.c $(pkg-config --cflags --libs mpfr gmp) -o "$work/verify_mpfr"
"$PY" -B discovery/search.py record "$work/regenerated.cert"
cmp record.cert "$work/regenerated.cert"
echo 'PASS byte-for-byte regeneration'
"$PY" -Bu verify_arb.py record.cert > "$work/arb.log" 2>&1 &
arbpid=$!
"$work/verify_mpfr" record.cert > "$work/mpfr.log" 2>&1 &
mpfrpid=$!
"$PY" -Bu discovery/check_family.py > "$work/family.log" 2>&1 &
familypid=$!
pids="$arbpid $mpfrpid $familypid"
status=0
wait "$arbpid" || status=1
wait "$mpfrpid" || status=1
wait "$familypid" || status=1
pids=''
cat "$work/arb.log" "$work/mpfr.log" "$work/family.log"
test "$status" -eq 0
for cert in calibrations/*.cert; do
    echo "$cert"
    "$PY" -B verify_arb.py "$cert"
    "$work/verify_mpfr" "$cert"
done
"$PY" -B controls.py "$work/verify_mpfr"
shasum -a 256 -c SHA256SUMS
echo 'PASS clean replay'
