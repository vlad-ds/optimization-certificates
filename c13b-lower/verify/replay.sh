#!/usr/bin/env bash
# Offline replay of the C13b lower-bound certificate (tau = 0.83645).
#   1. checks results/SHA256SUMS (certificates, headers, verifier sources)
#   2. builds verifier B (C + MPFR) from source
#   3. runs BOTH independent verifiers on the main certificate and on the calibration certificates
#   4. with --controls, also re-runs the negative controls (both verifiers must reject all of them)
# Requirements: python3 with python-flint (>= 0.6), a C compiler, GMP and MPFR headers/libraries.
# Optional environment: PYTHON (interpreter), MPFR_PREFIX (install prefix of MPFR/GMP), NPROC.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
PY="${PYTHON:-python3}"
NPROC="${NPROC:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 8)}"
CONTROLS=0; [ "${1:-}" = "--controls" ] && CONTROLS=1

echo "== [1/4] checksums"
( cd results && shasum -a 256 -c SHA256SUMS )

echo "== [2/4] building verifier B"
PFX="${MPFR_PREFIX:-}"
if [ -z "$PFX" ]; then for d in /opt/homebrew /usr/local /usr; do [ -f "$d/include/mpfr.h" ] && PFX="$d" && break; done; fi
cc -O2 -o verify/verify_mpfr verify/verify_mpfr.c -I"$PFX/include" -L"$PFX/lib" -lmpfr -lgmp -lpthread
"$PY" -c "import flint; print('python-flint', flint.__version__)"

TMP="$(mktemp -d "${TMPDIR:-/tmp}/c13b_replay.XXXXXX")"; trap 'rm -rf "$TMP"' EXIT
run_pair () {   # name header gz
  local name="$1" hdr="$2" gz="$3"
  gunzip -c "$gz" > "$TMP/$name.bin"
  "$PY" verify/verify_arb.py "$hdr" "$TMP/$name.bin" --procs "$NPROC" --quiet
  ./verify/verify_mpfr "$hdr" "$TMP/$name.bin" "$NPROC" | tail -1
  rm -f "$TMP/$name.bin"
}
echo "== [3/4] main certificate: disc + Reuleaux 3,5,7-gons, tau = 0.83645"
gunzip -c results/cert_c357_083645.bin.gz > "$TMP/main.bin"
"$PY" verify/verify_arb.py results/cert_c357_083645.hdr.json "$TMP/main.bin" --procs "$NPROC"
./verify/verify_mpfr results/cert_c357_083645.hdr.json "$TMP/main.bin" "$NPROC"
echo "== [3b/4] literature calibration certificates"
for n in p3_08257 p35_0832 p35_08335 b35_08344 b35_08347; do
  echo "-- $n"; run_pair "$n" "results/calibration/$n.hdr.json" "results/calibration/$n.bin.gz"
done
if [ "$CONTROLS" = 1 ]; then
  echo "== [4/4] negative controls"
  gunzip -c results/calibration/b35_08347.bin.gz > "$TMP/alt.bin"
  "$PY" verify/negative_controls.py results/cert_c357_083645.hdr.json "$TMP/main.bin" \
      results/calibration/b35_08347.hdr.json "$TMP/alt.bin" "$TMP/ctl" "$TMP/negative_controls.txt" "$PY"
else
  echo "== [4/4] negative controls skipped (run with --controls; recorded output in results/negative_controls.txt)"
fi
echo "REPLAY OK: every check passed"
