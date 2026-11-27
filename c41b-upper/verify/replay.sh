#!/usr/bin/env bash
# End-to-end replay of the C41b <= 433/250 certificate.
#   PYTHON=/path/to/python verify/replay.sh        (python needs python-flint, mpmath, numpy)
# Optional: JOBS (default 4), GMP_PREFIX (default: `brew --prefix gmp`, else /usr/local).
# Exit code 0 iff: SHA256SUMS match, calibration passes, BOTH verifiers accept the
# certificate, and BOTH verifiers reject every negative control.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(dirname "$HERE")"; cd "$ROOT"
PY="${PYTHON:-python3}"; JOBS="${JOBS:-4}"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
GMP_PREFIX="${GMP_PREFIX:-$(brew --prefix gmp 2>/dev/null || echo /usr/local)}"
step() { echo; echo "=== $* ==="; }
die() { echo "REPLAY FAILED: $*"; exit 1; }

step "1. SHA256SUMS"
(cd results && shasum -a 256 -c SHA256SUMS) || die "checksum mismatch"

step "2. build (verifier 2 and the search engine used by the calibration)"
cc -O2 -o verify/verifier2 verify/verifier2.c -I"$GMP_PREFIX/include" -L"$GMP_PREFIX/lib" -lgmp -lz || die "build verifier2"
cc -O2 -o src/bnb2 src/bnb2.c -lm || die "build bnb2"
cc -O2 -o src/rsearch src/rsearch.c -lm 2>/dev/null || die "build rsearch"
"$PY" -c "import flint, mpmath, numpy" || die "python needs python-flint, mpmath, numpy"

step "3. calibration (Pat2026 value reproduced, sanity checks)"
"$PY" calibration/calibrate.py || die "calibration"

step "4. verifier 1 (python-flint exact rationals) on results/cert.json"
"$PY" verify/verifier1.py results/cert.json --jobs "$JOBS" --quiet || die "verifier 1 rejected the certificate"

step "5. verifier 2 (C + GMP exact rationals) on results/cert.json"
verify/verifier2 results/cert.json --jobs "$JOBS" || die "verifier 2 rejected the certificate"

step "6. negative controls (must be rejected by both verifiers)"
bash verify/negative_controls.sh "$PY" "$JOBS" || die "negative controls"

echo
echo "REPLAY OK: C41b <= 433/250 = 1.732 certified by two independent exact verifiers."
exit 0
