#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR"

# Locate Python environment with python-flint (relative sibling venv or PYTHON_BIN override or PATH)
if [ -n "${PYTHON_BIN:-}" ]; then
    PY="$PYTHON_BIN"
elif [ -x "../c1a_lower/.venv/bin/python" ]; then
    PY="../c1a_lower/.venv/bin/python"
else
    PY="$(command -v python3)"
fi

# Locate GMP/MPFR include and lib prefixes
BREW_PREFIX="${HOMEBREW_PREFIX:-/opt/homebrew}"
CFLAGS="-O3 -Wall -Wextra"
LDFLAGS="-lmpfr -lgmp -lm"
if [ -d "$BREW_PREFIX/include" ] && [ -d "$BREW_PREFIX/lib" ]; then
    CFLAGS="$CFLAGS -I$BREW_PREFIX/include"
    LDFLAGS="-L$BREW_PREFIX/lib $LDFLAGS"
fi

echo "=== Step 1: Compiling independent C99/GMP/MPFR-320 Verifier B ==="
cc $CFLAGS verify_mpfr.c $LDFLAGS -o verify_mpfr

CERTS=(
    "certificates/cal_wikstrom_0.4263.json"
    "certificates/cal_pinho_0.432.json"
    "certificates/cal_kirszbraun_0.446.json"
    "certificates/record_0.4505.json"
)

echo ""
echo "=== Step 2: Verifier A (Python + python-flint Arb, 256-bit ball arithmetic) ==="
"$PY" verify_arb.py "${CERTS[@]}"

echo ""
echo "=== Step 3: Verifier B (C99 + GMP + MPFR, 320-bit directed-rounding intervals) ==="
./verify_mpfr "${CERTS[@]}"

echo ""
echo "=== Step 4: Negative Controls (12 tampered certificates, both verifiers must reject 12/12) ==="
"$PY" run_negative_controls.py

echo ""
echo "=== Step 5: Checksums and Path Hygiene Check ==="
shasum -a 256 -c SHA256SUMS

echo ""
echo "ALL CHECKS PASSED: Korenblum constant C_68 >= 901/2000 = 0.4505 rigorously certified."
