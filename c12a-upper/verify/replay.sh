#!/usr/bin/env bash
set -euo pipefail

# End-to-end independent verification & replay script for C_12 (BHH constant beta_2) upper bound.
# Respects resource caps: <= 4 threads, <= 12 GB RAM.
# Set DOWNLOAD_WITNESS=1 to fetch results/potential_h.bin (239 MiB) from the GitHub Release if absent.

export PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=4
export OPENBLAS_NUM_THREADS=4
export VECLIB_MAXIMUM_THREADS=4

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
RES_DIR="${ROOT_DIR}/results"
POT_BIN="${RES_DIR}/potential_h.bin"
RELEASE_URL="https://github.com/willk30/optimization-certificates/releases/download/c12a-upper-v1/potential_h.bin"

PYTHON_BIN="${PYTHON:-python3}"
CC_BIN="${CC:-cc}"

if [ ! -f "${POT_BIN}" ]; then
    if [ "${DOWNLOAD_WITNESS:-0}" = "1" ]; then
        echo "Downloading results/potential_h.bin from ${RELEASE_URL}..."
        curl -fL "${RELEASE_URL}" -o "${POT_BIN}"
    else
        echo "Missing ${POT_BIN} (239 MiB binary witness hosted as a GitHub Release asset)." >&2
        echo "Run with DOWNLOAD_WITNESS=1 bash verify/replay.sh, or download manually:" >&2
        echo "  curl -fL \"${RELEASE_URL}\" -o \"${POT_BIN}\"" >&2
        echo "Expected SHA-256: 293b3c9e7ea688c5e05224de03e339e12de4fbe77d6d643f0b262e0db1d7701b" >&2
        exit 1
    fi
fi

WORK_DIR="$(mktemp -d "${ROOT_DIR}/.replay.XXXXXX")"
trap 'rm -rf -- "${WORK_DIR}"' EXIT

if command -v pkg-config >/dev/null 2>&1 && pkg-config --exists gmp; then
    GMP_FLAGS="$(pkg-config --cflags --libs gmp)"
elif command -v brew >/dev/null 2>&1; then
    GMP_PREFIX="$(brew --prefix gmp)"
    GMP_FLAGS="-I${GMP_PREFIX}/include -L${GMP_PREFIX}/lib -lgmp"
elif [ -d /opt/homebrew/include ]; then
    GMP_FLAGS="-I/opt/homebrew/include -L/opt/homebrew/lib -lgmp"
else
    GMP_FLAGS="-lgmp"
fi

echo "========================================================================"
echo "  C_12 (Beardwood-Halton-Hammersley Constant beta_2) Upper Bound Replay"
echo "========================================================================"

echo ""
echo "[1/6] Checking SHA256 checksums of certificate artifacts..."
if command -v shasum >/dev/null 2>&1; then
    (cd "${RES_DIR}" && shasum -a 256 -c SHA256SUMS)
else
    (cd "${RES_DIR}" && sha256sum -c SHA256SUMS)
fi

echo ""
echo "[2/6] Compiling Verifier 1 (C+GMP) and Monte Carlo Tour Validator..."
# shellcheck disable=SC2086
${CC_BIN} -O3 -Wall -Wextra -pthread ${GMP_FLAGS} \
    "${SCRIPT_DIR}/verify_c_gmp.c" -o "${WORK_DIR}/verify_c_gmp"
${CC_BIN} -O3 -Wall -Wextra "${ROOT_DIR}/mc_validate.c" -lm -o "${WORK_DIR}/mc_validate"
echo "Compilation succeeded."

echo ""
echo "[3/6] Running Calibration (BHH 1959 strip tour enclosure & Monte Carlo)..."
OMP_NUM_THREADS=1 "${PYTHON_BIN}" "${ROOT_DIR}/calibrate.py"

echo ""
echo "[4/6] Running Independent Verifier 1 (Pure C + GMP exact integer/rational)..."
"${WORK_DIR}/verify_c_gmp" \
    "${RES_DIR}/cert_meta.txt" \
    "${POT_BIN}" \
    "${RES_DIR}/edist_int.txt"

echo ""
echo "[5/6] Running Independent Verifier 2 (Pure Python + python-flint Arb)..."
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 "${PYTHON_BIN}" "${SCRIPT_DIR}/verify_python_arb.py" \
    "${RES_DIR}/cert_meta.txt" \
    "${POT_BIN}" \
    "${RES_DIR}/edist_int.txt"

echo ""
echo "[6/6] Running Monte Carlo Tour Sanity Check & 7 Negative Controls..."
"${WORK_DIR}/mc_validate" \
    "${RES_DIR}/mc_meta.txt" \
    "${RES_DIR}/edist_float.txt" \
    "${POT_BIN}"

OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 "${PYTHON_BIN}" "${SCRIPT_DIR}/test_negative_controls.py" \
    "${WORK_DIR}/verify_c_gmp" \
    "${PYTHON_BIN}" \
    "${SCRIPT_DIR}/verify_python_arb.py" \
    "${RES_DIR}"

echo ""
echo "========================================================================"
echo "  ALL CHECKS PASSED SUCCESSFULLY (EXIT 0)"
echo "========================================================================"
