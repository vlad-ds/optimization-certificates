#!/usr/bin/env bash
# End-to-end reproducible verification script for the C_31b <= 0.678862 upper-bound certificate.
# Uses at most 4 threads and <= 12 GB peak RAM.
# Set DOWNLOAD_WITNESS=1 to fetch results/s2_7_6_witness.u32 (1.05 GiB) from the GitHub Release if absent.
set -euo pipefail

export PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=4
export OPENBLAS_NUM_THREADS=4
export VECLIB_MAXIMUM_THREADS=4

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
RES_DIR="${ROOT_DIR}/results"
cd "${ROOT_DIR}"

PYTHON_BIN="${PYTHON:-python3}"
CC_BIN="${CC:-clang}"
CXX_BIN="${CXX:-clang++}"

WIT_76="${RES_DIR}/s2_7_6_witness.u32"
WIT_66="${RES_DIR}/s2_6_6_witness.u32"
REL_BASE="https://github.com/willk30/optimization-certificates/releases/download/c31b-upper-v1"

if [ ! -f "${WIT_76}" ]; then
    if [ "${DOWNLOAD_WITNESS:-0}" = "1" ]; then
        echo "Downloading results/s2_7_6_witness.u32 from ${REL_BASE}/s2_7_6_witness.u32..."
        curl -fL "${REL_BASE}/s2_7_6_witness.u32" -o "${WIT_76}"
    else
        echo "Missing ${WIT_76} (1.05 GiB binary witness hosted as a GitHub Release asset)." >&2
        echo "Run with DOWNLOAD_WITNESS=1 bash verify/replay.sh, or download manually:" >&2
        echo "  curl -fL \"${REL_BASE}/s2_7_6_witness.u32\" -o \"${WIT_76}\"" >&2
        echo "Expected SHA-256: dca1bc5e4ba8e7a61e9c3f03fc793a1d8d28afb065ec2553414d9f8ae23da02b" >&2
        exit 1
    fi
fi

WORK_DIR="$(mktemp -d "${ROOT_DIR}/.replay.XXXXXX")"
trap 'rm -rf -- "${WORK_DIR}"' EXIT

echo "=== [1/6] Compiling calibration tool and both independent verifiers ==="
${CXX_BIN} -O3 -std=c++20 -pthread src/calibrate_mh.cpp -o "${WORK_DIR}/calibrate_mh"
${CC_BIN} -O2 -std=c11 -frounding-math -pthread verify/verifier1_fe.c -lm -o "${WORK_DIR}/verifier1_fe"
${CXX_BIN} -O3 -std=c++20 -pthread verify/verifier2_exact.cpp -o "${WORK_DIR}/verifier2_exact"

echo "=== [2/6] Checking SHA-256 checksums of present certificates & witnesses ==="
if [ -f "${WIT_66}" ]; then
    CHECKSUM_LIST="${RES_DIR}/SHA256SUMS"
else
    CHECKSUM_LIST="${WORK_DIR}/SHA256SUMS.present"
    grep -v "s2_6_6_witness.u32" "${RES_DIR}/SHA256SUMS" > "${CHECKSUM_LIST}"
fi
if command -v shasum >/dev/null 2>&1; then
    (cd "${RES_DIR}" && shasum -a 256 -c "${CHECKSUM_LIST}")
else
    (cd "${RES_DIR}" && sha256sum -c "${CHECKSUM_LIST}")
fi

echo "=== [3/6] Running Lueker Table II (k=2) + S_4 Equivalence + [J2026a] M_5 Calibration ==="
"${WORK_DIR}/calibrate_mh"

echo "=== [4/6] Running Verifier 1 (C11 FE_UPWARD/FE_DOWNWARD) on S**_(7,6) ==="
"${WORK_DIR}/verifier1_fe" 7 6 29 79 500 258756234 1000000000 "${WIT_76}" 0.678862

echo "=== [5/6] Running Verifier 2 (Exact __int128 + Python Arb/mpmath.iv) on S**_(7,6) ==="
"${WORK_DIR}/verifier2_exact" 7 6 29 79 500 258756234 1000000000 "${WIT_76}" --dump-sample "${WORK_DIR}/s2_7_6_sample5000.txt"
"${PYTHON_BIN}" verify/verifier2_arb.py results/s2_7_6_cert.json 0.679701 "${WORK_DIR}/s2_7_6_sample5000.txt"

echo "=== [6/6] Running Negative Controls (All MUST Be Rejected) ==="
V1_BIN="${WORK_DIR}/verifier1_fe" V2_BIN="${WORK_DIR}/verifier2_exact" "${PYTHON_BIN}" verify/negative_controls.py

echo "=== ALL CALIBRATION, DUAL INDEPENDENT VERIFICATION, AND NEGATIVE CONTROLS PASSED ==="
