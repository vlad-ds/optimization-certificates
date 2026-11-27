#!/usr/bin/env python3
"""
Negative Control Test Suite for Verifier 1 (C11 FE_UPWARD), Verifier 2 (Exact __int128),
and Python Interval Verifier (flint.arb + mpmath.iv).

Every single negative control MUST be rejected (non-zero exit code) by BOTH verifiers.
"""

import json
import os
import subprocess
import sys
import tempfile

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
V1 = os.environ.get("V1_BIN", os.path.join(BASE, "verify", "verifier1_fe"))
V2 = os.environ.get("V2_BIN", os.path.join(BASE, "verify", "verifier2_exact"))
VARB = os.path.join(BASE, "verify", "verifier2_arb.py")
PY = sys.executable

CERT_55 = os.path.join(BASE, "results", "s2_5_5_cert.json")
WIT_55 = os.path.join(BASE, "results", "s2_5_5_witness.u32")
CERT_76 = os.path.join(BASE, "results", "s2_7_6_cert.json")


def must_reject(name: str, cmd: list[str]):
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode == 0:
        print(f"FAIL [{name}]: command unexpectedly SUCCEEDED!\nCMD: {' '.join(cmd)}", file=sys.stderr)
        sys.exit(1)
    msg = (res.stderr.strip() or res.stdout.strip()).splitlines()[-1] if (res.stderr or res.stdout) else "(no output)"
    print(f"  PASS [REJECTED] {name}: {msg}")


def main():
    with open(CERT_55) as f:
        c55 = json.load(f)
    pz, qz = str(c55["P_Z"]), str(c55["Q_Z"])
    pl, ql = str(c55["P_L_cert"]), str(c55["Q_L"])
    pl_bad = str(int(c55["P_L_lower"]) - 1)

    print("=== Running Negative Controls (All MUST Be Rejected) ===")

    # NC1: Tighter invalid bound on world-record S**_(7,6) (0.678861 < 0.678861544...)
    must_reject("NC1a: Verifier2-Arb tighter invalid bound 0.678861 on S**_(7,6)",
                [PY, VARB, CERT_76, "0.678861"])

    # NC2: Tighter invalid bound on S**_(5,5) (0.683967 < 0.683967120...)
    must_reject("NC2a: Verifier1-FE tighter invalid bound 0.683967 on S**_(5,5)",
                [V1, "5", "5", "23", pz, qz, pl, ql, WIT_55, "0.683967"])
    must_reject("NC2b: Verifier2-Arb tighter invalid bound 0.683967 on S**_(5,5)",
                [PY, VARB, CERT_55, "0.683967"])

    # NC3: Lambda strictly below certified spectral radius lower bound
    must_reject("NC3a: Verifier1-FE lambda below spectral radius",
                [V1, "5", "5", "23", pz, qz, pl_bad, ql, WIT_55, "0.69"])
    must_reject("NC3b: Verifier2-Exact lambda below spectral radius",
                [V2, "5", "5", "23", pz, qz, pl_bad, ql, WIT_55])

    # NC4: Corrupted single witness entry V[1000] halved
    must_reject("NC4a: Verifier1-FE corrupted witness entry V[1000]=1",
                [V1, "5", "5", "23", pz, qz, pl, ql, WIT_55, "0.69", "--corrupt-v", "1000", "1"])
    must_reject("NC4b: Verifier2-Exact corrupted witness entry V[1000]=1",
                [V2, "5", "5", "23", pz, qz, pl, ql, WIT_55, "--corrupt-v", "1000", "1"])

    # NC5: Zero entry in witness vector V[0]=0
    must_reject("NC5a: Verifier1-FE zero witness entry V[0]=0",
                [V1, "5", "5", "23", pz, qz, pl, ql, WIT_55, "0.69", "--corrupt-v", "0", "0"])
    must_reject("NC5b: Verifier2-Exact zero witness entry V[0]=0",
                [V2, "5", "5", "23", pz, qz, pl, ql, WIT_55, "--corrupt-v", "0", "0"])

    # NC6: Corrupted transition edge (spurious DIAG transition at state 500)
    must_reject("NC6a: Verifier1-FE corrupted transition edge",
                [V1, "5", "5", "23", pz, qz, pl, ql, WIT_55, "0.69", "--corrupt-edge", "500"])
    must_reject("NC6b: Verifier2-Exact corrupted transition edge",
                [V2, "5", "5", "23", pz, qz, pl, ql, WIT_55, "--corrupt-edge", "500"])

    # NC7: Invalid domain z = 1/4 (outside (0, 1/4))
    must_reject("NC7a: Verifier1-FE invalid z = 1/4",
                [V1, "5", "5", "23", "1", "4", pl, ql, WIT_55, "0.69"])
    must_reject("NC7b: Verifier2-Exact invalid z = 1/4",
                [V2, "5", "5", "23", "1", "4", pl, ql, WIT_55])

    # NC8: Invalid domain lam = 1 (outside (0, 1))
    must_reject("NC8a: Verifier1-FE invalid lam = 1",
                [V1, "5", "5", "23", pz, qz, "1", "1", WIT_55, "0.69"])
    must_reject("NC8b: Verifier2-Exact invalid lam = 1",
                [V2, "5", "5", "23", pz, qz, "1", "1", WIT_55])

    # NC9: Truncated witness file (wrong length)
    with tempfile.NamedTemporaryFile(delete=False) as tf:
        with open(WIT_55, "rb") as wf:
            tf.write(wf.read(4096))
        short_path = tf.name
    try:
        must_reject("NC9a: Verifier1-FE truncated witness file",
                    [V1, "5", "5", "23", pz, qz, pl, ql, short_path, "0.69"])
        must_reject("NC9b: Verifier2-Exact truncated witness file",
                    [V2, "5", "5", "23", pz, qz, pl, ql, short_path])
    finally:
        os.unlink(short_path)

    print("=== ALL 17 NEGATIVE CONTROL CHECKS REJECTED AS EXPECTED (100% PASS) ===")


if __name__ == "__main__":
    main()
