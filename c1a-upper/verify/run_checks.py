#!/usr/bin/env python3
"""
Dual independent exact integer certification and negative-control suite for C1a.

Runs:
  1. Pure-Python Kronecker big-integer squaring (verify_kronecker.py)
  2. Compiled C 4-prime 60-bit NTT + Garner CRT + direct __int128 dot products (verify_ntt.c)
  3. Three negative controls (+1 weight perturbation, decremented max_conv, negative weight)
"""

import json
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path


def run_both(py, v_kron, v_ntt, witness_path):
    p1 = subprocess.run([py, str(v_kron), str(witness_path)], capture_output=True, text=True)
    if p1.returncode != 0:
        raise RuntimeError(f"verify_kronecker.py failed:\n{p1.stderr}\n{p1.stdout}")
    r1 = json.loads(p1.stdout)

    p2 = subprocess.run([str(v_ntt), str(witness_path)], capture_output=True, text=True)
    if p2.returncode != 0:
        raise RuntimeError(f"verify_ntt failed:\n{p2.stderr}\n{p2.stdout}")
    r2 = json.loads(p2.stdout)

    assert r1["N"] == r2["N"]
    assert r1["nnz"] == r2["nnz"]
    assert r1["min_a"] == r2["min_a"]
    assert r1["max_a"] == r2["max_a"]
    assert r1["sum_a"] == r2["sum_a"]
    assert r1["max_conv"] == r2["max_conv"]
    assert r1["peak_lags"][0] == r2["first_peak_lag"]
    assert len(r1["peak_lags"]) == r2["peak_count"]
    f1 = Fraction(int(r1["numerator"]), int(r1["denominator"]))
    f2 = Fraction(int(r2["unreduced_num_2NM"]), int(r2["unreduced_den_S2"]))
    assert f1 == f2, f"Exact rational mismatch: {f1} vs {f2}"
    print(f"PASS dual exact verification: N={r1['N']}, S={r1['sum_a']}, M={r1['max_conv']}, ratio={r1['numerator']}/{r1['denominator']}")
    return r1, r2


def run_negative_controls(py, v_kron, v_ntt, witness_path):
    with open(witness_path, "r") as f:
        data = json.load(f)

    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        cases = []

        nc1 = dict(data)
        nc1["weights"] = list(data["weights"])
        nc1["weights"][0] += 1
        cases.append(("nc1_perturb_plus1.json", nc1, "+1 weight perturbation"))

        nc2 = dict(data)
        nc2["max_conv"] = str(int(data["max_conv"]) - 1)
        cases.append(("nc2_forged_bound.json", nc2, "forged max_conv - 1"))

        nc3 = dict(data)
        nc3["weights"] = list(data["weights"])
        nc3["weights"][100] = -1
        cases.append(("nc3_negative_weight.json", nc3, "negative weight injection"))

        for fname, obj, label in cases:
            p = td_path / fname
            p.write_text(json.dumps(obj, separators=(",", ":")))
            k = subprocess.run([py, str(v_kron), str(p)], capture_output=True, text=True)
            n = subprocess.run([str(v_ntt), str(p)], capture_output=True, text=True)
            if k.returncode == 0 or n.returncode == 0:
                raise RuntimeError(f"Negative control {label} was not rejected by both verifiers!")
            print(f"REJECT ({label}): kronecker={k.returncode}, c_ntt={n.returncode}")


def main():
    root = Path(__file__).resolve().parent.parent
    witness = root / "results" / "witness_262144_v3.json"
    v_kron = root / "verify" / "verify_kronecker.py"
    v_ntt_src = root / "verify" / "verify_ntt.c"

    cc = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
    if not cc:
        raise RuntimeError("No C compiler (cc/clang/gcc) found in PATH")

    with tempfile.TemporaryDirectory() as build_dir:
        v_ntt_bin = Path(build_dir) / "verify_ntt"
        subprocess.check_call([cc, "-O3", str(v_ntt_src), "-o", str(v_ntt_bin)])
        run_both(sys.executable, v_kron, v_ntt_bin, witness)
        run_negative_controls(sys.executable, v_kron, v_ntt_bin, witness)


if __name__ == "__main__":
    main()
