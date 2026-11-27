"""
Negative-control verification suite for C_12 (BHH Euclidean TSP constant) upper bound.

Confirms that BOTH independent verifiers (Verifier 1: C+GMP, Verifier 2: Python+Arb)
strictly REJECT (exit code != 0) every tampered / invalid certificate:
  NC1: Tightened claimed bound (U_num_claimed - 1, tighter by 1 ULP ~ 1e-17)
  NC2a: Omitted unbounded tail bound (tail_W_mult = 2, rejected as unsafe truncation)
  NC2b: Omitted tail excess in edist_int.txt (decremented last-bin entry)
  NC3: Broken E-M convexity check (midpoint-lowered entry in edist_int.txt)
  NC4a: Negative potential entry (breaks monotone probability upper bound)
  NC4b: Corrupted potential at worst state (breaks Bellman inequality)
  NC5: Non-monotonic gap cutpoints in cert_meta.txt
"""

import os
import sys
import shutil
import tempfile
import subprocess
import numpy as np


def run_verifier(cmd):
    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    return res.returncode, res.stdout, res.stderr


def main():
    if len(sys.argv) < 5:
        print(f"Usage: {sys.argv[0]} <verify_c_gmp_bin> <python_bin> <verify_python_arb.py> <cert_dir>")
        sys.exit(2)

    v1_bin = sys.argv[1]
    py_bin = sys.argv[2]
    v2_py = sys.argv[3]
    cert_dir = sys.argv[4]

    meta_src = os.path.join(cert_dir, "cert_meta.txt")
    pot_src = os.path.join(cert_dir, "potential_h.bin")
    ed_src = os.path.join(cert_dir, "edist_int.txt")

    with open(meta_src) as f:
        meta_lines = f.read().splitlines()
    hdr = meta_lines[0].split()
    with open(ed_src) as f:
        ed_lines = f.read().splitlines()

    H_orig = np.fromfile(pot_src, dtype=np.int64)

    tmpdir = tempfile.mkdtemp(prefix="c12a_negctrl_", dir=os.path.dirname(os.path.abspath(cert_dir)))
    all_ok = True

    def check_reject(name, meta_p, pot_p, ed_p):
        nonlocal all_ok
        env = os.environ.copy()
        env["OMP_NUM_THREADS"] = "1"
        env["OPENBLAS_NUM_THREADS"] = "1"
        rc1, out1, err1 = run_verifier([v1_bin, meta_p, pot_p, ed_p])
        rc2, out2, err2 = run_verifier([py_bin, v2_py, meta_p, pot_p, ed_p])
        ok = (rc1 != 0) and (rc2 != 0)
        status = "PASS (BOTH REJECTED)" if ok else "FAIL (ACCEPTED INVALID CERT!)"
        print(f"  [{name}] {status}  (V1 rc={rc1}, V2 rc={rc2})")
        if not ok:
            print("    V1 stderr:", err1.strip())
            print("    V2 stderr:", err2.strip())
            all_ok = False

    try:
        print("=== Running Negative Controls against BOTH Independent Verifiers ===")

        # NC1: Claimed bound tightened by 1 integer unit (~1e-17)
        m1 = os.path.join(tmpdir, "meta_nc1.txt")
        h1 = list(hdr)
        h1[11] = str(int(h1[11]) - 1)
        with open(m1, "w") as f:
            f.write(" ".join(h1) + "\n" + "\n".join(meta_lines[1:]) + "\n")
        check_reject("NC1: Tightened bound (U - 1 ULP)", m1, pot_src, ed_src)

        # NC2a: Unsafe tail truncation (tail_W_mult = 2)
        m2a = os.path.join(tmpdir, "meta_nc2a.txt")
        h2a = list(hdr)
        h2a[7] = "2"
        with open(m2a, "w") as f:
            f.write(" ".join(h2a) + "\n" + "\n".join(meta_lines[1:]) + "\n")
        check_reject("NC2a: Unsafe tail truncation (tail_W_mult=2)", m2a, pot_src, ed_src)

        # NC2b: Omitted tail excess in last-bin entry of edist_int.txt
        e2b = os.path.join(tmpdir, "edist_nc2b.txt")
        el2b = list(ed_lines)
        # Last tuple line always has maximum count of tail bin G-1
        parts = el2b[-1].split()
        parts[-1] = str(int(parts[-1]) - 1)
        el2b[-1] = " ".join(parts)
        with open(e2b, "w") as f:
            f.write("\n".join(el2b) + "\n")
        check_reject("NC2b: Omitted tail excess in D_int", meta_src, pot_src, e2b)

        # NC3: Broken E-M convexity (lowered distance entry in D_int[0][0])
        e3 = os.path.join(tmpdir, "edist_nc3.txt")
        el3 = list(ed_lines)
        parts = el3[1].split()
        G_val = int(hdr[1])
        parts[G_val] = str(int(parts[G_val]) - 10)
        el3[1] = " ".join(parts)
        with open(e3, "w") as f:
            f.write("\n".join(el3) + "\n")
        check_reject("NC3: Broken E-M convexity (D_int lowered)", meta_src, pot_src, e3)

        # NC4a: Negative potential entry (breaks monotone probability bound)
        p4a = os.path.join(tmpdir, "pot_nc4a.bin")
        H4a = H_orig.copy()
        H4a[0] = -1
        H4a.tofile(p4a)
        check_reject("NC4a: Negative potential entry", meta_src, p4a, ed_src)

        # NC4b: Perturbed potential breaking Bellman inequality
        p4b = os.path.join(tmpdir, "pot_nc4b.bin")
        H4b = H_orig.copy()
        # Subtract from state 0 by 10000 -> increases residual (T h)(0) - h(0)
        H4b[0] = max(0, int(H4b[0]) - 10000)
        if H4b[0] == H_orig[0]:
            # If H_orig[0] == 0, increase all OTHER states by 10000 -> increases (T h)(0) - h(0)!
            H4b[1:] += 10000
        H4b.tofile(p4b)
        check_reject("NC4b: Corrupted potential (Bellman violation)", meta_src, p4b, ed_src)

        # NC5: Non-increasing gap cutpoints
        m5 = os.path.join(tmpdir, "meta_nc5.txt")
        lines5 = list(meta_lines)
        lines5[2] = lines5[1]  # duplicate cutpoint 0
        with open(m5, "w") as f:
            f.write("\n".join(lines5) + "\n")
        check_reject("NC5: Non-increasing gap cutpoints", m5, pot_src, ed_src)

    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)

    if all_ok:
        print("=== ALL 7 NEGATIVE CONTROLS PASSED (REJECTED BY BOTH INDEPENDENT VERIFIERS) ===")
        sys.exit(0)
    else:
        print("=== NEGATIVE CONTROL FAILURE ===", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
