#!/usr/bin/env python3
"""
Negative-control test suite for Korenblum's constant (C_68) dual verifiers.

Constructs 12 distinct tampered certificates violating different mathematical hypotheses
and verifies that BOTH Verifier A (Python/Arb-256) and Verifier B (C/MPFR-320) reject 12/12.
"""
import copy
from fractions import Fraction
import json
import os
import subprocess
import sys


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def parse_frac(s: str) -> Fraction:
    a, b = s.split("/")
    return Fraction(int(a), int(b))


def build_tampered_certs(base_cert: dict, out_dir: str) -> list[tuple[str, str, str]]:
    os.makedirs(out_dir, exist_ok=True)
    cases = []

    def add(slug: str, desc: str, mutator):
        c = copy.deepcopy(base_cert)
        c["name"] = slug
        mutator(c)
        path = os.path.join(out_dir, f"{slug}.json")
        with open(path, "w", encoding="utf-8") as f:
            json.dump(c, f, indent=2)
            f.write("\n")
        cases.append((slug, desc, path))

    # 1. Inflated constant c (shift t_0 = c^2 so structural check passes, fails K_tail / MJ / M2)
    def m1(c):
        cf = Fraction(46, 100)
        c["c"] = frac_str(cf)
        c["atoms"][0]["t"] = frac_str(cf * cf)
    add("neg01_inflated_c", "Inflated c from 0.4505 to 0.4600 (with t_0 = c^2)", m1)

    # 2. Overstated K_tail (+1%)
    def m2(c):
        kf = parse_frac(c["K_tail"]) * Fraction(101, 100)
        c["K_tail"] = frac_str(kf)
    add("neg02_overstated_K_tail", "Overstated analytic tail slope K_tail by +1%", m2)

    # 3. Inflated Minkowski-Jensen bonus delta_1 (+5%)
    def m3(c):
        df = parse_frac(c["atoms"][1]["delta"]) * Fraction(105, 100)
        c["atoms"][1]["delta"] = frac_str(df)
    add("neg03_inflated_mj_delta", "Inflated Minkowski-Jensen bonus delta_1 by +5%", m3)

    # 4. Zeroth moment M0 deficit (shrink w_0 so sum w_j(1+delta_j) < R)
    def m4(c):
        wf = parse_frac(c["atoms"][0]["w"]) - Fraction(1, 5000)
        c["atoms"][0]["w"] = frac_str(wf)
    add("neg04_m0_deficit", "Shrank w_0 by 2e-4 breaking M0 zeroth-moment >= 1", m4)

    # 5. Total mass exceeded (inflate w_0 so sum w_j > R, breaking Case 1 at k=0)
    def m5(c):
        wf = parse_frac(c["atoms"][0]["w"]) + Fraction(1, 100)
        c["atoms"][0]["w"] = frac_str(wf)
    add("neg05_m0_mass_exceeded", "Inflated w_0 by +0.01 breaking total mass <= 1", m5)

    # 6. First-moment M1 violation (shift interior atom t_2 downward)
    def m6(c):
        tf = parse_frac(c["atoms"][2]["t"]) - Fraction(1, 200)
        c["atoms"][2]["t"] = frac_str(tf)
        c["atoms"][2]["delta"] = "0/1"
        c["atoms"][2]["eta"] = "0/1"
        # compensate M0 by adding tiny weight to w_0 so M0 still passes and M1 fails!
        wf0 = parse_frac(c["atoms"][0]["w"]) + Fraction(3, 1000)
        c["atoms"][0]["w"] = frac_str(wf0)
    add("neg06_m1_violation", "Shifted interior atom t_2 downward breaking M1", m6)

    # 7. Second-moment M2 violation (shift interior atom t_2 upward)
    def m7(c):
        tf = parse_frac(c["atoms"][2]["t"]) + Fraction(1, 200)
        c["atoms"][2]["t"] = frac_str(tf)
        c["atoms"][2]["delta"] = "0/1"
        c["atoms"][2]["eta"] = "0/1"
        wf0 = parse_frac(c["atoms"][0]["w"]) + Fraction(3, 1000)
        c["atoms"][0]["w"] = frac_str(wf0)
    add("neg07_m2_violation", "Shifted interior atom t_2 upward breaking M2", m7)

    # 8. Underestimated K1 tail cutoff
    def m8(c):
        c["K1"] = 10000
    add("neg08_k1_tail_broken", "Reduced K1 cutoff from 14510 to 10000 breaking M1 tail", m8)

    # 9. Underestimated K2 tail cutoff
    def m9(c):
        c["K2"] = 5000
    add("neg09_k2_tail_broken", "Reduced K2 cutoff from 27308 to 5000 breaking M2 tail", m9)

    # 10. Negative measure weight (sign flip)
    def m10(c):
        wf = -parse_frac(c["atoms"][6]["w"])
        c["atoms"][6]["w"] = frac_str(wf)
    add("neg10_negative_weight", "Flipped sign of atom weight w_6 (non-positive measure)", m10)

    # 11. Nonzero bonus on inner boundary t_0 = c^2
    def m11(c):
        c["atoms"][0]["delta"] = "1/1000"
        c["atoms"][0]["eta"] = "1/1000000"
    add("neg11_boundary_bonus", "Added invalid nonzero bonus at inner boundary t_0 = c^2", m11)

    # 12. Mode/bonus mismatch (nonzero delta in exact_kirszbraun mode)
    def m12(c):
        c["mode"] = "exact_kirszbraun"
    add("neg12_wrong_mode_bonus", "Declared exact_kirszbraun mode while retaining nonzero MJ deltas", m12)

    return cases


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    record_path = os.path.join(base_dir, "certificates", "record_0.4505.json")
    with open(record_path, "r", encoding="utf-8") as f:
        base_cert = json.load(f)

    neg_dir = os.path.join(base_dir, "negative_controls")
    cases = build_tampered_certs(base_cert, neg_dir)

    py_bin = sys.executable
    arb_script = os.path.join(base_dir, "verify_arb.py")
    mpfr_bin = os.path.join(base_dir, "verify_mpfr")
    if not os.path.exists(mpfr_bin):
        raise SystemExit("ERROR: verify_mpfr binary not built yet")

    passed_rejections = 0
    for slug, desc, path in cases:
        r_arb = subprocess.run([py_bin, arb_script, path], capture_output=True, text=True)
        r_mpfr = subprocess.run([mpfr_bin, path], capture_output=True, text=True)
        arb_rej = (r_arb.returncode != 0)
        mpfr_rej = (r_mpfr.returncode != 0)
        status = "BOTH REJECTED" if (arb_rej and mpfr_rej) else "FAILURE (UNEXPECTED ACCEPT)"
        print(f"  [{status}] {slug}: {desc}")
        if not arb_rej:
            print(f"    ERROR: Arb ACCEPTED {slug}!\n    stdout: {r_arb.stdout}")
        if not mpfr_rej:
            print(f"    ERROR: MPFR ACCEPTED {slug}!\n    stdout: {r_mpfr.stdout}")
        if arb_rej and mpfr_rej:
            passed_rejections += 1

    print(f"\nNegative Controls Summary: {passed_rejections}/{len(cases)} rejected by BOTH Verifier A (Arb-256) and Verifier B (MPFR-320).")
    if passed_rejections != len(cases):
        sys.exit(1)


if __name__ == "__main__":
    main()
