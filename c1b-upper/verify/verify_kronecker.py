#!/usr/bin/env python3
"""
Independent Verifier #1: Pure-Python Exact Kronecker Integer Multiplication Verifier
for Erdos Minimum Overlap Constant C_1b (zero floating-point in scoring!).
"""
import argparse
import hashlib
import json
import math
import sys
import time
from fractions import Fraction

PR368_NUM = 3707849734734953936493216938911489
PR368_DEN = 9735556609752801803494680617287680

PR414_NUM = 2462273619527794579322422405079
PR414_DEN = 6465103708838880000000000000000


def load_witness(path):
    with open(path, "rb") as fh:
        raw = fh.read()
    sha256 = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    if "heights_int" in data:
        k = data["heights_int"]
        D = data.get("D", data.get("Q"))
        n = data.get("n", len(k))
    elif "numerators" in data:
        k = data["numerators"]
        D = data["denominator"]
        n = len(k)
    else:
        raise ValueError(f"Unknown witness JSON schema in {path}: keys={list(data.keys())}")
    return n, D, k, sha256


def pack_little_endian(arr, bbytes):
    buf = bytearray(len(arr) * bbytes)
    for i, v in enumerate(arr):
        buf[i * bbytes : (i + 1) * bbytes] = v.to_bytes(bbytes, "little")
    return int.from_bytes(buf, "little")


def direct_dot(a, b, m):
    n = len(a)
    lo = max(0, m - (n - 1))
    hi = min(n - 1, m)
    s = 0
    for i in range(lo, hi + 1):
        s += a[i] * b[m - i]
    return s


def verify_exact(n, D, k, label="", check_top_k=20):
    t0 = time.perf_counter()
    # 1. Exact type and structural checks
    if not isinstance(n, int) or isinstance(n, bool) or n <= 0:
        raise ValueError(f"Invalid n={n}")
    if not isinstance(D, int) or isinstance(D, bool) or D <= 0:
        raise ValueError(f"Invalid D={D}")
    if len(k) != n:
        raise ValueError(f"Length mismatch: len(k)={len(k)} != n={n}")
    total_k = 0
    for idx, val in enumerate(k):
        if not isinstance(val, int) or isinstance(val, bool):
            raise ValueError(f"Non-integer height at index {idx}: {type(val)}")
        if val < 0 or val > D:
            raise ValueError(f"Bound violation at index {idx}: {val} not in [0, {D}]")
        total_k += val
    if 2 * total_k != n * D:
        raise ValueError(f"Mass violation: 2*sum(k)={2*total_k} != n*D={n*D} (diff={2*total_k - n*D})")

    # 2. Construct exact integer convolution inputs:
    # M(f) = (2 / (n * D^2)) * max_{0 <= m <= 2n-2} sum_{i+j=m} k[i] * (D - k[n-1-j])
    a = k
    b = [D - k[n - 1 - j] for j in range(n)]

    # 3. Strict carry-free packing width
    max_possible = n * D * D
    bbytes = (max_possible.bit_length() // 8) + 2  # strict safety margin >= 8 extra bits
    assert (1 << (8 * bbytes)) > max_possible

    A = pack_little_endian(a, bbytes)
    B = pack_little_endian(b, bbytes)
    C = A * B
    M = 2 * n - 1
    c_bytes = C.to_bytes(M * bbytes, "little")
    conv = [int.from_bytes(c_bytes[m * bbytes : (m + 1) * bbytes], "little") for m in range(M)]

    # 4. Independent algebraic identities over ALL 2n-1 entries
    sum_a = sum(a)
    sum_b = sum(b)
    sum_conv = sum(conv)
    if sum_conv != sum_a * sum_b:
        raise AssertionError(f"Sum identity failed: {sum_conv} != {sum_a * sum_b}")

    alt_a = sum(a[0::2]) - sum(a[1::2])
    alt_b = sum(b[0::2]) - sum(b[1::2])
    alt_c = sum(conv[0::2]) - sum(conv[1::2])
    if alt_c != alt_a * alt_b:
        raise AssertionError(f"Alternating-sum identity failed: {alt_c} != {alt_a * alt_b}")

    # Polynomial evaluation identity mod 2^127 - 1 at z = 5
    MODP = (1 << 127) - 1
    pa = 0
    for v in reversed(a):
        pa = (pa * 5 + v) % MODP
    pb = 0
    for v in reversed(b):
        pb = (pb * 5 + v) % MODP
    pc = 0
    for v in reversed(conv):
        pc = (pc * 5 + v) % MODP
    if pc != (pa * pb) % MODP:
        raise AssertionError("Polynomial mod-(2^127-1) identity failed")

    # 5. Find exact maximum and directly verify top peaks via O(n) exact integer dot product
    max_T = max(conv)
    argmax_m = conv.index(max_T)
    top_ms = sorted(range(M), key=lambda m: conv[m], reverse=True)[: min(check_top_k, M)]
    for m in top_ms:
        dval = direct_dot(a, b, m)
        if dval != conv[m]:
            raise AssertionError(f"Direct dot mismatch at m={m}: {dval} != {conv[m]}")

    # 6. Exact reduced fraction
    raw_num = 2 * max_T
    raw_den = n * D * D
    g = math.gcd(raw_num, raw_den)
    num = raw_num // g
    den = raw_den // g

    # Exact decimal expansion (25 digits) using integer arithmetic only!
    scale10 = 10**25
    dec_int = (num * scale10) // den
    dec_floor = f"0.{dec_int:025d}"
    dec_ceil_int = (num * scale10 + den - 1) // den
    dec_ceil = f"0.{dec_ceil_int:025d}"

    beats_368 = (num * PR368_DEN) < (PR368_NUM * den)
    beats_414 = (num * PR414_DEN) < (PR414_NUM * den)

    # Exact gain vs PR #414 in decimal (integer arithmetic)
    diff414_num = PR414_NUM * den - num * PR414_DEN
    diff414_den = PR414_DEN * den
    sign414 = "+" if diff414_num >= 0 else "-"
    gain414_str = f"{sign414}{abs(diff414_num) / diff414_den:.12e}"

    dt = time.perf_counter() - t0
    return {
        "label": label,
        "n": n,
        "D": D,
        "bbytes": bbytes,
        "max_T": max_T,
        "argmax_m": argmax_m,
        "argmax_s": (n - 1) - argmax_m,
        "num": num,
        "den": den,
        "dec_floor_25": dec_floor,
        "dec_ceil_25": dec_ceil,
        "beats_pr368": beats_368,
        "beats_pr414": beats_414,
        "gain_vs_pr414": gain414_str,
        "top_peaks_checked": len(top_ms),
        "elapsed_s": dt,
    }


def run_negative_controls(n, D, k):
    print("--- Negative Control Checks ---")
    # Control 1: Mass violation (+1 on one bin)
    k_bad1 = list(k)
    idx_inc = next(i for i, v in enumerate(k_bad1) if v < D)
    k_bad1[idx_inc] += 1
    try:
        verify_exact(n, D, k_bad1, label="neg_mass")
        raise RuntimeError("NEGATIVE CONTROL FAILED: mass violation was NOT rejected!")
    except ValueError as e:
        print(f"  [PASS] Mass violation rejected: {e}")

    # Control 2: Bound violation (-1 on one bin, +1 on another so mass stays exact!)
    k_bad2 = list(k)
    idx_zero = next(i for i, v in enumerate(k_bad2) if v == 0)
    idx_inc = next(i for i, v in enumerate(k_bad2) if v < D and i != idx_zero)
    k_bad2[idx_zero] -= 1
    k_bad2[idx_inc] += 1
    try:
        verify_exact(n, D, k_bad2, label="neg_bound")
        raise RuntimeError("NEGATIVE CONTROL FAILED: bound violation was NOT rejected!")
    except ValueError as e:
        print(f"  [PASS] Bound violation rejected: {e}")

    # Control 3: Valid mass-preserving large perturbation MUST strictly worsen score (fail to beat PR #414)
    k_bad3 = list(k)
    i1 = next(i for i, v in enumerate(k_bad3) if v >= D // 2)
    i2 = next(i for i, v in enumerate(k_bad3) if v <= D // 2 and i != i1)
    shift = D // 2
    k_bad3[i1] -= shift
    k_bad3[i2] += shift
    res3 = verify_exact(n, D, k_bad3, label="neg_perturb", check_top_k=5)
    assert not res3["beats_pr414"], "Perturbed control unexpectedly beat PR #414!"
    print(f"  [PASS] Mass-preserving perturbation worsened bound to {res3['dec_ceil_25']} (beats_pr414={res3['beats_pr414']})")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="+")
    ap.add_argument("--negative-controls", action="store_true")
    args = ap.parse_args()

    for path in args.files:
        n, D, k, sha = load_witness(path)
        res = verify_exact(n, D, k, label=path)
        print(f"=== VERIFY_KRONECKER: {path} ===")
        print(f"  sha256       : {sha}")
        print(f"  N, D         : N={res['n']}, D={res['D']} (limb={res['bbytes']} bytes)")
        print(f"  max_T        : {res['max_T']} at m={res['argmax_m']} (signed lag s={res['argmax_s']})")
        print(f"  exact frac   : {res['num']} / {res['den']}")
        print(f"  decimal      : [{res['dec_floor_25']}, {res['dec_ceil_25']}]")
        print(f"  beats PR #368: {res['beats_pr368']}")
        print(f"  beats PR #414: {res['beats_pr414']} (gain vs PR #414 = {res['gain_vs_pr414']})")
        print(f"  identities   : sum OK, alt-sum OK, poly-mod-(2^127-1) OK, top-{res['top_peaks_checked']} direct O(N) dot OK")
        print(f"  elapsed      : {res['elapsed_s']:.3f}s")
        if args.negative_controls:
            run_negative_controls(n, D, k)


if __name__ == "__main__":
    main()
