#!/usr/bin/env python3
"""
Independent Verifier #1: Pure-Python exact integer Kronecker verifier for C1a.

Computes ALL 2*N - 1 discrete autoconvolution entries c_k = sum_{i+j=k} a_i * a_j
EXACTLY via carry-free Kronecker packed big-integer squaring (int.from_bytes / to_bytes).
Also performs independent algebraic sanity identities:
  1. sum(c) == S^2
  2. sum((-1)^k c_k) == (sum((-1)^i a_i))^2
  3. Direct O(N) dot-product recomputation of the top-50 lags AND 20 deterministic spot lags.
Supports both JSON witness format and plain whitespace-separated text (e.g. PR #408 heights.txt).
"""

import argparse
import hashlib
import json
import math
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction


def load_weights(path: str):
    with open(path, "rb") as f:
        raw = f.read()
    sha256 = hashlib.sha256(raw).hexdigest()
    if path.endswith(".json"):
        data = json.loads(raw.decode("utf-8"))
        weights = data["weights"]
        if not isinstance(weights, list):
            raise ValueError("JSON 'weights' must be a list")
        weights = [int(x) for x in weights]
        meta = data
    else:
        weights = [int(tok) for tok in raw.decode("utf-8").split()]
        meta = None
    return weights, sha256, meta


def kronecker_autoconv(a):
    """Exact discrete autoconvolution via byte-aligned Kronecker big-int squaring."""
    n = len(a)
    if n == 0:
        raise ValueError("Empty weight vector")
    amin = min(a)
    if amin < 0:
        raise ValueError(f"Negative weight found: min(a) = {amin}")
    amax = max(a)
    if amax == 0:
        raise ValueError("All weights are zero")

    # Strict upper bound on any c_k is min(n, ...) * amax^2, or tighter sum(a)^2
    s = sum(a)
    # Using s^2 or n * amax^2: choose byte width w so 2^(8*w) > max_possible_ck
    upper = min(s * s, n * amax * amax)
    bits_needed = upper.bit_length() + 1  # strictly greater than upper
    byte_w = (bits_needed + 7) // 8

    # Pack a into little-endian bytes: A = sum_{i=0}^{n-1} a[i] * (2^(8*byte_w))^i
    buf = bytearray(n * byte_w)
    for i, v in enumerate(a):
        if v:
            buf[i * byte_w : (i + 1) * byte_w] = v.to_bytes(byte_w, "little")
    A = int.from_bytes(buf, "little")
    del buf

    # One exact big-integer square (uses Python's Karatsuba / Toom / NTT-FFT exact integer mul)
    P = A * A
    del A

    m = 2 * n - 1
    out_bytes = P.to_bytes(m * byte_w + byte_w, "little")
    del P
    # Check no overflow beyond m digits
    if any(out_bytes[m * byte_w :]):
        raise RuntimeError("Kronecker overflow detected beyond 2N-1 entries!")

    c = [
        int.from_bytes(out_bytes[k * byte_w : (k + 1) * byte_w], "little")
        for k in range(m)
    ]
    return c, s, amax, byte_w


def direct_conv_at(a, k):
    n = len(a)
    lo = max(0, k - n + 1)
    hi = min(n - 1, k)
    acc = 0
    for i in range(lo, hi + 1):
        acc += a[i] * a[k - i]
    return acc


def verify_file(path: str, expect_num=None, expect_den=None, check_json_claims=True):
    t0 = time.perf_counter()
    a, file_sha, meta = load_weights(path)
    n = len(a)

    c, S, amax, byte_w = kronecker_autoconv(a)
    m = 2 * n - 1
    assert len(c) == m

    # Identity 1: sum(c) == S^2
    sum_c = sum(c)
    if sum_c != S * S:
        raise AssertionError(f"Sum identity failed: sum(c)={sum_c} != S^2={S*S}")

    # Identity 2: alternating sum
    alt_a = sum(v if (i & 1) == 0 else -v for i, v in enumerate(a))
    alt_c = sum(v if (k & 1) == 0 else -v for k, v in enumerate(c))
    if alt_c != alt_a * alt_a:
        raise AssertionError(f"Alternating sum identity failed: {alt_c} != {alt_a*alt_a}")

    # Find max and top-50 lags
    M = max(c)
    peak_lags = [k for k, v in enumerate(c) if v == M]
    top50 = sorted(range(m), key=lambda k: c[k], reverse=True)[: min(50, m)]

    # Deterministic spot lags across the full range
    step = max(1, m // 23)
    spot_lags = sorted(set(top50 + list(range(0, m, step)) + [0, 1, m - 2, m - 1]))
    for k in spot_lags:
        exact_k = direct_conv_at(a, k)
        if exact_k != c[k]:
            raise AssertionError(f"Direct dot-product mismatch at lag k={k}: {exact_k} != {c[k]}")

    # Vector SHA-256 (matching Josh Hurst's convention: newline-joined decimal ints or raw check)
    # Also compute exact reduced rational 2*N*M / S^2
    frac = Fraction(2 * n * M, S * S)
    num, den = frac.numerator, frac.denominator

    getcontext().prec = 40
    dec_val = Decimal(num) / Decimal(den)
    dec_str = f"{dec_val:.25f}"

    # Required Lean Kronecker bit width: B > N * amax^2
    lean_bound = n * amax * amax
    lean_bits = lean_bound.bit_length()  # B = 2^lean_bits > N * amax^2 if lean_bound is not power of 2
    if (1 << lean_bits) <= lean_bound:
        lean_bits += 1

    # Check JSON self-consistency if applicable
    if check_json_claims and meta is not None:
        if "N" in meta and int(meta["N"]) != n:
            raise AssertionError(f"JSON N mismatch: {meta['N']} != {n}")
        if "sum_a" in meta and int(meta["sum_a"]) != S:
            raise AssertionError(f"JSON sum_a mismatch: {meta['sum_a']} != {S}")
        if "max_conv" in meta and int(meta["max_conv"]) != M:
            raise AssertionError(f"JSON max_conv mismatch: {meta['max_conv']} != {M}")
        if "numerator" in meta and int(meta["numerator"]) != num:
            raise AssertionError(f"JSON numerator mismatch: {meta['numerator']} != {num}")
        if "denominator" in meta and int(meta["denominator"]) != den:
            raise AssertionError(f"JSON denominator mismatch: {meta['denominator']} != {den}")

    if expect_num is not None and expect_den is not None:
        if num != expect_num or den != expect_den:
            raise AssertionError(
                f"Expected {expect_num}/{expect_den}, got {num}/{den}"
            )

    elapsed = time.perf_counter() - t0
    nnz = sum(1 for v in a if v > 0)

    # PR #408 exact reference
    pr408_num = 30550410444162607556776689664
    pr408_den = 20330824246169453284105633005
    diff_frac = Fraction(pr408_num, pr408_den) - frac
    beats_pr408 = (num * pr408_den < pr408_num * den)

    res = {
        "verifier": "python_kronecker_exact",
        "path": path,
        "sha256": file_sha,
        "N": n,
        "nnz": nnz,
        "min_a": min(a),
        "max_a": amax,
        "max_a_bits": amax.bit_length(),
        "lean_B_min_bits": lean_bits,
        "sum_a": str(S),
        "max_conv": str(M),
        "peak_lags": peak_lags,
        "numerator": str(num),
        "denominator": str(den),
        "decimal_25": dec_str,
        "beats_pr408": beats_pr408,
        "margin_below_pr408": f"{float(diff_frac):+.12e}",
        "identities": {
            "sum_c_eq_S2": True,
            "alt_sum_eq_altA2": True,
            "direct_dots_checked": len(spot_lags),
        },
        "elapsed_sec": round(elapsed, 3),
    }
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("path", help="Witness file (.json or .txt)")
    ap.add_argument("--expect-num", type=int, default=None)
    ap.add_argument("--expect-den", type=int, default=None)
    ap.add_argument("--ignore-json-claims", action="store_true")
    args = ap.parse_args()

    res = verify_file(
        args.path,
        expect_num=args.expect_num,
        expect_den=args.expect_den,
        check_json_claims=not args.ignore_json_claims,
    )
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
