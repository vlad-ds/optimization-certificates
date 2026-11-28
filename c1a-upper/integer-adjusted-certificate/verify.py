#!/usr/bin/env python3
"""Check both C1a constructions with Python standard-library integers."""
import argparse
import gzip
import hashlib
import json
import struct
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
SOURCE_URL = (
    "https://raw.githubusercontent.com/willk30/optimization-certificates/"
    "c1ead4cfdde623a57d3a60f8b8abe56337095927/"
    "c1a-upper/results/witness_262144_v3.json"
)
SOURCE_SHA256 = "3d395c6a3ce7616d2ff4360b3e78484663a8a0f28bdf7ec641b4875ab6908775"
ADJUSTMENT_SHA256 = "bc90d9265c40b5d5757f9552d8e80b88405bb2cd24bbbac6386a93f6fe9717a5"
PUBLISHED_BOUND = Fraction(24440309691768679463247675392, 16264647129627086646956500225)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_parent(args):
    if args.download:
        with urlopen(SOURCE_URL, timeout=30) as response:
            data = response.read(2_000_001)
    else:
        data = args.parent.read_bytes()
    require(digest(data) == SOURCE_SHA256, "Parent witness SHA-256 mismatch")
    parent = json.loads(data)["weights"]
    require(len(parent) == 262_144, "Unexpected parent length")
    require(all(type(a) is int and a >= 0 for a in parent), "Invalid parent weight")
    return parent


def adjusted_weights(parent):
    archive = (HERE / "weight-adjustments.i64.gz").read_bytes()
    require(digest(archive) == ADJUSTMENT_SHA256, "Adjustment archive SHA-256 mismatch")
    raw = gzip.decompress(archive)
    require(len(raw) == 8 * len(parent), "Unexpected adjustment length")
    corrections = struct.iter_unpack("<q", raw)
    return [10_000 * a + d for a, (d,) in zip(parent, corrections)]


def dyadic_weights(parent):
    return [b for a in parent for b in (5_000_001 * a, 4_999_999 * a)]


def verify(weights, filename):
    receipt = json.loads((HERE / filename).read_bytes())
    n = len(weights)
    require(n == receipt["n"], "Unexpected number of steps")
    require(all(a >= 0 for a in weights), "Negative step height")
    total = sum(weights)
    require(total > 0 and total == receipt["sum_weights"], "Unexpected total height")

    # Use a power-of-256 radix wider than every possible convolution coefficient.
    width = (n * max(weights)**2).bit_length() // 8 + 1
    require(width == receipt["packing_bytes_per_coefficient"], "Unexpected radix")
    packed = b"".join(a.to_bytes(width, "little") for a in weights)
    require(digest(packed) == receipt["weights_sha256_packed_little_endian"], "Packed weights differ")
    digits = int.from_bytes(packed, "little")
    coeffs = memoryview((digits * digits).to_bytes(width * (2*n-1), "little"))
    require(2*n-1 == receipt["coefficient_count"], "Unexpected coefficient count")
    maximum = -1
    lags = []
    coefficient_sum = 0
    for k in range(2*n-1):
        value = int.from_bytes(coeffs[k*width:(k+1)*width], "little")
        coefficient_sum += value
        if value > maximum:
            maximum, lags = value, [k]
        elif value == maximum:
            lags.append(k)
    require(coefficient_sum == total**2, "Unexpected sum of convolution coefficients")
    require(maximum == receipt["max_coefficient"] and lags == receipt["peak_lags"], "Peak mismatch")
    for k in lags:
        direct = sum(weights[j] * weights[k-j] for j in range(max(0, k-n+1), min(k+1, n)))
        require(direct == maximum, "Direct peak check failed")

    bound = Fraction(2*n*maximum, total**2)
    require(bound == Fraction(receipt["exact_bound"]), "Exact ratio mismatch")
    require(PUBLISHED_BOUND - bound == Fraction(receipt["old_minus_new"]), "Comparison mismatch")
    require(bound < PUBLISHED_BOUND, "Witness fails to improve the published parent upper bound")
    with localcontext() as ctx:
        ctx.prec = 45
        decimal = Decimal(bound.numerator) / Decimal(bound.denominator)
    print(f"{n} steps, {2*n-1} coefficients, peak lags {lags}", flush=True)
    print(f"Exact bound {bound}\nDecimal {decimal}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--parent", type=Path, help="Path to the pinned Kirschenman JSON")
    source.add_argument("--download", action="store_true", help="Download the pinned public parent")
    parser.add_argument("--mode", choices=("both", "adjusted", "dyadic"), default="both")
    args = parser.parse_args()
    parent = read_parent(args)
    if args.mode in ("both", "adjusted"):
        verify(adjusted_weights(parent), "polish-gmp-receipt.json")
    if args.mode in ("both", "dyadic"):
        verify(dyadic_weights(parent), "dyadic-gmp-receipt.json")


if __name__ == "__main__":
    main()
