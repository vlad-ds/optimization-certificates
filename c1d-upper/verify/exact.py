"""Certify signed equal-cell autoconvolution using FLINT's integer polynomials."""

from array import array
from fractions import Fraction
from pathlib import Path
import sys
import time

from flint import ctx, fmpz_poly

ctx.threads = 1


def certify(filename):
    cells = array("q")
    if cells.itemsize != 8:
        raise RuntimeError("64-bit array storage required")
    cells.frombytes(Path(filename).read_bytes())
    if sys.byteorder != "little":
        cells.byteswap()
    count = len(cells)
    total = sum(cells)
    if total == 0:
        raise ValueError("nonzero integral required")

    polynomial = fmpz_poly(cells.tolist())
    square = polynomial * polynomial
    low = high = int(square[0])
    for index in range(1, 2 * count - 1):
        value = int(square[index])
        if value < low:
            low = value
        elif value > high:
            high = value

    score = Fraction(2 * count * max(high, -low), total**2)
    return count, low, high, score


if __name__ == "__main__":
    start = time.monotonic()
    count, low, high, score = certify(sys.argv[1])
    elapsed = time.monotonic() - start
    print(f"FLINT n={count} min={low} max={high} fraction={score} sec={elapsed:.3f}")
    if len(sys.argv) > 2 and score != Fraction(sys.argv[2]):
        sys.exit("REJECT fraction mismatch")
