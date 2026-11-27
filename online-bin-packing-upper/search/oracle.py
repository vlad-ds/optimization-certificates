"""Fast candidate pricing on an exact 128-bit grid with floating-point surplus."""

import ctypes as ct
from pathlib import Path
import numpy as np

lib = ct.CDLL(str(Path(__file__).with_name("pricing.so").resolve()))
fn = lib.pricing
I = ct.c_int
U = ct.c_uint64
D = ct.c_double
fn.argtypes = [
    I,
    ct.POINTER(U),
    ct.POINTER(I),
    ct.POINTER(D),
    U,
    U,
    D,
    D,
    ct.POINTER(I),
]
fn.restype = D
cache = {}


def oracle(cost, sizes, grid, cap, cutoff=0.0):
    key = id(sizes)
    if key not in cache:
        nums = []
        for s in sizes:
            assert 0 < s < 2**128
            nums.extend([s >> 64, s % 2**64])
        cache[key] = (
            sizes,
            (U * len(nums))(*nums),
            (I * len(sizes))(*sorted(range(len(sizes)), key=sizes.__getitem__)),
        )
    _, nums, order = cache[key]
    n = len(sizes)
    out = (I * n)()
    cost = np.ascontiguousarray(cost, dtype=np.float64)
    assert 0 <= cap < 2**128
    v = fn(
        n,
        nums,
        order,
        cost.ctypes.data_as(ct.POINTER(D)),
        cap >> 64,
        cap % 2**64,
        float(grid),
        float(cutoff),
        out,
    )
    return tuple((i, x) for i, x in enumerate(out) if x), v
