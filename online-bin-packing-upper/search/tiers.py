"""Extend the tiny packing pools and compute final-size-conditioned sand loads."""

from fractions import Fraction as F
from pathlib import Path

RES = [F(17, 60), F(1)]


def strata(shares, edges):
    # First four bands use load closure, subsequent ones use cardinality.
    tiers = []
    for lo, hi in zip([F(0)] + edges, edges):
        fill = sum(
            shares[i + 1] * (T - hi if hi <= F(1, 100) else lo * (T // hi))
            for i, T in enumerate(RES)
        )
        if not tiers or hi <= F(1, 100) or lo == F(1, 100):
            tiers.append([lo, fill])
        else:
            tiers[-1][1] = min(tiers[-1][1], fill)
    return tiers
