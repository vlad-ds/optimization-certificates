"""Print a candidate C82F1 certificate using Tomar's published data as the seed."""

import os

for setting in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "RAYON_NUM_THREADS",
):
    os.environ[setting] = "1"

import hashlib
import json
from fractions import Fraction
from pathlib import Path
import cvxpy as cp
import numpy as np
from scipy.fft import dct

K = 1000
FREE = 60
N = 49152
DENOM = 10**16


def basis(count, t):
    n = np.arange(1, count + 1)
    z = np.exp(1j * t)
    v = 1 - z
    outside = abs(v) > 1
    v[outside] = 1 / v[outside]
    cosines = np.cos(t[:, None] * n)
    return cosines, (cosines + (v[:, None] ** n).real) / n


def solve(data):
    density = np.array([float(Fraction(value)) for value in data["G"]])
    degree = len(density) - 1
    n = np.arange(K + 1)
    spectrum = dct(density, type=1)
    index = np.minimum(n % (2 * degree), 2 * degree - n % (2 * degree))
    moments = spectrum[index] * np.sinc(n / (2 * degree)) ** 2 * np.pi / degree
    mass = moments[0]
    t = np.linspace(0, np.pi, N + 1)
    z = np.exp(1j * t)
    v = 1 - z
    outside = abs(v) > 1
    v[outside] = 1 / v[outside]
    height = np.log(np.maximum(1, abs(1 - z)))
    poly = moments.copy()
    poly[0] = 0
    poly[1:] /= n[1:]
    cross = mass * height - np.polynomial.polynomial.polyval(v, poly).real
    padded = np.zeros(N + 1)
    padded[: K + 1] = poly / 2
    direct = -dct(padded, type=1)
    cross_cosines = dct(cross, type=1) / (2 * N)
    mutual = cross_cosines[0] * mass + 2 * cross_cosines[1 : K + 1] @ moments[1:]
    energy = (-(poly * moments).sum() + mutual) / (2 * mass)
    penalty = direct + cross - energy
    w = z * (1 - z)
    logs = np.array(
        [np.log(np.maximum(abs(np.polyval(q, w)), 1e-100)) for q in data["polys"]]
    )

    # First and second variations of the quadratic energy in the first FREE modes.
    _, variation = basis(FREE, t)
    linear = 2 * (dct(penalty, type=1) / (2 * N))[1 : FREE + 1] / mass
    ts = np.linspace(0, np.pi, 6001)
    cosines, values = basis(FREE, ts)
    weights = np.ones(len(ts)) / (len(ts) - 1)
    weights[[0, -1]] /= 2
    hessian = cosines.T @ (weights[:, None] * values)
    hessian = (hessian + hessian.T) / (2 * mass)

    change = cp.Variable(FREE)
    weights = cp.Variable(len(logs), nonneg=True)
    floor = cp.Variable()
    score = floor + linear @ change - cp.quad_form(change, cp.psd_wrap(hessian))
    active = np.arange(0, len(t), 32)
    for _ in range(25):
        rhs = (
            (height - penalty)[active]
            + variation[active] @ change
            - logs[:, active].T @ weights
        )
        problem = cp.Problem(cp.Maximize(score), [floor <= rhs])
        problem.solve(
            solver="CLARABEL", tol_gap_abs=1e-12, tol_gap_rel=1e-11, tol_feas=1e-12
        )
        error = (
            height
            - penalty
            + variation @ change.value
            - logs.T @ weights.value
            - floor.value
        )
        dips = (
            np.flatnonzero(
                (error[1:-1] <= error[:-2])
                & (error[1:-1] < error[2:])
                & (error[1:-1] < -1e-11)
            )
            + 1
        )
        new = np.unique(np.r_[active, dips])
        if len(new) == len(active):
            break
        active = new
    moments[1 : FREE + 1] += change.value
    return moments, weights.value


def main():
    raw = Path(__file__).with_name("tomar.json").read_bytes()
    assert (
        hashlib.sha256(raw).hexdigest()
        == "825ab2837911747b022b49f447b7decc63bc911476f46acded4bd262367eaca5"
    )
    data = json.loads(raw)
    moments, weights = solve(data)
    print("C82F1")
    print(DENOM, 2498304000000000, N, 0, 1, len(weights), K)
    for weight, q in zip(weights, data["polys"]):
        print(round(weight * DENOM), len(q) - 1, *reversed(q))
    for value in moments:
        print(round(value * DENOM))


if __name__ == "__main__":
    main()
