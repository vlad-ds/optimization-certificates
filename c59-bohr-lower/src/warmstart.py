"""Initialize with a lower-degree certificate and dual kernels of a rational Herglotz witness."""

import json
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize_scalar


def lift(path, I, sw, vars, A, rhs, c, r):
    d = json.load(open(path))
    scale = d["scale"]
    old = len(d["Z0"])
    N = len(I)
    K = sum(I[-1])
    degree = np.array([sum(i) for i in I])

    def coefficients(theta, kernels=False):
        L = np.sin(theta)
        T = np.cos(theta)
        a = L + 1j * T
        num = {(0, 0): a, (1, 0): L, (0, 1): -L, (1, 1): -L + 1j * T}
        den = {(1, 0): 1j * T, (0, 1): -1j * T, (1, 1): L - 1j * T}

        def coeff(p):
            out = {}
            for i, j in I:
                out[i, j] = (
                    p.get((i, j), 0)
                    - sum(w * out.get((i - u, j - v), 0) for (u, v), w in den.items())
                ) / a
            return np.array(list(out.values()))

        h = coeff(num)
        if not kernels:
            return -np.sum(np.abs(h[1:]) * r ** degree[1:])
        rot = (np.conj(h[1]) / abs(h[1])) ** np.array([i for i, j in I]) * (
            np.conj(h[2]) / abs(h[2])
        ) ** np.array([j for i, j in I])
        return (
            h * rot,
            coeff({(0, 0): a, (0, 1): -a}) * rot,
            coeff({(0, 0): a, (1, 0): a}) * rot,
        )

    theta = minimize_scalar(
        coefficients, bounds=(0.65, 0.72), method="bounded", options={"xatol": 1e-14}
    ).x
    h, g, f = coefficients(theta, True)
    G = np.outer(g, g.conj())
    H = np.outer(f[sw], f[sw].conj())
    phase = h / np.maximum(1.0e-100, abs(h))

    def svec(y, weights):
        size = y.shape[0]
        j, i = np.triu_indices(size)
        return y[i, j].real * np.where(i == j, 1, 2**0.5) / weights[i, j]

    W = 1.6 ** ((degree[:, None] + degree[None, :]) / 2)
    out = [svec(G + H, W)]
    for m in range(3, N):
        off = G * phase[m].conjugate() + H * phase[sw[m]].conjugate()
        Y = np.block([[G + H, off], [off.conj().T, G + H]])
        out.append(svec(Y, np.tile(W, (2, 2)) / r ** degree[m]))
    y = np.concatenate(out)
    x = np.zeros(len(vars))
    for key, j in vars.items():
        name = key[0]
        if name == "B":
            x[j] = float(Fraction(d["B"]))
        elif name == "0":
            i, k = key[1]
            if max(i, k) < old:
                x[j] = d["Z0"][i][k] / scale
        else:
            m, i, k = key[1] if name == "z" else key[1:]
            if max(m, i, k) >= old:
                continue
            if name == "z":
                x[j] = d["Z"][m - 3][i][k] / scale * r ** degree[m]
            else:
                x[j] = d[name][0][m - 3][i][k] / scale
    print(
        "lifted dual stationarity",
        np.max(np.abs(A.T @ y + c)),
        "witness",
        -rhs @ y,
        flush=True,
    )
    return dict(x=x, y=y, s=rhs - A @ x)
