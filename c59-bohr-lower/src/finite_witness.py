"""Use a numerical search only to select integer L,T, then certify each method ceiling with Arb."""

import os

os.environ["OPENBLAS_NUM_THREADS"] = os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
from scipy.optimize import minimize_scalar, brentq
from flint import arb, acb, fmpq, ctx

ctx.prec = 180


def coefficients(K, L, T, exact):
    z = acb if exact else complex
    D = z(L, T)
    h = {}
    series = []
    P = {(0, 0): D, (1, 0): L, (0, 1): -L, (1, 1): z(-L, T)}
    for n in range(K + 1):
        total = 0
        for i in range(n + 1):
            j = n - i
            h[i, j] = (
                P.get((i, j), 0)
                - z(0, T) * (h.get((i - 1, j), 0) - h.get((i, j - 1), 0))
                - z(L, -T) * h.get((i - 1, j - 1), 0)
            ) / D
            total += abs(h[i, j])
        series.append(total)
    return series


for K in range(5, 11):
    for offset in (1, 0):

        def root(x):
            h = coefficients(K, 1, x, False)
            return brentq(
                lambda r: sum(h[n] * r**n for n in range(1, K + 1))
                + sum(2 * (n + offset) ** 0.5 * r**n for n in range(K + 1, 61))
                - 1,
                0.302,
                0.303,
                xtol=1e-15,
            )

        a = minimize_scalar(
            root, bounds=(1.21, 1.24), method="bounded", options={"xatol": 1e-13}
        )
        L = 10**10
        T = round(L * a.x)
        cc = coefficients(K, L, T, True)
        grid = 10**13
        num = round(grid * a.fun)

        def above(num):
            r = arb(fmpq(num, grid))
            return (
                sum(cc[n] * r**n for n in range(1, K + 1))
                + sum(2 * arb(n + offset).sqrt() * r**n for n in range(K + 1, 61))
                > 1
            )

        while not above(num):
            num += 1
        while above(num - 1):
            num -= 1
        print(
            K,
            "elementary" if offset else "newman",
            "certified ceiling",
            f"{num / grid:.13f}",
            "L",
            L,
            "T",
            T,
        )
