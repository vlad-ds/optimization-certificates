"""Rigorous method ceilings using a single rational positive-real witness and finite tails."""

from flint import arb, acb, ctx, fmpq as Q

ctx.prec = 192
L = 10**12
T = 1226959270039
den = acb(L, T)
terms = {(0, 0): den, (1, 0): L, (0, 1): -L, (1, 1): acb(-L, T)}
h = {}
sums = []
for n in range(11):
    s = arb(0)
    for j in range(n + 1):
        k = n - j
        v = (
            terms.get((j, k), 0)
            - acb(0, T) * (h.get((j - 1, k), 0) - h.get((j, k - 1), 0))
            - acb(L, -T) * h.get((j - 1, k - 1), 0)
        ) / den
        h[j, k] = v
        s += abs(v)
    sums.append(s)
for K in range(5, 11):
    for offset in (1, 0):

        def crosses(num):
            r = arb(Q(num, 10**11))
            total = sum(sums[j] * r**j for j in range(1, K + 1)) + sum(
                2 * arb(j + offset).sqrt() * r**j for j in range(K + 1, 61)
            )
            return total > 1

        lo = 30200000000
        hi = 30300000000
        while hi > lo + 1:
            mid = (lo + hi) // 2
            if crosses(mid):
                hi = mid
            else:
                lo = mid
        if not crosses(hi):
            raise ValueError("no strict witness")
        print(
            K,
            "elementary" if offset else "newman",
            "impossible at",
            Q(hi, 10**11),
            f"{hi / 1e11:.11f}",
        )
