"""An explicit unit-capacity bin violating R minus one billionth."""

from bisect import bisect_right
from fractions import Fraction as F
from exact import read, model, tiny_layers, weights, HALF, THIRD

m = model("certificate/bounds", "certificate/proportions", "certificate/bands")
b, p, _, usable, reserves = m
layers = tiny_layers(m, "certificate/bands")
lines = read("results/binding.txt")
_, x, y, _, family, *_ = lines[0]
x, y = F(x), F(y)
row = next(
    tuple(map(F, r)) for r in read("certificate/duals") if F(r[0]) == x and F(r[1]) == y
)
u, v, w = row[2:]
rho, _, _ = weights(m, *row)
cap = y if family == "gap" else F(1)
epsilon = min(F(1, 10**20), (y - x) / 100)
t = y - epsilon if family == "gap" else x + epsilon
k = bisect_right([-z for z in b], -t)
items = []
if family == "gap":
    items.append((1, 1 - t))
for parts in lines:
    if parts[0] == "multiplicity":
        items.append((int(parts[1]), F(parts[3]) + 2 * epsilon))
group_floor = F(lines[1][2])
group_ceil = next((lo for lo, fill in layers if lo > group_floor), b[-1])
remaining = 1 - sum(n * s for n, s in items)
assert remaining > group_floor
n = -(-remaining // group_ceil)
assert group_floor < remaining / n <= group_ceil
items.append((n, remaining / n))


def weight(s):
    j = bisect_right([-z for z in b], -s)
    if j == 1:
        return F(1) if s >= 1 - t else w
    if j == k and j <= b.index(THIRD):
        return u if s <= t else v
    if j == len(b):
        fill = next(fill for lo, fill in reversed(layers) if lo < s)
        return rho * usable * s / fill
    split=m.anchor(x,y)
    if split and j==split[0]:
        g=split[1];d=p[j][2];beta=(1-w)*(g-b[j])
        return (1-d*beta)/(1+d)+(beta if s>g else 0)
    val = F(0)
    for i, q in p[j].items():
        volume = s if i == 1 and j <= b.index(THIRD) else i * b[j - 1]
        if volume > HALF:
            charge = 1 if volume >= 1 - t else w
        else:
            charge = 1 - w if volume <= t else 1
        val += q * charge
    return val / sum(i * q for i, q in p[j].items())


R = F(read("results/certificates")[-1][4])
actual = sum(n * weight(s) for n, s in items)
assert all(0 < s <= 1 and n > 0 for n, s in items)
assert sum(n * s for n, s in items) == 1
assert R - F(1, 10**9) < actual <= R
print("threshold", t)
for n, s in items:
    print("multiplicity", n, "actual size", s, "actual item weight", weight(s))
print(
    "unit load",
    sum(n * s for n, s in items),
    "weight",
    actual,
    "gap below R",
    R - actual,
)
