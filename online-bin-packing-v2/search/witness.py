"""Recover a maximizing proxy pattern for the final rational certificate."""

from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, "verify")
from exact import model, read, weights, tiny_layers

r, x, y = max((F(v), F(x), F(y)) for x, y, v in read("results/new.scenarios"))
m = model("certificate/bounds", "certificate/proportions", "certificate/bands")
row = next(tuple(map(F, z)) for z in read("certificate/duals") if F(z[0]) == x)
rho, unit, gap = weights(m, *row)
for name, off, cap, items in [("whole", 0, F(1), unit), ("gap", 1, y, gap)]:
    for floor, fill in tiny_layers(m, "certificate/bands"):
        if floor >= cap:
            continue
        d = rho * m[3] / fill
        best = [F(0), []]
        data = sorted(
            [(w / s - d, s, w) for s, w in items if w > d * s and s < cap - floor],
            reverse=True,
        )
        unique = []
        for rate, s, w in data:
            if not any(t <= s and v - d * t >= w - d * s for _, t, v in unique):
                unique.append((rate, s, w))

        def walk(j, free, gain, pat):
            if gain > best[0]:
                best[:] = gain, pat
            while j < len(unique):
                density, s, w = unique[j]
                if gain + density * free <= best[0]:
                    return
                for n in range(-(-free // s) - 1, 0, -1):
                    walk(j + 1, free - n * s, gain + n * (w - d * s), pat + [(n, s, w)])
                j += 1

        walk(0, cap - floor, F(0), [])
        if off + cap * d + best[0] == r:
            remaining = cap - sum(n * s for n, s, w in best[1])
            print("scenario", x, y, "family", name, "capacity", cap, "offset", off)
            print("minimum sand", floor, "remaining", remaining, "density", d)
            for n, s, w in best[1]:
                print("multiplicity", n, "size", s, "weight", w)
            print("exact maximum", r)
            assert off + sum(n * w for n, s, w in best[1]) + d * remaining == r
            sys.exit(0)
raise RuntimeError("no attaining proxy pattern")
