"""Verify a local exact-size pair charge on the indicated threshold row."""
from fractions import Fraction as F
import sys
from exact import HALF, ONE, THIRD, model, price, read, tiny_layers, weights


def main():
    bounds, shares, duals, bands, case = sys.argv[1:]
    [record] = read(case)
    sx, sy, sj, factor, old_value, new_value = record
    x, y, factor = map(F, (sx, sy, factor))
    j = int(sj)
    m = model(bounds, shares, bands)
    b, p, _, _, _ = m
    assert len(tiny_layers(m, bands)) == 1
    [row] = [tuple(map(F, r)) for r in read(duals) if r[:2] == [sx,sy]]
    density, regular, gap = weights(m, *row)
    assert 2 <= j <= b.index(THIRD) and 0 < factor <= 1 and y <= THIRD, "actual-size case parameters"
    h = b[j-1]
    cut = 1-y-h
    assert 1-2*h <= x and b[j] < cut < h
    d = p[j][2]
    beta = factor*(1-row[-1])
    low = (1-beta*d)/(1+d)
    assert regular[j-1] == (b[j], 1/(1+d))
    revised = regular.copy()
    revised[j-1] = (b[j], low)
    revised.append((cut, low+beta))
    huge = 1+price(gap, y, density)
    before = max(huge, price(regular, ONE, density))
    after = max(huge, price(revised, ONE, density))
    assert (before,after)==(F(old_value),F(new_value)) and after < before
    print(x, y, j, before, after)


if __name__ == "__main__":
    main()
