"""Verify a conic lower certificate for the fixed table's scenario minimax LP."""

import os
import sys
from fractions import Fraction as F
from exact import model, tiny_layers, read, HALF, THIRD


class ScenarioLP:
    # A row is (coefficients on R,u,v,w, lower bound).
    def __init__(self, m, layers, x, y):
        b, p, _, _, reserves = m
        end = len(b)
        k = next((j for j in range(2, end) if b[j] <= x), end)
        self.rules = {
            "umax": ([0, -1, 0, 0], -1),
            "vmax": ([0, 0, -1, 0], -1),
            "wmax": ([0, 0, 0, -1], -1),
        }
        if k <= b.index(THIRD):
            a = p[k].get(1, F(0))
            d = p[k][2]
            self.rules.update(
                order=([0, -1, 1, 0], 0),
                single=([0, 1 + d, 0, a], 1),
                big=([0, d, 1, 0], 1),
                matched=([0, 2 * d, a, -d], 1 - d),
            )
        else:
            self.rules.update(uzero=([0, -1, 0, 0], 0), vzero=([0, 0, -1, 0], 0))
        unit = {"H": (HALF, (0, 0, 0, 1))}
        gap = {}
        for j in range(2, end + 1):
            if j == k and k <= b.index(THIRD):
                unit["V"] = (x, (0, 0, 1, 0))
                gap["U"] = (b[j], (0, 1, 0, 0))
                if b[j] < x:
                    unit["U"] = gap["U"]
                continue
            c = w = F(0)
            for i, alpha in p[j].items():
                v = reserves[i] if j == end else i * b[j - 1]
                if v > HALF and v < 1 - x:
                    w += alpha
                else:
                    c += alpha
                    if v <= min(x, HALF):
                        w -= alpha
            if j == end:
                break
            n = sum(i * q for i, q in p[j].items())
            item = b[j], (c / n, 0, 0, w / n)
            unit[str(j)] = item
            if j >= k:
                gap[str(j)] = item
        crossing=m.anchor(x,y)
        if crossing:
            j,g=crossing
            d=p[j][2]
            b0=b[j]
            width=m.anchor_scale*(g-b0)
            z=1/(1+d)
            coeff=width*d*z
            unit[str(j)]=(b0,(z-coeff,0,0,coeff))
            unit["A"]=(g,(z-coeff+width,0,0,coeff-width))
        self.families = []
        for offset, cap, items in [(0, F(1), unit), (1, y, gap)]:
            for lo, B in layers:
                if lo < cap:
                    self.families.append((offset, cap, lo, items, (m.factor(x,y)*c / B, 0, 0, m.factor(x,y)*w / B)))

    def row(self, key):
        if isinstance(key, str):
            return self.rules[key]
        fi, pat = key
        assert 0 <= fi < len(self.families)
        offset, cap, lo, items, D = self.families[fi]
        remaining = cap
        weight = [F(offset), F(0), F(0), F(0)]
        for name, n in pat:
            assert type(n) is int and n > 0
            s, coeff = items[name]
            remaining -= s * n
            for i, v in enumerate(coeff):
                weight[i] += n * v
        assert remaining > lo
        weight = [a + remaining * d for a, d in zip(weight, D)]
        return [1, *[-v for v in weight[1:]]], weight[0]


def validate(lp, terms, R):
    total = [F(0)] * 4
    b = F(0)
    for key, ratio in terms:
        q = F(ratio)
        assert q > 0
        co, rhs = lp.row(key)
        for j, c in enumerate(co):
            total[j] += q * c
        b += q * rhs
    assert b == R and all(v <= c for v, c in zip(total, [1, 0, 0, 0])), (
        "LP conic combination"
    )
    return b


if __name__ == "__main__":
    if len(sys.argv) == 7:
        bounds, proportions, bandfile, duals, target = sys.argv[2:]
    else:
        assert len(sys.argv) <= 2
        bounds, proportions, bandfile, duals = ["certificate/"+name for name in ("bounds","proportions","bands","duals")]
        target = read("results/certificates")[-1][4]
    m = model(bounds, proportions, bandfile)
    layers = tiny_layers(m, bandfile)
    header, *records = read(
        sys.argv[1] if len(sys.argv) > 1 else "results/fixed-table-lp"
    )
    x, y = map(F, header)
    if os.environ.get("VERIFY_NATURAL_LOWER"):
        assert m.factor(x,y) == 1, "lower witness uses increased tiny weight"
    terms = []
    for mass, kind, *rest in records:
        if kind == "pattern":
            family, length = map(int, rest[:2])
            ids = rest[2::2]
            counts = rest[3::2]
            assert len(ids) == len(counts) == length
            pat = [
                [{"-1": "H", "-2": "U", "-3": "V", "-4":"A"}.get(i, i), int(n)]
                for i, n in zip(ids, counts)
            ]
            key = [family, pat]
        else:
            assert not rest
            key = kind
        terms.append([key, mass])
    R = F(target)
    assert any([str(x), str(y)] == r[:2] for r in read(duals))
    print("fixed-table LP lower bound", validate(ScenarioLP(m, layers, x, y), terms, R))
