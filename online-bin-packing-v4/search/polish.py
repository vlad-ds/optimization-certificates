"""Close the LP gap on the worst scenario using exact column generation."""

import sys
from math import gcd, lcm
from fractions import Fraction as F
from pathlib import Path

sys.path[:0] = ["verify"]
from exact import read, model, tiny_layers
from lp import ScenarioLP, validate
from licensed_simplex import LinearProgram

m = model("certificate/bounds", "search/output/proportions", "certificate/bands")
layers = tiny_layers(m, "certificate/bands")
duals = {(F(x), F(y)): tuple(map(F, uv)) for x, y, *uv in read("search/output/duals")}


def affine(row, uv):
    return row[0] + sum(a * b for a, b in zip(row[1:], uv) if a)


def cuts(lp, uv):
    found = []
    for fi, (off, cap, lo, items, D) in enumerate(lp.families):
        d = affine(D, uv)
        pool = []
        values = [
            (s, affine(co, uv) - s * d, k)
            for k, (s, co) in items.items()
            if s < cap - lo
        ]
        high = F(0)
        for s, v, k in sorted(values, key=lambda t: (t[0], -t[1])):
            if v > high:
                pool.append((v / s, s, v, k))
                high = v
        pool.sort(reverse=True)
        space = cap-lo
        size_unit = lcm(space.denominator, *(s.denominator for _,s,_,_ in pool))
        profit_unit = lcm(1, *(gain.denominator for _,_,gain,_ in pool))
        sizes = [int(s*size_unit) for _,s,_,_ in pool]
        gains = [int(gain*profit_unit) for _,_,gain,_ in pool]
        room_max = int(space*size_unit)-1
        best = 0
        witness = []
        path = []
        visits = [0]*len(pool)
        bounds = {}

        def suffix_bound(j):
            step=sizes[j]
            k=j+1
            while k<len(pool):
                fine=gcd(step,sizes[k])
                if room_max//fine>12000:break
                step=fine
                k+=1
            if room_max//step>12000:return None
            slope,unit=(gains[k],sizes[k]) if k<len(pool) else (0,1)
            table=[0]*(room_max//step+1)
            for i in range(j,k):
                jump=sizes[i]//step
                extra=gains[i]*unit-sizes[i]*slope
                for c in range(jump,len(table)):
                    g=table[c-jump]+extra
                    if g>table[c]:table[c]=g
            return step,slope,unit,table

        def search(j,room,gain):
            nonlocal best,witness
            if gain>best:
                best=gain
                witness=path.copy()
            while j<len(pool):
                size=sizes[j]
                value=gains[j]
                if room*value <= (best-gain)*size:return
                visits[j]+=1
                if visits[j]==64:bounds[j]=suffix_bound(j)
                env=bounds.get(j)
                if env:
                    step,slope,unit,table=env
                    if room*slope+table[room//step]<=(best-gain)*unit:return
                for n in range(room//size,0,-1):
                    path.append((pool[j][3],n))
                    search(j+1,room-n*size,gain+n*value)
                    path.pop()
                j+=1
        search(0,room_max,0)
        found.append((off+cap*d+F(best,profit_unit),[fi,witness]))
    return found


def optimize(lp, uv):
    keys = list(lp.rules)
    prog = LinearProgram()
    for name in ("R", "u", "v", "w"):
        prog.add_variable(name, int(name == "R"))

    def add(key):
        cc, r = lp.row(key)
        prog.add_constraint(dict(enumerate(cc)), ">=", r)

    for key in keys:
        add(key)
    for val, key in cuts(lp, uv):
        keys.append(key)
        add(key)
    for step in range(100):
        sol = prog.solve(exact=True)
        assert sol.status == "optimal"
        R, *uv = sol.solution
        violations = cuts(lp, uv)
        top = max(v for v, k in violations)
        if top <= R:
            assert top == R
            terms = [[key, str(v)] for key, v in zip(keys, sol.duals) if v]
            validate(lp, terms, R)
            return R, uv, terms
        val, key = max(violations, key=lambda v: v[0])
        assert key not in keys
        keys.append(key)
        add(key)
    raise RuntimeError("separation limit")


lower = F(0)
todo = sorted(
    ((F(v), F(x), F(y)) for x, y, v in read("search/output/scenarios")), reverse=True
)
for idx, (upper, x, y) in enumerate(todo):
    if upper <= lower:
        break
    r, uv, terms = optimize(ScenarioLP(m, layers, x, y), duals[x, y])
    duals[x, y] = uv
    if r > lower:
        lower = r
        lines = [f"{x} {y}\n"]
        for key, mass in terms:
            if isinstance(key, str):
                lines.append(f"{mass} {key}\n")
                continue
            family, pattern = key
            tokens = [mass, "pattern", family, len(pattern)]
            for name, count in pattern:
                tokens.extend([{"H": -1, "U": -2, "V": -3,"A":-4}.get(name, name), count])
            lines.append(" ".join(map(str, tokens)) + "\n")
        Path("search/output/fixed-table-lp").write_text("".join(lines))
    print(
        idx,
        "upper",
        float(upper),
        "optimum",
        float(r),
        "fixed-table lower",
        float(lower),
        flush=True,
    )
Path("search/output/duals").write_text(
    "".join(" ".join(map(str, [x, y, *uv])) + "\n" for (x, y), uv in duals.items())
)
