"""Read an active bin inequality from the independently checked LP lower certificate."""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, "verify")
from exact import model, read, tiny_layers
from lp import ScenarioLP

def evaluate(coefficients, dual):
    return sum(a*b for a,b in zip(coefficients, (1,*dual)))

def main():
    m = model("certificate/bounds", "certificate/proportions", "certificate/bands")
    heading, *terms = read("results/fixed-table-lp")
    x, y = map(F, heading)
    uvw = next(tuple(map(F, r[2:])) for r in read("certificate/duals") if r[:2] == heading)
    target = F(read("results/certificates")[-1][4])
    lp = ScenarioLP(m, tiny_layers(m, "certificate/bands"), x, y)
    for mass, rule, *data in terms:
        if rule != "pattern":
            continue
        fam, count = map(int, data[:2])
        off, cap, floor, items, density = lp.families[fam]
        assert len(data) == 2+2*count
        d = evaluate(density, uvw)
        entries = []
        for ident, n in zip(data[2::2], data[3::2]):
            s, coefficients = items[{"-1":"H", "-2":"U", "-3":"V","-4":"A"}.get(ident,ident)]
            entries.append((int(n), s, evaluate(coefficients, uvw)))
        remaining = cap-sum(n*s for n,s,w in entries)
        bound = off+remaining*d+sum(n*w for n,s,w in entries)
        if bound != target:
            continue
        assert remaining > floor
        print("scenario", x, y, "family", "gap" if off else "whole", "capacity", cap, "offset", off)
        print("minimum sand", floor, "remaining", remaining, "density", d)
        for n,s,w in entries:
            print("multiplicity", n, "size", s, "weight", w)
        print("exact maximum", bound)
        return
    raise ValueError("no active bin constraint")

if __name__ == "__main__":
    main()
