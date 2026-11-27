"""Choose an affine tiny-weight profile; exact replay checks the resulting table."""
from fractions import Fraction as F
from pathlib import Path
import sys
import numpy as np
from bounded_oracle import oracle
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"verify"))
from exact import model, read, weights

def make(directory, limit):
    m = model(directory/"bounds", directory/"proportions", directory/"bands")
    assert not m.tiny_factors
    out = []
    grid = 10**24
    for r in read(directory/"duals"):
        x,y,u,v,w = map(F,r)
        if y > F(1,3):
            continue
        rho,unit,gap = weights(m,x,y,u,v,w)
        ratios = [(s,h/s) for s,h in unit]
        highest = max(q for s,q in ratios)
        if highest <= limit:
            chosen = max(rho,highest)
        else:
            chosen = rho
            # Prefer the coarser residual relaxation where discovery allows it.
            for cutoff in (F(1,8), F(1,16), F(1,24), F(1,40), F(1,64)):
                D = max([rho]+[q for s,q in ratios if s<=cutoff])
                if D == rho: break
                if D > limit: continue
                values = []
                for items,capacity,offset in [(unit,F(1),0),(gap,y,1)]:
                    candidates = [(s,h-D*s) for s,h in items if h>D*s and s<capacity]
                    if not candidates:
                        values.append(float(offset+capacity*D));continue
                    size = [-(-s*grid//1) for s,gain in candidates]
                    gains = np.array([float(gain) for s,gain in candidates])
                    base = float(offset+capacity*D)
                    _, profit = oracle(gains,size,grid,-(-capacity*grid//1)-1,1.565-base)
                    values.append(base+profit)
                if max(values) <= float(limit)-1e-8:
                    chosen = D
                    break
        if chosen > rho:
            out.append((x,y,chosen/rho))
    (directory/"tiny-weights").write_text("".join(f"{x} {y} {q}\n" for x,y,q in out))

if __name__ == "__main__":
    make(Path(sys.argv[1]), F(sys.argv[2]))
