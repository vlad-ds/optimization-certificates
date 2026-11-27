"""Move saturated regular count rates slightly inside a shared density cap."""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"verify"))
from exact import model, THIRD


def make(directory, peak):
    b,p,_,_,_ = model(directory/"bounds", directory/"proportions", directory/"bands")
    for j in range(b.index(THIRD)+1,len(b)):
        row = p[j]
        if len(row)<2: continue
        den = sum(i*a for i,a in row.items())
        density = 1/(den*b[j])
        cap = peak-F(4,10**6)
        if not cap < density < peak+F(2,10**6): continue
        small, large = min(row),max(row)
        fractions = {i:i*a/den for i,a in row.items()}
        change = min(fractions[small], (1/den-cap*b[j])/(F(1,small)-F(1,large)))
        fractions[small] -= change
        fractions[large] += change
        rates = {i:f/i for i,f in fractions.items() if f}
        normalizer = sum(rates.values())
        p[j] = {i:r/normalizer for i,r in rates.items()}
    (directory/"proportions").write_text("".join(f"{j} {i} {a}\n" for j,row in p.items() for i,a in row.items()))

if __name__ == "__main__":
    make(Path(sys.argv[1]), F(sys.argv[2]))
