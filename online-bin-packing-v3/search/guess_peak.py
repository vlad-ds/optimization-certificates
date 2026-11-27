"""Read the largest density of the first unpolished whole-bin pricing row."""
from pathlib import Path
from fractions import Fraction as F
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"verify"))
from exact import model, read, weights
d = Path(sys.argv[1])
m = model(d/"bounds", d/"proportions", d/"bands")
row = tuple(map(F,read(d/"duals")[0]))
_, items, _ = weights(m, *row)
print(F(-(-max(h/s for s,h in items)*10**8//1),10**8))
