from pathlib import Path
from fractions import Fraction as F
import sys
from bisect import bisect_right
from round_table import read,emit,rounded_table
from bands import make
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'verify'))
from exact import model
src,d=map(Path,sys.argv[1:3]);d.mkdir(exist_ok=True,parents=True)
for f in ['bounds','reserves','bands']:(d/f).write_bytes((src/'certificate'/f).read_bytes())
(d/'global-anchors').write_text('width-scaled\n')
rounded_table(d,src/'search/output',d,10**8)
make(d)
m=model(d/'bounds',d/'proportions',d/'bands')
rs=[tuple(map(F,r)) for r in read(d/'duals')];xs=[r[0] for r in rs]
extra={F(r[0]) for r in read(Path(__file__).resolve().parent/"seed"/"extra-cuts")}
cuts=sorted(set(m[2]) | set(xs) | {r[1] for r in rs} | extra)
emit(d/'duals',((x,y,*rs[bisect_right(xs,x)-1][2:]) for x,y in zip(cuts,cuts[1:])))
