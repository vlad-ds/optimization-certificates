import sys
# usage: mkspec.py T md  L:p/q/r R:p/q/r ...   (angle with sin=p/r, cos=q/r)
T,md=sys.argv[1],sys.argv[2]; cons=sys.argv[3:]
lines=[f"{T} 1e-9 {md} {len(cons)}"]; dims=[]
for i,cs in enumerate(cons):
    t,v=cs.split(':'); p,q,r=map(int,v.split('/'))
    s=p/r; c=q/r; lines.append(f"{t} {c!r} {s!r}")
    hr=(-(s+c),1.0) if t=='L' else (0.0,1+s+c)
    if i>0: dims.append((-5,5))
    dims.append(hr)
for a,b in dims: lines.append(f"{a!r} {b!r}")
print("\n".join(lines))
