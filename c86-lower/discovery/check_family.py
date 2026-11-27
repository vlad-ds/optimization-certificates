"""Rigorous primal obstruction for McKee and Liang–Wu Table 1 families plus Tomar's auxiliaries."""
import json
from pathlib import Path
from fractions import Fraction
from flint import arb, acb, fmpq, fmpz_poly, ctx
ctx.prec=256
HERE=Path(__file__).resolve().parent
def rat(x): return arb(fmpq(x))
def check():
    data=json.loads((HERE/'giraudin.json').read_text())
    nodes=[rat(v) for v in data['nodes']]
    raw=list(map(Fraction,data['rho']))
    fit=json.loads((HERE/'family-weights.json').read_text())
    groups,steps,scale=fit['bins'],fit['steps'],fit['scale']
    assert len(steps)==groups and groups>0 and scale>0
    total=sum(raw);running=Fraction(0);weights=[]
    for v in raw:
        group=min(groups-1,int(groups*(running+v/2)/total));running+=v
        weights.append(rat(str(v*(1+Fraction(steps[group],scale)))))

    assert len(nodes)==len(weights)+2 and all(b>a for a,b in zip(nodes,nodes[1:]))
    assert all(v>=0 for v in weights) and nodes[0]>0 and nodes[-1]<8
    mass=sum(weights)
    assert mass>0
    mean=sum(r*(a+b+c)/3 for r,a,b,c in zip(weights,nodes,nodes[1:],nodes[2:]))/mass
    print('mean',mean,flush=True)
    assert mean < rat('1802224705451/1000000000000')
    heights=[arb(0)]+[2*w/(mass*(b-a)) for w,a,b in zip(weights,nodes,nodes[2:])]+[arb(0)]
    slopes=[arb(0)]+[(v-u)/(b-a) for a,b,u,v in zip(nodes,nodes[1:],heights,heights[1:])]+[arb(0)]
    delta=[b-a for a,b in zip(slopes,slopes[1:])]
    ps=list(dict.fromkeys(tuple(p) for p in (json.loads((HERE/'mckee.json').read_text())+json.loads((HERE/'liang-wu.json').read_text())+data['A'])))
    minscore=None
    for p in ps:
        score=arb(p[0]).log()
        q=fmpz_poly(list(reversed(p)))
        roots=q.complex_roots()
        assert sum(k for z,k in roots)==len(p)-1
        for z,k in roots:
            # Real part of an analytic twice-primitive of log(z-t).
            if z.imag==0:
                zz=z.real
                terms=(arb(0) if h==0 else h*h*(abs(h).log()/2-rat34) for h in (zz-a for a in nodes))
                hpot=sum(w*t for w,t in zip(delta,terms))
            else:
                terms=((h*h*(h.log()/2-rat34)).real for h in (z-a for a in nodes))
                hpot=sum(w*t for w,t in zip(delta,terms))
            score+=k*hpot
        assert score>0,(p,score)
        if minscore is None or score < minscore: minscore=score
    assert minscore > rat('19999/10000000000000')
    print('polynomials',len(ps),'minimum certified score',minscore,flush=True)
    # Retain the complete fourth primitive, including its quartic term.
    energy=arb(0)
    constant=rat('25/288')
    active=[(x,c) for x,c in zip(nodes,delta) if not c.is_zero()]
    for i,(x,weight) in enumerate(active):
        if not weight: continue
        row=arb(0)
        for j in range(i):
            h=x-active[j][0]
            sq=h*h
            row+=active[j][1]*sq*sq*(h.log()/24-constant)
        energy+=2*weight*row
    assert energy>rat('1993/1000000000000'),energy
    print('certified energy',energy,flush=True)
    print('PASS family cap < 1.802224705451')
rat34=rat('3/4')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions must be enabled')
    check()
