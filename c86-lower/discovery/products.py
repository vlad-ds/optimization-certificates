"""Screen sums and differences of products of known auxiliary factors."""
import json
from collections import Counter
import sys
import numpy as np
from flint import fmpz_poly
from scipy.fft import dct,idct
from score import nodes,density,HERE,quadrature,score,data

def run(trials,seed):
    rng=np.random.default_rng(seed)
    grid=65536
    th=np.pi*(np.arange(grid)+.5)/grid
    y=3+3*np.cos(th)
    m=dct(3*np.pi*np.sin(th)*np.interp(y,nodes,density,left=0,right=0))/(2*grid)
    u=idct(grid*np.r_[2*np.log(1.5),-2*m[1:]/np.arange(1,grid)])
    x,w=quadrature(4)
    order=np.argsort(x);cum=np.cumsum(w[order])
    points=np.interp((np.arange(1024)+.5)/1024,cum,x[order])
    base=[fmpz_poly(p[::-1]) for p in data['A']]
    base+= [fmpz_poly(p[::-1]) for p in json.loads((HERE/'mckee.json').read_text()) if p not in data['A']]
    old=set(tuple(int(a) for a in p.coeffs()) for p in base)
    prob=np.array([1/(2+f.degree())**2 for f in base]);prob/=prob.sum()
    mult=[(fmpz_poly([1]),set())]
    for _ in range(14000):
        ids=rng.choice(len(base),size=rng.integers(1,10),p=prob)
        poly=fmpz_poly([1]);idx=set()
        for i in ids:
            if poly.degree()+base[i].degree()>30:break
            poly*=base[i];idx.add(i)
        mult.append((poly,idx))
    seen=set();best=1.;freq=Counter()
    for i,j in rng.integers(0,len(mult),size=(trials,2)):
        a,sa=mult[i];b,sb=mult[j]
        if sa&sb:continue
        for p in (a+b,a-b):
            if p.degree()<2:continue
            for f,_ in p.factor()[1]:
                coef=tuple(int(t) for t in f.coeffs())
                if coef in seen or coef in old:continue
                seen.add(coef);freq[f.degree()]+=1
                # A unit shift of variables improves companion matrix conditioning.
                shifted=f(fmpz_poly([2,1]))
                rr=np.roots([float(a) for a in shifted.coeffs()[::-1]])+2
                mask=(abs(rr.imag)<1e-7)&(rr.real>=0)&(rr.real<=6)
                val=np.log(float(coef[-1]))+np.interp(rr[mask].real,y[::-1],u[::-1]).sum()
                val+=sum(np.log(abs(points-z)).mean() for z in rr[~mask])
                if val<best:
                    if f.degree()<24: val=score(coef[::-1],x,w)
                    if val<best:
                        best=val;print('minimum',best,coef[::-1],flush=True)
    print('pairs drawn',trials,'distinct new factors',len(seen),'degrees',dict(sorted(freq.items())))
if __name__=='__main__':run(200000,8603)
