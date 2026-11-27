"""Search for additional integer polynomial constraints by weighted LLL."""
import argparse
import json
from collections import Counter
from flint import fmpz_poly, fmpz_mat
import numpy as np
from scipy.fft import dct, idct
from score import nodes, density, data, HERE, score, quadrature

def search(rounds, seed, upper_degree, recursive=False):
    rng = np.random.default_rng(seed)
    # Arcsine coordinates for a smooth evaluation of the reference potential.
    n = 32768
    theta = np.pi*(np.arange(n)+.5)/n
    mesh = 3+3*np.cos(theta)
    mass = 3*np.pi*np.sin(theta)*np.interp(mesh,nodes,density,left=0,right=0)
    moments = dct(mass)/ (2*n)
    phi = -2*moments[1:]/np.arange(1,n)
    potential = idct(np.r_[2*np.log(1.5),phi]*n)
    def real_u(z):
        return np.interp(z, mesh[::-1], potential[::-1])
    x, w = quadrature(3)
    ix = np.argsort(x)
    cdf = np.cumsum(w[ix])
    quantiles = lambda u: np.interp(u,cdf,x[ix])
    empirical=quantiles((np.arange(501)+.5)/501)
    def fast(p):
        # Exact recentering stabilizes the companion matrix for clustered small roots.
        recentered=fmpz_poly(list(reversed(p)))(fmpz_poly([2,1]))
        roots = np.roots([float(a) for a in recentered.coeffs()[::-1]])+2
        real=roots.real
        mask=(np.abs(roots.imag)<1e-6)&(real>=0)&(real<=6)
        return np.log(float(p[0]))+real_u(real[mask]).sum()+sum(np.log(abs(empirical-z)).mean() for z in roots[~mask])
    known = {tuple(p) for p in data['A']}
    best=1
    seen=set()
    hist=Counter()
    violations=[]
    for i in range(rounds):
        deg=int(rng.integers(8,upper_degree+1))
        count=int(rng.uniform(1.08,3.0)*(deg+1))+1
        pts=quantiles((np.arange(count)+rng.uniform(.02,.98,count))/count)
        u=real_u(pts)
        weights=np.exp(-deg*rng.uniform(.75,1.25)*u)
        if recursive:
            # Seek a small L2 norm relative to a product with nearly zero
            # logarithmic integral. Nearby short integer vectors can provide
            # genuinely new factors, including ones with complex roots.
            parts=list(data['A'])
            parts=[p for p in parts if p!=[1,-6,9,-1]]
            log_ref=np.zeros_like(pts)
            left=deg
            while left:
                choices=[p for p in parts if len(p)-1<=left]
                p=choices[rng.integers(len(choices))]
                rr=np.roots(p)
                log_ref+=np.sum(np.log(abs(pts[:,None]-rr)),axis=1)
                left-=len(p)-1
            mix=rng.uniform(.4,1.2)
            weights=np.exp(np.clip(-mix*log_ref-(1-mix)*deg*u,-80,80))
        # Each coordinate is an evaluation at a fixed dyadic rational.
        # Integer arithmetic preserves the transformation at higher degrees.
        denom=2**24
        coords=[int(round(t*denom)) for t in pts]
        fixed=[int(round(e*2**100)) for e in weights]
        rows=[[v*z**k//denom**k for z,v in zip(coords,fixed)] for k in range(deg+1)]
        _,t=fmpz_mat(rows).lll(transform=True)
        base=[fmpz_poly(row) for row in t.tolist()]
        trials=base+[a+b for a,b in zip(base,base[1:])]+[a-b for a,b in zip(base,base[1:])]
        for poly in trials:
            for f,_ in poly.factor()[1]:
                p=tuple(int(v) for v in reversed(f.coeffs()))
                if p in known or p in seen: continue
                seen.add(p)
                hist[len(p)-1]+=1
                val=fast(p)
                if val<best+.005:
                    val=score(p,x,w) if len(p)<20 else val
                    if val<best:
                        if val < -1e-4: violations.append(list(p))
                        best=val
                        print(i,'minimum',val,p,flush=True)
        if (i+1)%100==0: print('rounds',i+1,'distinct',len(seen),flush=True)
    print('degrees',dict(sorted(hist.items())), 'total',len(seen))
    return violations
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--rounds',type=int,default=500)
    parser.add_argument('--seed',type=int,default=86)
    parser.add_argument('--degree',type=int,default=22)
    parser.add_argument('--recursive',action='store_true')
    args=parser.parse_args()
    search(args.rounds,args.seed,args.degree,args.recursive)
