"""Generate rational dual certificates; all numerical proposals require verification."""
import argparse
import json
import os
from pathlib import Path
for variable in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS","RAYON_NUM_THREADS"):
    os.environ[variable]="1"
import numpy as np
import cvxpy as cp
from scipy.optimize import linprog, OptimizeWarning
import warnings
warnings.filterwarnings("ignore", message="Unrecognized options detected:.*threads.*", category=OptimizeWarning)
from score import HERE, data

ROOT=HERE.parent
FAMILIES={
    'schur': (1.6487, 12, [[1,0]]),
    'siegel': (1.73361, 20, [[1,0],[1,-1]]),
    'smyth': (1.7719, 0, json.loads((HERE/'mckee.json').read_text())[:35]),
    'flammang': (1.7928, 96, data['A']),
}
def generate(name,out):
    target,n,polys=FAMILIES[name]
    # Nodes are for discovery only. Polynomial factorizations in the certifiers
    # are unnecessary because the certifiers enclose the original integers.
    den=10**10
    x=8*(1-np.cos((np.arange(3201)+.39)*np.pi/3202))
    x=np.unique(np.r_[x,.01,16])
    logs=np.array([np.log(np.maximum(1.e-100,abs(np.polyval(p,x)))) for p in polys]).T
    if n:
        k=np.arange(1,n+1)
        T=np.polynomial.chebyshev.chebvander(x/8-1,n)[:,1:]
        m=cp.Variable()
        c=cp.Variable(len(polys),nonneg=True)
        L=cp.Variable(nonneg=True)
        v=cp.Variable(n)
        e=cp.Variable()
        const=np.log(4)
        constraints=[m+logs@c+L*const+e <= x+4*(T/k)@v,
                     2*cp.quad_over_lin(cp.multiply(1/np.sqrt(k),v),L)<=e]
        if name=='schur':
            constraints.append(m <= 16+L*const-e-4*cp.sum(cp.abs(v)/k)-(c[0]+2*L)*np.log(16))
        p=cp.Problem(cp.Maximize(m),constraints)
        p.solve(solver='CLARABEL',max_iter=250,max_threads=1)
        m,c,L,mom=float(m.value),c.value,float(L.value),v.value/float(L.value)
    else:
        r=linprog(np.r_[np.zeros(len(polys)),-1.],A_ub=np.c_[logs,np.ones(len(x))],b_ub=x,bounds=(0,None),method='highs',options={'threads':1})
        m,c,L,mom=-r.fun,r.x[:-1],0,[]
    def integer(v): return int(round(den*float(v)))
    weights=[(integer(w),p) for w,p in zip(c,polys) if integer(w)>10]
    # Integer-only format with one common positive denominator.
    target_int=integer(target)
    lines=['SSS1',f'{den} {target_int} 1 1000000000000 16',f'{integer(L)} {n} {den}'," ".join(str(integer(z)) for z in mom),str(len(weights))]
    for w,p in weights: lines.append(' '.join(map(str,[w,len(p)-1,*p])))
    out.write_text('\n'.join(lines)+'\n')
    print(name,'mesh optimum',m,'target',target_int/den, 'polys',len(weights),'modes',n)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('family',choices=[*FAMILIES,"record"])
    p.add_argument('output',type=Path)
    args=p.parse_args()
    if args.family=='record':
        from lattice import search
        from refine import run
        extra=search(500,86,22)
        run(args.output,128,extra)
    else:
        generate(args.family,args.output)
