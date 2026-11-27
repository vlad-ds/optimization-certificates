"""Generate a primal witness for the fixed-family ceiling."""
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from flint import fmpz_poly,ctx
from scipy.optimize import linprog, OptimizeWarning
import warnings
warnings.filterwarnings("ignore", message="Unrecognized options detected:.*threads.*", category=OptimizeWarning)
from refine import HERE,floats,potential

def fit(out):
    ctx.prec=128
    doc=json.loads((HERE/'giraudin.json').read_text())
    node=floats(doc['nodes'])
    rho=floats(doc['rho'])
    rho=rho/rho.sum()
    bins=96
    group=np.minimum(bins-1,(bins*(np.cumsum(rho)-rho/2)).astype(int))
    basis=np.stack([np.where(group==j,rho,0) for j in range(bins)])
    mass=basis.sum(axis=1)
    mean=basis@((node[:-2]+node[1:-1]+node[2:])/3)
    u,w=np.polynomial.legendre.leggauss(8);u=(1+u[:,None])/2
    dx=np.diff(node)
    q=(node[:-1]+u*dx).ravel()
    U=potential(q,node,rho).reshape(len(w),-1)
    left=np.sum(w[:,None]/2*dx*U*u,axis=0)
    right=np.sum(w[:,None]/2*dx*U*(1-u),axis=0)
    cross=basis@(2*(left[:-1]+right[1:])/(node[2:]-node[:-2]))
    E=-8.4287569234530446887e-8/floats(doc['rho']).sum()**2
    rows=[]
    for p,a in zip(doc['A'],doc['lamQ']):
        if not F(a):continue
        rr=np.array([float(z.real) for z,k in fmpz_poly(p[::-1]).complex_roots()])
        rows.append([sum(potential(rr,node,b)) for b in basis])
    rows=np.array(rows)
    # Small box radii and a positive linearization reserve leave room for
    # the second-order energy loss. The checker computes the full energy.
    scale=1e-6
    res=linprog(mean, A_ub=-np.vstack([rows,2*cross]), b_ub=np.r_[(rows.sum(axis=1)-2e-9)/scale,(E-2e-9)/scale],
          A_eq=mass[None,:],b_eq=[0],bounds=(-15,15),method='highs',options={'threads':1})
    assert res.success,res.message
    steps=np.rint(res.x*1e5).astype(int)
    factors=[1+F(int(x),10**11) for x in steps]
    exact=[F(x)*factors[j] for x,j in zip(doc['rho'],group)]
    massq=sum(exact)
    meanq=sum(v*(F(a)+F(b)+F(c))/3 for v,a,b,c in zip(exact,doc['nodes'],doc['nodes'][1:],doc['nodes'][2:]))/massq
    print('proposed fixed-family ceiling',float(meanq),'linearized energy',E+2*cross@(steps*1e-11),flush=True)
    out.write_text(json.dumps({'bins':bins,'steps':steps.tolist(),'scale':10**11},separators=(',',':'))+'\n')
if __name__=='__main__':
    import sys
    fit(Path(sys.argv[1]))
