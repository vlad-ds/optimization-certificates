"""Optimize Giraudin's hats by a scalar and reweight the auxiliary polynomials."""
import os
for name in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','RAYON_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[name]='1'
import argparse,json
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.special import xlogy
from scipy.optimize import linprog, OptimizeWarning
import warnings
warnings.filterwarnings("ignore", message="Unrecognized options detected:.*threads.*", category=OptimizeWarning)
from flint import arb,fmpq,fmpz_poly,ctx
HERE=Path(__file__).resolve().parent
def floats(seq):
    return np.array([float(F(t)) for t in seq])
def potential(x,nodes,rho):
    height=np.r_[0,2*rho/(nodes[2:]-nodes[:-2]),0]
    h=np.diff(nodes)/2
    c=nodes[:-1]+h
    mass=h*(height[:-1]+height[1:])
    skew=h*np.diff(height)
    active=(mass!=0)|(skew!=0)
    c,h,mass,skew=[v[active] for v in (c,h,mass,skew)]
    result=[]
    for i in range(0,len(x),32):
        dist=x[i:i+32,None]-c
        near=np.abs(dist)<8*h
        ratio=np.divide(h,dist,out=np.zeros_like(dist),where=~near)
        # Average of u^k over [-1,1] is 1/(k+1) for even k.
        r2=ratio**2
        even=np.full_like(dist,-1/(10*11))
        odd=np.full_like(dist,-1/(9*11))
        for j in (8,6,4,2):
            even=-1/(j*(j+1))+r2*even
            odd=-1/((j-1)*(j+1))+r2*odd
        g=(np.log(np.where(near,1,abs(dist)))+r2*even)*mass+ratio*odd*skew
        row,col=np.nonzero(near)
        s=dist[row,col]/h[col]
        a,b=s+1,s-1
        la=xlogy(a,abs(a)); lb=xlogy(b,abs(b))
        mean=(la-lb)/2-1
        odd=s*mean-(a*la-b*lb)/4+(a*a-b*b)/8
        g[row,col]=mass[col]*(np.log(h[col])+mean)+skew[col]*odd
        result.extend(g.sum(axis=1))
    return np.array(result)
def run(out,bins=128,proposals=()):
    ctx.prec=256
    doc=json.loads((HERE/'giraudin.json').read_text())
    active=[i for i,v in enumerate(doc['lamQ']) if F(v)>0]
    polys=[doc['A'][i] for i in active]
    lam=floats([doc['lamQ'][i] for i in active])
    for candidate in proposals:
        if candidate not in polys:
            polys.append(candidate)
            lam=np.r_[lam,0.]
            active.append(None)
    nodes=floats(doc['nodes']); rho=floats(doc['rho'])
    roots=[np.array([float(z.real) for z,m in fmpz_poly(p[::-1]).complex_roots()]) for p in polys]
    mesh=np.sort(np.r_[nodes,np.linspace(.010001,7.99999,4001)])
    x=np.unique(np.r_[mesh,*[mesh[:-1]+f*np.diff(mesh) for f in (.125,.25,.5,.75,.875)]])
    base_energy=-8.42875692345304468873655e-8
    target0=1.802224600
    # Disjoint groups of adjacent hats allow the density to change shape.
    labels=np.minimum(bins-1,(bins*(np.cumsum(rho)-rho/2)/rho.sum()).astype(int))
    basis=np.stack([np.where(labels==j,rho,0) for j in range(bins)])
    mass=rho.sum()
    u,w=np.polynomial.legendre.leggauss(6)
    u=(1+u[:,None])/2
    dx=np.diff(nodes)
    quad=(nodes[:-1]+u*dx).ravel()
    Uq=potential(quad,nodes,rho).reshape(u.shape[0],-1)
    # Integrals of U_g against each mass-one hat.
    left=np.sum(w[:,None]/2*dx*Uq*u,axis=0)
    right=np.sum(w[:,None]/2*dx*Uq*(1-u),axis=0)
    integral=2*(left[:-1]+right[1:])/(nodes[2:]-nodes[:-2])
    de=2*(basis@integral)/mass-base_energy*basis.sum(axis=1)/mass**2
    def columns(x):
        logq=np.stack([np.sum(np.log(np.maximum(abs(x[:,None]-rr),1e-90)),axis=1) for rr in roots],axis=1)
        ug=-2*np.stack([potential(x,nodes,b) for b in basis],axis=1)
        return logq,ug
    logs,ug=columns(x)
    for step in range(6):
        pot=ug.sum(axis=1)+base_energy/mass
        val=x+pot-logs@lam
        ix=np.flatnonzero(val<target0+1e-4)
        scale=1e-8
        r=linprog(np.r_[np.zeros(len(lam)+bins),-1], A_ub=np.c_[logs[ix],-(ug[ix]+de),np.ones(len(ix))],b_ub=(val[ix]-target0)/scale,
                  bounds=[((-700,700) if old>0 else (0,700)) for old in lam]+[(-1200,1200)]*bins+[(None,None)],method='highs',options={'threads':1})
        assert r.success,r.message
        steps=np.rint(r.x[:-1]*100).astype(int)
        candidate=val-logs@(steps[:len(lam)]*1e-10)+(ug+de)@(steps[len(lam):]*1e-10)
        print('exchange',step,'points',len(x),'old',min(val),'optimized',min(candidate),flush=True)
        if step==5: break
        lows=1+np.flatnonzero((candidate[1:-1]<candidate[:-2]) &
              (candidate[1:-1]<=candidate[2:]) & (candidate[1:-1]<target0+1.0e-6))
        extra=np.unique(np.r_[(x[lows]+x[lows-1])/2,(x[lows]+x[lows+1])/2])
        nq,nu=columns(extra)
        x=np.r_[x,extra];order=np.argsort(x);x=x[order]
        logs=np.vstack([logs,nq])[order];ug=np.vstack([ug,nu])[order]
    print('rounded perturbations',steps,flush=True)
    # The reserve protects against mesh interpolation; only full verification
    # establishes the rounded target.
    chosen=int(np.floor((min(candidate)-2.e-9)*1e9))
    factors=[1+F(int(k),10**10) for k in steps[len(lam):]]
    newrho=[F(a)*factors[j] for a,j in zip(doc['rho'],labels)]
    def qq(z):
        q=F(z);return f'{q.numerator}/{q.denominator}'
    lines=['SSSH1',f'{chosen}/1000000000 1/100 8/1',str(len(polys))]
    for i,p,rr,step in zip(active,polys,roots,steps):
        base=F(doc['lamQ'][i]) if i is not None else F(0)
        lines.append(' '.join([qq(base+F(int(step),10**10)),str(len(p)-1),*map(str,p)]))
        for z in sorted(rr):
            # Proof of these guesses comes from sign changes of the integer polynomial.
            if z==round(z) and fmpz_poly(p[::-1])(round(z))==0: lo=hi=F(round(z))
            else:
                precise=min(fmpz_poly(p[::-1]).complex_roots(),key=lambda pair: abs(float(pair[0].real)-z))[0].real
                lo=F(int((precise*2**100).floor().unique_fmpz()),2**100);hi=lo+F(1,2**100)
            lines.append(f'{qq(lo)} {qq(hi)}')
    lines.extend([str(len(nodes)),qq(sum(newrho)),*(qq(a) for a in doc['nodes']),*(qq(a) for a in newrho)])
    out.write_text('\n'.join(lines)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('--bins',type=int,default=128);args=p.parse_args();run(args.output,args.bins)
