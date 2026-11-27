#!/usr/bin/env python3
"""Empirical (floating-point, NOT rigorous) test of every inequality of the certificate chain on explicit
admissible step functions f:[-1,1]->[0,1], int f = 1.  For each f:
  1. Omega_f = max_x M_f(x)  (exact at grid shifts for equal-width step functions; M is piecewise linear)
  2. canonicalise by the symmetries f(t)->f(-t), f->1-f (both send M(x) to M(-x)); verify Omega unchanged
  3. find the certified box containing (E,A2,B2), load its certificate, evaluate each step:
     s1 = Omega*U - int psi M                       >= 0   (0<=M<=Omega)
     id1= int psi M - (int f Psi1 - int psi R)       == 0   (M = F1 - R, Fubini)
     s2 = int (kappa+delta) R - int psi R            >= 0   (kappa+delta >= even psi, R>=0, R even)
     id2= int kappa R - [k0 + beta(2m2-2E^2) + sum k_m(A_m^2+B_m^2)] == 0
     s3 = quadratic-term linearisation slack          >= 0   (tangents / secants on the box)
     s4 = int f Phi' - (lam - I)                      >= 0   (bathtub)
  and checks  Omega_f >= bound(box)  and  bound(box) < 0.380856.
Usage: sanity_check.py <certdir>
"""
import json, sys, os, glob, numpy as np
from fractions import Fraction as Fr
def M_and_R(f):
    n=len(f); h=2.0/n; g=1-f
    # knots x_k = k h, k=-(n-1)..(n-1) ; M(kh)=h sum_i f_i g_{i+k}, R(kh)=h sum_i f_i f_{i+k}
    N2=1<<int(np.ceil(np.log2(2*n)))
    F=np.fft.rfft(f,N2); G=np.fft.rfft(g,N2)
    cg=np.fft.irfft(np.conj(F)*G,N2); cf=np.fft.irfft(np.conj(F)*F,N2)
    ks=np.arange(-(n-1),n)
    M=h*cg[ks%N2]; R=h*cf[ks%N2]
    xk=np.concatenate([[-2.0],ks*h,[2.0]]); M=np.concatenate([[0],M,[0]]); R=np.concatenate([[0],R,[0]])
    return xk,M,R
def moments(f):
    n=len(f); h=2.0/n; a=-1+h*np.arange(n); b=a+h
    E=f@((b**2-a**2)/2); m2=f@((b**3-a**3)/3)
    def AB(w): return f@((np.sin(w*b)-np.sin(w*a))/w), f@((-np.cos(w*b)+np.cos(w*a))/w)
    return E,m2,AB
def pl_int(x1,y1,x2,y2,a=-2.0,b=2.0):
    """exact integral of product of two piecewise-linear functions (Simpson on merged knots)"""
    xs=np.union1d(x1,x2); xs=xs[(xs>=a)&(xs<=b)]
    mid=(xs[:-1]+xs[1:])/2
    F=lambda x: np.interp(x,x1,y1)*np.interp(x,x2,y2)
    return np.sum((xs[1:]-xs[:-1])*(F(xs[:-1])+4*F(mid)+F(xs[1:]))/6)
def load_cert_float(c):
    g=lambda s: float(Fr(s))
    d=dict(N=c['N'],K=c['K'],u=np.array([g(x) for x in c['u']]),v=np.array([g(x) for x in c['v']]),k0=g(c['k0']),lam=g(c['lam']),
           bp=np.array([g(x) for x in c['bp']]),e0=np.array([g(x) for x in c['e0']]),bm=g(c['bm']),nuE=np.array([g(x) for x in c['nuE']]),
           km=np.array([[g(x) for x in r] for r in c['km']]),A0=np.array([[g(x) for x in r] for r in c['A0']]),B0=np.array([[g(x) for x in r] for r in c['B0']]),
           E=[g(x) for x in c['box']['E']])
    m=c['modes']['2']; d.update(p=[g(x) for x in m['A']],q=[g(x) for x in m['B']],kp=g(m['kp']),nu=np.array([g(x) for x in m['nu']]))
    return d
def chain(f,c,res):
    d=load_cert_float(c); N=d['N']; K=d['K']; hM=2.0/N; y=-2+hM*np.arange(2*N+1); psi=d['u']-d['v']
    U=hM*(d['u'].sum()-(d['u'][0]+d['u'][-1])/2)
    xk,M,R=M_and_R(f); Om=M.max()
    n=len(f); h=2.0/n; E,m2,AB=moments(f)
    ws=np.pi*np.arange(1,K+1)/2
    A=np.zeros(K+1);B=np.zeros(K+1)
    for m in range(1,K+1): A[m],B[m]=AB(ws[m-1])
    out={}
    IpsiM=pl_int(y,psi,xk,M); out['s1 = Omega*U - int psi M (>=0)']=Om*U-IpsiM
    # Psi1(t)=int_{-1-t}^{1-t} psi ; integrate f*Psi1 by fine Simpson on each f-step (Psi1 piecewise quadratic)
    P=np.concatenate([[0],np.cumsum(hM*(psi[:-1]+psi[1:])/2)])
    def Pc(z):
        k=np.clip(np.floor((z+2)/hM).astype(int),0,2*N-1); s=z-y[k]
        return P[k]+psi[k]*s+(psi[k+1]-psi[k])*s*s/(2*hM)
    Psi1=lambda t: Pc(1-t)-Pc(-1-t)
    tk=np.union1d(-1+h*np.arange(n+1),-1+hM*np.arange(N+1)); tm=(tk[:-1]+tk[1:])/2
    fval=lambda t: f[np.clip(np.floor((t+1)/h).astype(int),0,n-1)]
    simpson=lambda F: np.sum((tk[1:]-tk[:-1])*(F(tk[:-1]+1e-15)+4*F(tm)+F(tk[1:]-1e-15))/6)
    IfPsi1=simpson(lambda t: fval(t)*Psi1(t))
    IpsiR=pl_int(y,psi,xk,R)
    out['id1 = int psi M - (int f Psi1 - int psi R) (==0)']=IpsiM-(IfPsi1-IpsiR)
    # kappa
    beta=d['bp'].sum()-d['bm']; kc=np.zeros(K+1); kc[2]+=d['kp']
    for j in range(len(d['bp'])): kc[1:]-=d['km'][j]
    kap=lambda x: d['k0']+beta*x*x+np.cos(np.outer(x,ws))@kc[1:]
    # int kappa R: Gauss-Legendre on each knot interval of R
    gx,gw=np.polynomial.legendre.leggauss(8)
    a=xk[:-1]; b=xk[1:]; X=(a[:,None]+b[:,None])/2+(b-a)[:,None]/2*gx[None,:]; Wt=(b-a)[:,None]/2*gw[None,:]
    IkR=np.sum(Wt*kap(X.ravel()).reshape(X.shape)*np.interp(X,xk,R))
    form=d['k0']+beta*(2*m2-2*E**2)+np.sum(kc[1:]*(A[1:]**2+B[1:]**2))
    out['id2 = int kappa R - quadratic form (==0)']=IkR-form
    delta=res.get('delta',0.0)
    out['s2 = int (kappa+delta) R - int psi R (>=0)']=IkR+delta*1.0-IpsiR
    # s3: quadratic linearisation slack
    s3=0.0
    for j in range(len(d['bp'])): s3+=2*d['bp'][j]*(E**2-(2*d['e0'][j]*E-d['e0'][j]**2))
    e1,e2=d['E']; s3+=2*d['bm']*(((e1+e2)*E-e1*e2)-E**2)
    p1,p2=d['p']; q1,q2=d['q']; s3+=d['kp']*(((p1+p2)*A[2]-p1*p2)-A[2]**2+((q1+q2)*B[2]-q1*q2)-B[2]**2)
    for j in range(len(d['bp'])):
        s3+=np.sum(d['km'][j]*((A[1:]-d['A0'][j])**2+(B[1:]-d['B0'][j])**2))
    s3+=d['nuE'][0]*(E-e1)+d['nuE'][1]*(e2-E)+d['nu'][0]*(A[2]-p1)+d['nu'][1]*(p2-A[2])+d['nu'][2]*(B[2]-q1)+d['nu'][3]*(q2-B[2])
    out['s3 = linearisation + box-multiplier slack (>=0)']=s3
    # final chain: Omega*U >= C - delta + int f Phi'  where int f Phi' = IfPsi1 - quad + ... ; compute lin bound directly
    lin = IfPsi1 - form - s3     # = C + int f Phi'  (algebraic identity)
    bound=res['bound']
    out['chain: Omega*U - (lin - delta) (>=0)']=Om*U-(lin-delta)
    out['final: (lin-delta)/U - certified bound (>=0, bathtub slack)']=(lin-delta)/U-bound
    return Om,(E,A[2],B[2]),out
def canon(f):
    E,m2,AB=moments(f); A2,B2=AB(np.pi)
    ops=[]
    if E<0: f=f[::-1].copy(); ops.append('reflect')
    E,m2,AB=moments(f); A2,B2=AB(np.pi)
    if A2<0: f=1-f[::-1]; ops.append('reflect+complement')
    return f,ops
def find_box(idx,p):
    tol=1e-12
    hits=[b for b in idx['boxes'] if b['b'][0]-tol<=p[0]<=b['b'][1]+tol and b['b'][2]-tol<=p[1]<=b['b'][3]+tol and b['b'][4]-tol<=p[2]<=b['b'][5]+tol]
    return hits
if __name__=="__main__":
    sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
    import certify_arb
    cdir=sys.argv[1]; idx=json.load(open(os.path.join(cdir,'index.json')))
    UB=0.380856
    tests={}
    n=1200; x=-1+(2/n)*(np.arange(n)+0.5)
    tests['constant 1/2']=np.full(n,0.5)
    tests['indicator [-1/2,1/2]']=(np.abs(x)<0.5).astype(float)
    tests['indicator [0,1]']=(x>0).astype(float)
    tests['1/2+0.45 cos(pi t)']=0.5+0.45*np.cos(np.pi*x)
    rng=np.random.default_rng(1); r=rng.random(n); r=r/r.mean()*0.5
    while r.max()>1: r=np.minimum(r,1); r=r/r.mean()*0.5
    tests['random step (n=1200)']=r
    here=os.path.dirname(os.path.abspath(__file__))
    gp=os.path.join(here,'..','explore','good_f_240.npy')
    if os.path.exists(gp): tests['SLP-optimised step (n=240)']=np.load(gp)
    ap=os.path.join(here,'..','ext','atris','construction.json')
    if os.path.exists(ap):
        vals=json.load(open(ap))['values']; fa=np.array([float(Fr(s)) for s in vals]); fa*= (len(fa)/2)/fa.sum()
        tests['Atris 2026 record (114688 steps, 0.3808586)']=fa
    allok=True
    for name,f in tests.items():
        f=np.clip(f,0,1); n=len(f); assert abs(f.sum()*2/n-1)<1e-9, name
        Om0=M_and_R(f)[1].max()
        fc,ops=canon(f); Om=M_and_R(fc)[1].max()
        E,m2,AB=moments(fc); A2,B2=AB(np.pi)
        hits=find_box(idx,(E,A2,B2))
        print(f"\n=== {name}: Omega={Om0:.10f} (canonical {Om:.10f}, ops={ops})  E={E:.5f} A2={A2:.5f} B2={B2:.5f}  boxes hit={len(hits)}")
        if abs(Om-Om0)>1e-12: print('  SYMMETRY CHECK FAILED'); allok=False
        for hb in hits:
            c=json.load(open(os.path.join(cdir,hb['file'])))
            if c.get('type')=='infeasible':
                print('  box is certified infeasible -- CONTRADICTION'); allok=False; continue
            res,_=certify_arb.verify(c,None,8,verbose=False)
            res['bound']=res['bound_lower']
            Omc,p,out=chain(fc,c,res)
            print(f"  box {tuple(round(z,5) for z in hb['b'])}: certified bound {res['bound']:.7f}  (Omega - bound = {Om-res['bound']:.3e})")
            for k,v in out.items():
                if v is None: continue
                flag='' 
                if '>=0' in k and v< -1e-9: flag='  <-- NEGATIVE'; allok=False
                if '==0' in k and abs(v)>1e-7: flag='  <-- NONZERO'; allok=False
                print(f"     {k}: {v:+.3e}{flag}")
            if not (Om>=res['bound']): print('  BOUND CHECK FAILED (Omega_f < certified bound!)'); allok=False
            else: print(f'  OK: Omega_f >= certified box bound')
    tgt=float(Fr(idx['target'])) if 'target' in idx else None
    if tgt is not None:
        print(f"\nglobal certified bound (target) = {tgt}  < 0.380856 ? {tgt<UB}")
        if not tgt<UB: allok=False
    print('\nALL SANITY CHECKS PASSED' if allok else '\nSOME SANITY CHECK FAILED')
