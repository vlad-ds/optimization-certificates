#!/usr/bin/env python3
"""Rigorous verifier #1 (python-flint arb ball arithmetic) for C_1b lower-bound box certificates.

Theorem checked (see PROOF.md): for every measurable f:[-1,1]->[0,1] with int f = 1 whose
  E=int t f, A_m=int f cos(pi m t/2), B_m=int f sin(pi m t/2) lie in the certificate's box,
  sup_x M(x) >= (C - delta + lam - I)/U   where every quantity is computed below with outward rounding.
Usage: certify_arb.py cert.json [--target T] [--sub S]
"""
import json, sys
from fractions import Fraction as Fr
from flint import arb, ctx
ctx.prec = 200
def Q(s): return Fr(s)                     # exact rational from decimal string
def A(q): return arb(q.numerator)/arb(q.denominator) if isinstance(q,Fr) else arb(q)
def verify(cert, target=None, sub=8, verbose=True):
    N=cert['N']; K=cert['K']; assert cert.get('P',2)==2
    hM=Fr(2,N); nn=2*N+1
    u=[Q(x) for x in cert['u']]; v=[Q(x) for x in cert['v']]
    assert len(u)==nn and len(v)==nn
    psi=[u[k]-v[k] for k in range(nn)]
    k0=Q(cert['k0']); lam=Q(cert['lam'])
    bp=[Q(x) for x in cert['bp']]; e0=[Q(x) for x in cert['e0']]; bm=Q(cert['bm'])
    e1,e2=[Q(x) for x in cert['box']['E']]; nuE=[Q(x) for x in cert['nuE']]
    km=[[Q(x) for x in r] for r in cert['km']]; A0=[[Q(x) for x in r] for r in cert['A0']]; B0=[[Q(x) for x in r] for r in cert['B0']]
    nT=len(bp)
    modes={int(m):d for m,d in cert['modes'].items()}
    # ---- sign checks
    nonneg=u+v+bp+[bm]+nuE+[x for r in km for x in r]
    for m,d in modes.items(): nonneg+= [Q(d['kp'])]+[Q(x) for x in d['nu']]
    assert all(x>=0 for x in nonneg), "sign condition violated"
    assert e1<=e2 and e1>=0
    for m,d in modes.items():
        assert 1<=m<=K and Q(d['A'][0])<=Q(d['A'][1]) and Q(d['B'][0])<=Q(d['B'][1])
    # ---- U = int u (u piecewise linear, trapezoid exact)
    U=hM*(sum(u)-(u[0]+u[-1])/2)
    assert U>0
    # ---- kappa coefficients:  kappa(x)=k0+beta x^2+sum_m kc[m] cos(w_m x)
    beta=sum(bp)-bm
    kc=[Fr(0)]*(K+1)
    for m,d in modes.items(): kc[m]+=Q(d['kp'])
    for j in range(nT):
        for i in range(K): kc[i+1]-=km[j][i]
    # ---- constant C (exact rational)
    C=-k0-2*sum(bp[j]*e0[j]**2 for j in range(nT))+2*bm*e1*e2+nuE[0]*e1-nuE[1]*e2
    for m,d in modes.items():
        p1,p2=Q(d['A'][0]),Q(d['A'][1]); q1,q2=Q(d['B'][0]),Q(d['B'][1]); nu=[Q(x) for x in d['nu']]
        C+=Q(d['kp'])*(p1*p2+q1*q2)+nu[0]*p1-nu[1]*p2+nu[2]*q1-nu[3]*q2
    for j in range(nT):
        for i in range(K): C-=km[j][i]*(A0[j][i]**2+B0[j][i]**2)
    # ---- smooth part of Phi': poly coefficients (exact) + trig coefficients ccos[m], csin[m]
    # poly: c2 t^2 + c1 t
    c2=-2*sum(bp)+2*bm
    c1=4*sum(bp[j]*e0[j] for j in range(nT))-2*bm*(e1+e2)-nuE[0]+nuE[1]
    ccos=[Fr(0)]*(K+1); csin=[Fr(0)]*(K+1)
    for m,d in modes.items():
        p1,p2=Q(d['A'][0]),Q(d['A'][1]); q1,q2=Q(d['B'][0]),Q(d['B'][1]); nu=[Q(x) for x in d['nu']]; kp=Q(d['kp'])
        ccos[m]+=-kp*(p1+p2)-nu[0]+nu[1]; csin[m]+=-kp*(q1+q2)-nu[2]+nu[3]
    for j in range(nT):
        for i in range(K):
            ccos[i+1]+=2*km[j][i]*A0[j][i]; csin[i+1]+=2*km[j][i]*B0[j][i]
    pi=arb.pi()
    w=[pi*m/2 for m in range(K+1)]
    accos=[A(x) for x in ccos]; acsin=[A(x) for x in csin]; akc=[A(x) for x in kc]
    # ---- cumulative P at nodes (exact), psi PL
    P=[Fr(0)]*nn
    for k in range(nn-1): P[k+1]=P[k]+hM*(psi[k]+psi[k+1])/2
    def cell_poly_P(k):
        # on node cell k: P(y_k+s)=P_k+psi_k s+(psi_{k+1}-psi_k) s^2/(2hM)
        return P[k],psi[k],(psi[k+1]-psi[k])/(2*hM)
    # ---- I = int_{-1}^{1} (lam - Phi')_+ : t-cells k=0..N-1, t in [-1+k hM, -1+(k+1)hM]
    # Psi1(t)=P(1-t)-P(-1-t).  1-t in node cell kh=2N-1-k (s_h = 1-t - y_kh = hM - tau), -1-t in node cell kl=N-1-k (s_l = hM - tau), tau=t-t_k
    I=arb(0); lamA=A(lam); Fsub=Fr(1,sub)
    minslack=None
    for k in range(N):
        tk=-1+k*hM
        kh=2*N-1-k; kl=N-1-k
        ah,bh,ch=cell_poly_P(kh); al,bl,cl=cell_poly_P(kl)
        # Psi1 as poly in tau: (ah-al) + (bh-bl)(hM-tau) + (ch-cl)(hM-tau)^2
        for q in range(sub):
            ta=tk+hM*q*Fsub; tb=tk+hM*(q+1)*Fsub; tc=(ta+tb)/2; r=(tb-ta)/2
            def Psi1(tau):  # exact rational
                z=hM-tau; return (ah-al)+(bh-bl)*z+(ch-cl)*z*z
            def dPsi1(tau): # derivative wrt t
                z=hM-tau; return -(bh-bl)-2*(ch-cl)*z
            # value at center (ball)
            tcA=A(tc)
            val=A(Psi1(tc-tk)+c2*tc*tc+c1*tc)
            for m in range(1,K+1):
                if accos[m]!=0 or acsin[m]!=0:
                    x=w[m]*tcA; val+=accos[m]*x.cos()+acsin[m]*x.sin()
            # derivative enclosure on [ta,tb]
            tball=arb(A(tc).mid(),A(r).upper()) if False else A(tc)+arb(0,A(r).upper())
            # Psi1' linear in tau: enclose by endpoints
            d1=dPsi1(ta-tk); d2=dPsi1(tb-tk); dmin=min(d1,d2); dmax=max(d1,d2)
            dP=A((dmin+dmax)/2)+arb(0,A((dmax-dmin)/2).upper())
            der=dP+A(2*c2)*tball+A(c1)
            for m in range(1,K+1):
                if accos[m]!=0 or acsin[m]!=0:
                    x=w[m]*tball; der+=w[m]*(-accos[m]*x.sin()+acsin[m]*x.cos())
            lowb=val-abs(der)*A(r)     # Phi' >= lowb on subcell (ball; use its lower end)
            gap=lamA-lowb
            # contribution <= (tb-ta)*max(0,gap.upper())
            gu=gap.upper()
            if gu>0: I+=A(tb-ta)*gu
            sl=lowb-lamA
            minslack=sl if minslack is None or sl.lower()<minslack.lower() else minslack
    # ---- delta >= max(0, -min_{x in [0,2]} (kappa - even psi))
    mn=None
    for k in range(N,2*N):         # node cells covering [0,2]: y_k = -2 + k hM
        yk=-2+k*hM; km_=2*N-1-k    # mirror cell index for -x
        # even psi on x=yk+s: (psi(yk+s)+psi(-yk-s))/2 ; -x in cell km_ with s'=hM-s
        for q in range(sub):
            xa=yk+hM*q*Fsub; xb=yk+hM*(q+1)*Fsub; xc=(xa+xb)/2; r=(xb-xa)/2
            def evp(x):
                s=x-yk; p1=psi[k]+(psi[k+1]-psi[k])*s/hM
                s2=hM-s; p2=psi[km_]+(psi[km_+1]-psi[km_])*s2/hM
                return (p1+p2)/2
            devp=((psi[k+1]-psi[k])-(psi[km_+1]-psi[km_]))/(2*hM)   # d/dx even psi (constant on cell)
            xA=A(xc); xball=xA+arb(0,A(r).upper())
            g=A(k0+beta*xc*xc-evp(xc))
            dg=A(2*beta)*xball-A(devp)
            for m in range(1,K+1):
                if akc[m]!=0:
                    g+=akc[m]*(w[m]*xA).cos(); dg-=akc[m]*w[m]*(w[m]*xball).sin()
            lb=g-abs(dg)*A(r)
            if mn is None or lb.lower()<mn.lower(): mn=lb
    delta=arb(0) if mn.lower()>=0 else -mn
    delta=arb(delta.upper()) if mn.lower()<0 else arb(0)
    bound=(A(C)-delta+lamA-I)/A(U)
    res=dict(U=float(U),C=float(C),lam=float(lam),I=float(I.upper()),delta=float(delta.upper()),
             minkappa=float(mn.lower()),bound_lower=float(bound.lower()),bound=bound)
    if verbose:
        print(f"U={float(U):.12g} C={float(C):.12g} lam={float(lam):.12g} I<={float(I.upper()):.6e} delta<={float(delta.upper()):.3e}")
        print(f"certified lower bound for this box: {bound.lower()}  (as float {float(bound.lower()):.10f})")
    ok=None
    if target is not None:
        ok = bound.lower() > A(Fr(target))
        if verbose: print("target",target,"CERTIFIED" if ok else "REJECTED")
    return res,ok
if __name__=="__main__":
    cert=json.load(open(sys.argv[1]))
    tgt=None; sub=8
    a=sys.argv[2:]
    if '--target' in a: tgt=a[a.index('--target')+1]
    elif 'target' in cert: tgt=cert['target']
    if '--sub' in a: sub=int(a[a.index('--sub')+1])
    if isinstance(cert,dict) and 'boxes_list' in cert:
        raise SystemExit("use certify_all")
    verify(cert,tgt,sub)
