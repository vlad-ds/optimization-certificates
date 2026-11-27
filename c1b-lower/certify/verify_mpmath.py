#!/usr/bin/env python3
"""Rigorous verifier #2 for C_1b box certificates -- independent of certify_arb.py.

Arithmetic: exact rationals (fractions.Fraction) for every polynomial / piecewise-linear part,
mpmath.iv interval arithmetic for pi, cos, sin.  Enclosure method differs from verifier #1:
  * trig part T(t) is bounded below on a sub-interval by its first-order Taylor polynomial at the
    centre minus (1/2) D2 r^2, D2 = sum |coef| w^2 a GLOBAL bound on |T''|,
  * the exact quadratic Psi1 + poly part is kept exact, so the lower bound is a quadratic whose
    minimum on the sub-interval is taken exactly (endpoints + vertex),
  * kappa - even(psi) uses the same 2nd-order scheme with D2 = 2|beta| + sum |k_m| w_m^2.
"""
import json, sys
from fractions import Fraction as Fr
from mpmath import iv, mpf
iv.dps = 50
def Q(s): return Fr(s)
def I(q):  # exact rational -> interval
    return iv.mpf(q.numerator)/iv.mpf(q.denominator)
def lo(x): return mpf(x.a)
def hi(x): return mpf(x.b)
def qmin(a2,a1,a0,L,R):
    """rigorous lower bound of a2 s^2 + a1 s + a0 on s in [L,R]; coefficients are intervals."""
    cands=[a2*L*L+a1*L+a0, a2*R*R+a1*R+a0]
    # vertex: if a2 may be positive, include vertex value bound a0 - a1^2/(4 a2) when vertex may lie inside
    if hi(a2)>0:
        if lo(a2)>0:
            sv=-a1/(2*a2)
            if hi(sv)>=L and lo(sv)<=R:
                cands.append(a0-a1*a1/(4*a2))
        else:
            # a2 straddles 0 (tiny): crude bound via |a2| s^2 <= |a2| max(L^2,R^2)
            M2=max(abs(L),abs(R)); m=min(lo(a1*L),lo(a1*R))
            cands.append(iv.mpf([m,m])+a0-iv.mpf([0,hi(abs(a2))])*M2*M2)
    return min(lo(c) for c in cands)
def verify(cert, target=None, sub=6, verbose=True):
    N=cert['N']; K=cert['K']; assert cert.get('P',2)==2
    hM=Fr(2,N); nn=2*N+1
    u=[Q(x) for x in cert['u']]; v=[Q(x) for x in cert['v']]
    if not (len(u)==nn and len(v)==nn): raise ValueError('bad length')
    psi=[a-b for a,b in zip(u,v)]
    k0=Q(cert['k0']); lam=Q(cert['lam'])
    bp=[Q(x) for x in cert['bp']]; e0=[Q(x) for x in cert['e0']]; bm=Q(cert['bm'])
    e1,e2=[Q(x) for x in cert['box']['E']]; nuE=[Q(x) for x in cert['nuE']]
    km=[[Q(x) for x in r] for r in cert['km']]; A0=[[Q(x) for x in r] for r in cert['A0']]; B0=[[Q(x) for x in r] for r in cert['B0']]
    nT=len(bp); assert len(e0)==nT==len(km)==len(A0)==len(B0)
    modes={int(m):d for m,d in cert['modes'].items()}
    signs=u+v+bp+[bm]+nuE+[x for r in km for x in r]
    for m,d in modes.items(): signs+=[Q(d['kp'])]+[Q(x) for x in d['nu']]
    if min(signs)<0: raise ValueError('negative multiplier')
    if not (0<=e1<=e2): raise ValueError('bad E box')
    U=hM*(sum(u)-(u[0]+u[-1])/2)
    # Phi' smooth part: c2 t^2 + c1 t + sum_m (gc[m] cos + gs[m] sin)(w_m t);  constant C
    C=-k0+2*bm*e1*e2+nuE[0]*e1-nuE[1]*e2
    c2=2*bm; c1=-2*bm*(e1+e2)-nuE[0]+nuE[1]
    for j in range(nT):
        C-=2*bp[j]*e0[j]**2; c2-=2*bp[j]; c1+=4*bp[j]*e0[j]
    gc=[Fr(0)]*(K+1); gs=[Fr(0)]*(K+1); kc=[Fr(0)]*(K+1)
    for m,d in modes.items():
        p1,p2=map(Q,d['A']); q1,q2=map(Q,d['B']); nu=[Q(x) for x in d['nu']]; kp=Q(d['kp'])
        C+=kp*(p1*p2+q1*q2)+nu[0]*p1-nu[1]*p2+nu[2]*q1-nu[3]*q2
        gc[m]+=-kp*(p1+p2)-nu[0]+nu[1]; gs[m]+=-kp*(q1+q2)-nu[2]+nu[3]; kc[m]+=kp
    for j in range(nT):
        for i in range(K):
            m=i+1; C-=km[j][i]*(A0[j][i]**2+B0[j][i]**2)
            gc[m]+=2*km[j][i]*A0[j][i]; gs[m]+=2*km[j][i]*B0[j][i]; kc[m]-=km[j][i]
    beta=sum(bp)-bm
    PI=iv.pi
    W=[PI*m/2 for m in range(K+1)]
    Gc=[I(x) for x in gc]; Gs=[I(x) for x in gs]; Kc=[I(x) for x in kc]
    D2T=sum(((abs(Gc[m])+abs(Gs[m]))*W[m]*W[m] for m in range(1,K+1)),iv.mpf(0))
    D2K=I(2*abs(beta))+sum((abs(Kc[m])*W[m]*W[m] for m in range(1,K+1)),iv.mpf(0))
    D2T=iv.mpf(hi(D2T)); D2K=iv.mpf(hi(D2K))
    # cumulative P (exact)
    P=[Fr(0)]*nn
    for k in range(nn-1): P[k+1]=P[k]+hM*(psi[k]+psi[k+1])/2
    lamI=I(lam); Ibound=iv.mpf(0)
    for k in range(N):
        tk=-1+k*hM; kh=2*N-1-k; kl=N-1-k
        # Psi1(t) with tau=t-tk, z=hM-tau: (P_kh-P_kl)+(psi_kh-psi_kl) z+((psi_kh+1-psi_kh)-(psi_kl+1-psi_kl))/(2hM) z^2
        a0=P[kh]-P[kl]; a1=psi[kh]-psi[kl]; a2=((psi[kh+1]-psi[kh])-(psi[kl+1]-psi[kl]))/(2*hM)
        for q in range(sub):
            ta=tk+hM*q/sub; tb=tk+hM*(q+1)/sub; tc=(ta+tb)/2; r=(tb-ta)/2
            # exact quadratic in s=t-tc: Psi1 + c2 t^2 + c1 t
            # Psi1: z=hM-(t-tk)=hM-(tc-tk)-s = z0 - s
            z0=hM-(tc-tk)
            q2=a2+c2; q1=-a1-2*a2*z0+2*c2*tc+c1; q0=a0+a1*z0+a2*z0*z0+c2*tc*tc+c1*tc
            # trig Taylor at tc: T(tc)+T'(tc) s - D2T r^2/2
            tcI=I(tc); T0=iv.mpf(0); T1=iv.mpf(0)
            for m in range(1,K+1):
                if gc[m]==0 and gs[m]==0: continue
                cs=iv.cos(W[m]*tcI); sn=iv.sin(W[m]*tcI)
                T0+=Gc[m]*cs+Gs[m]*sn; T1+=W[m]*(Gs[m]*cs-Gc[m]*sn)
            rI=I(r)
            low=qmin(I(q2),I(q1)+T1,I(q0)+T0-D2T*rI*rI/2,-rI,rI)
            gap=hi(lamI-iv.mpf(low))
            if gap>0: Ibound+=I(tb-ta)*iv.mpf(gap)
    # kappa - even psi >= -delta on [0,2]
    mnk=None
    for k in range(N,2*N):
        yk=-2+k*hM; kmir=2*N-1-k
        for q in range(sub):
            xa=yk+hM*q/sub; xb=yk+hM*(q+1)/sub; xc=(xa+xb)/2; r=(xb-xa)/2
            s=xc-yk
            ev=((psi[k]+(psi[k+1]-psi[k])*s/hM)+(psi[kmir]+(psi[kmir+1]-psi[kmir])*(hM-s)/hM))/2
            dev=((psi[k+1]-psi[k])-(psi[kmir+1]-psi[kmir]))/(2*hM)
            # g(x)=k0+beta x^2 + sum kc cos(w x) - ev(x) ; Taylor at xc
            q2=beta; q1=2*beta*xc-dev; q0=k0+beta*xc*xc-ev
            xI=I(xc); T0=iv.mpf(0); T1=iv.mpf(0)
            for m in range(1,K+1):
                if kc[m]==0: continue
                T0+=Kc[m]*iv.cos(W[m]*xI); T1-=Kc[m]*W[m]*iv.sin(W[m]*xI)
            rI=I(r)
            # beta x^2 is exact in q2; the trig remainder uses D2 of trig part only: |sum kc w^2| bound
            D2=iv.mpf(hi(sum((abs(Kc[m])*W[m]*W[m] for m in range(1,K+1)),iv.mpf(0))))
            low=qmin(I(q2),I(q1)+T1,I(q0)+T0-D2*rI*rI/2,-rI,rI)
            mnk=low if mnk is None or low<mnk else mnk
    delta=max(mpf(0),-mnk)
    bound=(I(C)-iv.mpf(delta)+lamI-Ibound)/I(U)
    lb=lo(bound)
    if verbose:
        print(f"[mpmath.iv] U={float(U):.12g} C={float(C):.12g} I<={float(hi(Ibound)):.6e} delta<={float(delta):.3e}")
        print(f"[mpmath.iv] certified lower bound for this box: {lb}")
    ok=None
    if target is not None:
        ok = lb > mpf(Fr(target).numerator)/mpf(Fr(target).denominator)
        if verbose: print("[mpmath.iv] target",target,"CERTIFIED" if ok else "REJECTED")
    return dict(bound_lower=float(lb),I=float(hi(Ibound)),delta=float(delta)),ok
if __name__=="__main__":
    cert=json.load(open(sys.argv[1])); a=sys.argv[2:]
    tgt=a[a.index('--target')+1] if '--target' in a else cert.get('target')
    verify(cert,tgt)
