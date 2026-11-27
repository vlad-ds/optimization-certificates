"""Rigorous check of an infeasibility certificate (shared math, two arithmetic back-ends).
Claim: no measurable f:[-1,1]->[0,1] with int f=1 has (E,A2,B2) in the box, because for such f
  0 <= sum_i nu_i g_i(f) = int f Phi + c <= lam + int (Phi-lam)_+ + c  < 0.
Phi(t) = (nu0-nu1) t + (nu2-nu3) cos(pi t) + (nu4-nu5) sin(pi t),  c = -nu0 e1 + nu1 e2 - nu2 p1 + nu3 p2 - nu4 q1 + nu5 q2."""
from fractions import Fraction as Fr
def check_arb(cert, nsub=4000):
    from flint import arb, ctx
    ctx.prec=200
    A=lambda q: arb(q.numerator)/arb(q.denominator)
    e1,e2=map(Fr,cert['box']['E']); p1,p2=map(Fr,cert['modes']['2']['A']); q1,q2=map(Fr,cert['modes']['2']['B'])
    nu=[Fr(x) for x in cert['nu']]; lam=Fr(cert['lam']); assert min(nu)>=0
    a=nu[0]-nu[1]; b=nu[2]-nu[3]; c=nu[4]-nu[5]
    const=-nu[0]*e1+nu[1]*e2-nu[2]*p1+nu[3]*p2-nu[4]*q1+nu[5]*q2
    pi=arb.pi(); tot=arb(0); h=Fr(2,nsub)
    for k in range(nsub):
        ta=-1+k*h; ball=A(ta+h/2)+arb(0,A(h/2).upper())
        val=A(a)*ball+A(b)*(pi*ball).cos()+A(c)*(pi*ball).sin()-A(lam)
        up=val.upper()
        if up>0: tot+=A(h)*up
    res=A(lam)+tot+A(const)
    return res.upper()<0, float(res.upper())
def check_iv(cert, nsub=3000):
    from mpmath import iv, mpf
    iv.dps=40
    I=lambda q: iv.mpf(q.numerator)/iv.mpf(q.denominator)
    e1,e2=map(Fr,cert['box']['E']); p1,p2=map(Fr,cert['modes']['2']['A']); q1,q2=map(Fr,cert['modes']['2']['B'])
    nu=[Fr(x) for x in cert['nu']]; lam=Fr(cert['lam']); assert min(nu)>=0
    a=nu[0]-nu[1]; b=nu[2]-nu[3]; c=nu[4]-nu[5]
    const=-nu[0]*e1+nu[1]*e2-nu[2]*p1+nu[3]*p2-nu[4]*q1+nu[5]*q2
    tot=iv.mpf(0); h=Fr(2,nsub)
    for k in range(nsub):
        ta=-1+k*h; tb=ta+h; T=iv.mpf([I(ta).a,I(tb).b])
        val=I(a)*T+I(b)*iv.cos(iv.pi*T)+I(c)*iv.sin(iv.pi*T)-I(lam)
        if val.b>0: tot+=I(h)*iv.mpf(val.b)
    res=I(lam)+tot+I(const)
    return mpf(res.b)<0, float(res.b)
