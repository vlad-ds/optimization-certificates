import numpy as np, sys
from scipy import integrate, optimize
from formula_r2 import lens
sp=np.sqrt(np.pi)
def G(sig,lam):
    s,t=sig,1-sig
    L=lens(s,t,lam); a=np.pi*s*s-L; b=np.pi*t*t-L; u=a+b+L
    ka=s<=lam; kb=t<=lam
    if ka and kb: m1,m2=a+b+L,a*b
    elif ka: m1,m2=a,0
    elif kb: m1,m2=b,0
    else: m1,m2=0,0
    return sp/4*u**-1.5+3*sp/8*m1*u**-2.5+15*sp/16*m2*u**-3.5
def B(lam):
    pts=sorted({x for x in [(1-lam)/2,1-lam,lam] if 0<x<0.5})
    J,_=integrate.quad(lambda x:G(x,lam),0,0.5,points=pts,limit=200,epsabs=1e-14,epsrel=1e-13)
    J*=2
    return 1.5*lam-lam**3/4-np.pi*lam**3*J, J
if __name__=='__main__':
  for lam in [0.5,0.55,0.56]: print(lam,B(lam))
  r=optimize.minimize_scalar(lambda l:-B(l)[0],bounds=(0.5,0.6),method='bounded',options={'xatol':1e-10})
  print("opt",r.x,B(r.x))
