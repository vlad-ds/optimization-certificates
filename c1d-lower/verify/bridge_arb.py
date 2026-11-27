"""Prove every real parameter of the upper sinc-notch bridge feasible, by interval bisection."""
from flint import arb,acb,ctx
import json,sys,time
from fractions import Fraction as Q
from pathlib import Path
ctx.prec=160
def a(s):
    q=Q(s);return arb(q.numerator)/q.denominator
def main():
    d=json.loads(Path(sys.argv[1]).read_text());w,H,M=map(a,(d['width'],d['height'],d['M']))
    pi=arb.pi(); nodes=0
    def check(l,r,depth):
        nonlocal nodes
        nodes+=1
        u=a(l).union(a(r));x=1+u;y=H*(pi*u).sin();z=acb(x,y)
        # Factor sin(pi z) at nearest integer, removing its endpoint zero.
        if r<=Q(1,2):
            ds=acb(1,H*pi*(pi*u).sinc());offset=u
            # sin(pi*(1+u+i*y))=-pi*u*ds*sinc(pi*u*ds)
            rot=ds*(pi*u*ds).sinc()/(z*(pi*w*z).sinc())
        else:
            v=1-u;ds=acb(1,-H*pi*(pi*v).sinc());offset=v
            rot=ds*(pi*v*ds).sinc()/(z*(pi*w*z).sinc())
        # -S(z)/S(wz)=offset*rot; the principal argument of rot is used.
        if rot.real>0:
            center=(pi-rot.arg())/(2*pi*x)
            deficit=offset*abs(rot)*(-2*pi*center*y).exp()
            if (center-w/2>-.5 and center+w/2<.5 and deficit<2*w and
                M*(1-deficit)>1 and (deficit<w or
                (center-3*w/2>-.5 and center+3*w/2<.5))):return
        if depth>=38:raise ValueError((l,r,rot))
        mid=(l+r)/2;check(l,mid,depth+1);check(mid,r,depth+1)
    for j in range(32):check(Q(j,32),Q(j+1,32),5)
    print('PASS Arb notch bridge',nodes,'boxes')
if __name__=='__main__':
    t=time.monotonic();main();print('seconds',round(time.monotonic()-t,3))
