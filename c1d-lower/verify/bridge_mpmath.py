"""Independent real trigonometric interval reduction for the forbidden zero path."""
from mpmath import iv
from fractions import Fraction
import json,time,sys
from pathlib import Path
iv.dps=35
def rr(s):
    q=Fraction(s);return iv.mpf(q.numerator)/q.denominator
def run(obj):
    W=rr(obj['width']);H=rr(obj['height']);cap=rr(obj['M']);p=iv.pi
    stack=[(i,6) for i in range(64)];count=0
    while stack:
        i,k=stack.pop();count+=1
        u=iv.mpf([i,i+1])/2**k
        x=1+u;sn=iv.sin(p*u);cs=iv.cos(p*u);y=H*sn;b=p*y
        # Bound sinh(b)/b on this cell with its positive Taylor series.
        z=b**2
        sh=1+z*(rr('1/6')+z*(rr('1/120')+z*(rr('1/5040')+z*(rr('1/362880')+z*rr('1/39916800')))))
        if not abs(b)<1:raise ValueError('sinhc radius')
        sh+=iv.mpf([0,2])*(z**6)/6227020800
        h=iv.exp(b);cr=(h+1/h)/2;ci=p*H*cs*sh
        ab=p*W*x;bb=p*W*y;v=iv.exp(bb)
        dr=iv.sin(ab)*(v+1/v)/2;di=iv.cos(ab)*(v-1/v)/2
        angle=iv.atan2(ci,cr)-iv.atan2(di,dr)
        c=(1-angle/p)/(2*x)
        d=W*sn*iv.sqrt((cr**2+ci**2)/(dr**2+di**2))*iv.exp(-2*p*c*y)
        if ((abs(c)+W/2).b<.5 and d.b<(2*W).a and d.b<(1-1/cap).a and
            (d.b<W.a or (abs(c)+3*W/2).b<.5)):continue
        if k>36:raise ValueError('unproved bridge cell')
        stack.extend([(2*i,k+1),(2*i+1,k+1)])
    print('PASS real mpmath bridge',count,'parameter boxes')
if __name__=='__main__':
    t=time.monotonic();run(json.loads(Path(sys.argv[1]).read_text()));print('seconds',round(time.monotonic()-t,3))
