"""Independent midpoint Taylor integration over the two triangle fans of the contour."""
import sys,json,time
from fractions import Fraction
from pathlib import Path
from mpmath import iv
iv.dps=45
def real(x):
    x=Fraction(x)
    return iv.mpf(x.numerator)/x.denominator
def must(x):
    if not x: raise ValueError('certificate rejected')
def verify(doc):
    m=real(doc['M']);must(m>=1)
    edges=doc['edges']
    zlist=[]
    for entry in edges:
        zlist.append(tuple(Fraction(t) for t in entry['start']))
    must(len(zlist)>2)
    # Require a star polygon about (1,0); count crossings of the upward ray.
    turns=0
    for i,e in enumerate(edges):
        a=zlist[i];b=zlist[(i+1)%len(edges)]
        must(b==tuple(Fraction(t) for t in e['end']))
        ax,ay=a[0]-1,a[1];bx,by=b[0]-1,b[1]
        must(-1<ax<1 and ax*by-ay*bx>0)
        turns+=int(bx<=0<ax and ax*by-bx*ay>0 and (ay*bx-by*ax)/(bx-ax)>0) if bx!=ax else 0
    must(turns==1)
    worst=-100
    for j,e in enumerate(edges):
        u=real(e['cos']);v=real(e['sin']);lam=real(e['lambda'])
        X,Y=zlist[j];P,Q=zlist[(j+1)%len(edges)]
        norm=iv.sqrt(u*u+v*v);pi=iv.pi
        # Bound signed projection uniformly between angular subarc endpoints using the
        # midpoint derivative and variation in the complex exponential. Integrate in t
        # with the exact absolute integral of its affine Taylor polynomial (or its
        # constant-sign simplification), plus the second derivative remainder.
        Z=real(max(abs(Y),abs(Q)));dz2=real((P-X)**2+(Q-Y)**2)
        bend=norm*pi**2*iv.exp(pi*Z)*dz2/8
        for n in (32,96,288,864,2592):
            vals=[]
            for x,y in [(X,Y),(P,Q)]:
                aa=2*pi*real(y);bb=2*pi*real(x)
                h=iv.mpf(1)/(2*n)
                D=aa*aa+bb*bb
                rem=norm*D*iv.exp(pi*abs(real(y)))*h*h/6
                tot=iv.mpf(0)
                # Advance the exact complex exponential at the cell midpoints by recurrence.
                w=iv.mpc(aa,bb); weight=iv.mpc(u,-v)*iv.exp(w*(h-iv.mpf(1)/2))
                inc=iv.exp(w/n)
                for _ in range(n):
                    center=abs(weight.real-lam);radius=abs((w*weight).real)*h
                    if center>=radius: val=center
                    elif radius>0: val=(center**2+radius**2)/(2*radius) if center<=radius else center+radius
                    else:val=center+radius
                    tot+=val;weight*=inc
                vals.append(lam+m*(tot/n+rem+bend))
            if all(k<0 for k in vals):break
        else:raise ValueError(f'failed edge {j}')
        worst=max(worst,*(float(k.b) for k in vals))
    print('PASS mpmath.iv',len(edges),'edges, fan winding',turns,'maximum upper bound',worst)
if __name__=='__main__':
    tic=time.monotonic(); verify(json.loads(Path(sys.argv[1]).read_text()));print('seconds',round(time.monotonic()-tic,3))
