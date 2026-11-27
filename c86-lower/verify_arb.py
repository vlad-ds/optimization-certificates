"""Whole-half-line verification using 256-bit Arb enclosures."""
import math
import re
import sys
from functools import lru_cache
from pathlib import Path
from flint import arb, acb, fmpz_poly, arb_poly, ctx
ctx.prec=256
def require(ok, reason):
    if not ok: raise ValueError(reason)
def read(path):
    words=iter(Path(path).read_text(encoding='ascii').split())
    require(next(words,'')=='SSS1','format')
    def integer():
        s=next(words,'')
        require(re.fullmatch(r'-?[0-9]{1,30}',s),'format')
        return int(s)
    d,m,a,b,end=(integer() for _ in range(5))
    require(d>0 and b>0,'denominator')
    require(0<a<b,'left')
    require(end==16,'right')
    ell,n,mass=(integer() for _ in range(3))
    require(ell>=0,'L')
    require(0<=n<=256 and mass==d,'mass')
    moments=[arb(integer())/d for _ in range(n)]
    count=integer()
    require(1<=count<=256,'count')
    polys={}
    for _ in range(count):
        w,h=integer(),integer()
        require(w>0,'weight')
        require(1<=h<=40,'degree')
        p=tuple(integer() for _ in range(h+1))
        require(p[0]>0,'leading')
        require(math.gcd(*p)==1,'primitive')
        require(p not in polys,'duplicate')
        polys[p]=arb(w)/d
    require((1,0) in polys,'missing-x')
    require(next(words,None) is None,'trailing')
    return arb(m)/d,arb(a)/b,arb(ell)/d,moments,polys
def verify(path):
    with open(path,encoding='ascii') as stream: magic=stream.readline().strip()
    if magic=='SSSH1':
        from hat_arb import Checker
        cert=Checker(path)
        cert.setup_energy()
        require(cert.run(),'interior')
        print('PASS Arb hats')
        return
    m,small,L,t,polys=read(path)
    energy=arb(4).log()-2*sum(v*v/k for k,v in enumerate(t,1))
    coeff=[4*L*v/k for k,v in enumerate(t,1)]
    const=L*(energy-2*arb(4).log())
    left=const-sum(abs(v) for v in coeff)
    totaldeg=2*L
    tail=16+L*energy-sum(abs(v) for v in coeff)
    for p,w in polys.items():
        # Uniform bounds from absolute coefficients, including Q=x.
        u=arb(0)
        for a in p: u=u*small+abs(a)
        left-=w*u.log()
        tail-=w*arb(sum(map(abs,p))).log()
        totaldeg+=w*(len(p)-1)
    require(left>m,'left')
    require(totaldeg<16 and tail-totaldeg*arb(16).log()>m,'right')
    smooth=[arb(0)]+coeff
    if len(smooth)==1: smooth.append(arb(0))
    smooth[1]+=8
    H=sum(k*k*abs(c) for k,c in enumerate(smooth))
    # Group T and T' evaluation by computing complex powers at the panel center.
    @lru_cache(maxsize=18)
    def shifted(k):
        return [(arb_poly(fmpz_poly(list(reversed(p)))(fmpz_poly([k,1]))),w) for p,w in polys.items()]
    checked=accepted=0
    stack=[(0,0)]
    while stack:
        j,level=stack.pop()
        mid=arb(2*j+1)/2**(level+1)
        half=arb.pi()/2**(level+1)
        u=mid.cos_pi()
        v=mid.sin_pi()
        center=8*(1+u)
        r=8*half
        k=int(round(float(center)))
        panel=arb(center-k,r.abs_upper())
        wave=acb(u,v)
        z=acb(1)
        value=8+const
        deriv=arb(0)
        for h,c in enumerate(smooth[1:],1):
            z*=wave
            value+=c*z.real
            deriv-=h*c*z.imag
        lower=value-abs(deriv)*half-H*half*half/2
        for poly,w in shifted(k):
            upper=poly(panel).abs_upper()
            lower-=w*upper.log()
        checked+=1
        if lower>m: accepted+=1; continue
        if level>=34: raise ValueError('interior')
        # At a point away from all roots an upper bound can reject a false target.
        if level>=8:
            value_at_mid=value
            for poly,w in shifted(k):
                v0=poly(center-k).abs_lower()
                if v0<=0: break
                value_at_mid-=w*v0.log()
            else:
                require(not value_at_mid<m,'interior')
        stack.extend([(2*j+1,level+1),(2*j,level+1)])
    print(f'PASS Arb leaves={accepted} checks={checked} left=ok right=ok')
if __name__=='__main__':
    try:
        require(__debug__,'use standard Python without optimization')
        require(len(sys.argv)==2,'format')
        verify(sys.argv[1])
    except AssertionError as exc:
        print('REJECT arithmetic',exc)
        sys.exit(1)
    except (ValueError,OSError) as exc:
        print('REJECT',exc)
        sys.exit(1)
