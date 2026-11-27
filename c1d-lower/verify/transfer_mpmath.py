"""Independent interval replay of the transfer parameters and the first-contour exclusions."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import gzip,sys,json,hashlib,time,math
from fractions import Fraction as F
from pathlib import Path
from mpmath import iv
import numpy as np
iv.dps=42
def must(t):
    if not t:raise ValueError('failed transfer hypothesis')
def rat(f):
    f=F(f);return iv.mpf(f.numerator)/f.denominator
def upper(f):return np.nextafter(float(f.b),np.inf)
def hi(x):return np.nextafter(x,np.inf)
def low(x):return np.nextafter(x,-np.inf)
def run(cert,evidence):
    M=F(cert['M']);tau=1-1/M;delta=rat(tau-F(1,4));D=cert['scale']
    must(F(4,3)<M<F(3,2) and D>0)
    with open(evidence,'rb') as f:sha=hashlib.file_digest(f,'sha256').hexdigest()
    must(sha==cert['part_sha256']=='fcab49afcbbfce900a814dd97828755bf3546645740d0d251f37f5171f79e30b')
    with gzip.open(evidence,'rt') as f:
        prefix=f.read(10000);header=json.loads(prefix[:prefix.index('"arcs"')].strip()[:-1]+'}')
    must(F(header['tau'])==F(1,4) and F(header['iv_eps'])==F(1,10**6) and header['variant']=='Cp')
    named={tuple(map(F,row)) for row in header['tiles'].values()}
    params=[tuple(map(F,row)) for row in cert['tiles']];must(set(params)==named)
    ci,aa,bb=map(F,header['T1']);src=(ci,F(0),aa,bb)
    def cover(curve,boxes):
        cx,cy,a,b=map(rat,curve);n=len(boxes);must(n>0)
        for j,(l,r,d,u) in enumerate(boxes):
            s=iv.mpf([j,j+1])*2*iv.pi/n
            x=cx+a*iv.cos(s);y=cy+b*iv.sin(s)
            must(l>0 and rat(F(l,D)).b<=x.a and x.b<=rat(F(r,D)).a and rat(F(d,D)).b<=y.a and y.b<=rat(F(u,D)).a)
    cover(src,cert['primary'])
    for key in ['current','older']:
        must(len(cert[key])==len(params))
        for v,s in zip(params,cert[key]):cover(v,s)
    first=cert['primary'];current=sum(cert['current'],[]);old=sum(cert['older'],[])
    must(max(r for l,r,d,u in first)<min(l for l,r,d,u in current))
    O=np.array(old,dtype='int64')
    # Validate exact representability of all integers used in the vectorized distance bounds.
    must(0<D<2**40 and max(abs(x) for row in (first+current+old) for x in row)<2**40)
    def amplification(p):
        x,X,y,Y=p
        dy=np.maximum(abs(O[:,3]-y),abs(O[:,2]-Y)).astype(float)
        dx=np.maximum(abs(O[:,1]-x),abs(O[:,0]-X)).astype(float)
        su=(O[:,1]+X).astype(float)
        d2=hi(dy*dy)
        numer=hi(hi(np.sqrt(hi(hi(dx*dx)+d2)))*hi(np.sqrt(hi(hi(su*su)+d2))))
        # D cancels between the numerator and the denominator.
        norm=low(float(x*x+max(0,y,-Y)**2))
        return hi(numer/norm)
    ratio=np.stack([amplification(row) for row in current])
    peak=np.array([upper(iv.exp(iv.pi*rat(F(max(-a[2],a[3]),D)))) for a in old])
    # Evaluate first-arc projections directly on closed boxes of the contour parameter.
    def exclude(idx,dirs):
        n=len(first);must(len(dirs)>0)
        L=384
        for j,(ur,ui) in enumerate(dirs):
            passed=False
            for pieces in [1,4,16]:
                passed=True
                for v in range(pieces):
                    g=((idx*len(dirs)+j)*pieces+v)
                    par=iv.mpf([g,g+1])*2*iv.pi/(n*len(dirs)*pieces)
                    z=iv.mpc(rat(ci)+rat(aa)*iv.cos(par),rat(bb)*iv.sin(par))
                    sig=iv.sin(iv.pi*z)/(iv.pi*z)
                    # Use the interval z directly for S. For K evaluate at its
                    # midpoint and add a rigorous uniform mean-value remainder.
                    theta=(iv.mpf(2*g+1)*iv.pi)/(n*len(dirs)*pieces)
                    center=iv.mpc(rat(ci)+rat(aa)*iv.cos(theta),rat(bb)*iv.sin(theta))
                    normal=iv.mpc(ur,ui)/100000
                    bound=(normal*sig).real.a
                    radius=rat(max(aa,bb))*iv.pi/(n*len(dirs)*pieces)
                    u=-2*iv.pi*iv.mpc(0,1)*center
                    initial=normal*iv.exp(-u/2);step=iv.exp(u/L)
                    vals=[]
                    for _ in range(L+1):vals.append(upper(initial.real));initial*=step
                    # For each t-cell use its larger endpoint projection and the
                    # t-interpolation error. The angular perturbation is first order.
                    height=iv.exp(iv.pi*abs(z.imag).b)
                    error=abs(normal)*height*(iv.pi*radius+(2*iv.pi*abs(center))**2/(8*L*L))
                    highs=sorted([max(x,y) for x,y in zip(vals,vals[1:])],reverse=True)
                    mass=tau*L/2;k=int(mass)
                    # Binary64 upper endpoints enter the final sum as exact dyadics.
                    tot=sum(map(F.from_float,highs[:k]),F(0))+(mass-k)*F.from_float(highs[k])
                    sup=rat(tot*2/L)+rat(tau)*error
                    if not (bound>0 and sup.b<bound):passed=False;break
                if passed:break
            must(passed)
    ntest=nexc=0;least=1.
    def powernorm(row):
        a,b,c,d=row;return rat(F(a*a+max(c,-d,0)**2,D*D))
    must(len(cert['tests'])==len(first))
    for i,(row,test) in enumerate(zip(first,cert['tests'])):
        if 'directions' in test:exclude(i,test['directions']);nexc+=1;continue
        reps=test['K'];must(len(reps)==len(current))
        gainrate=hi(ratio*hi(amplification(row)*peak)).max(axis=1)
        for k,q,B in zip(reps,current,gainrate):
            must(type(k)==int and k>0 and np.isfinite(B) and 2*row[1]<D*k)
            # E[theta^2] under the interlacing integration, times the real tilt.
            W=iv.exp(4*iv.pi*rat(F(max(-row[2],row[3])+max(-q[2],q[3]),D*k)))
            s=8*iv.pi**2*rat(F(row[1]**2+q[1]**2,D*D*k*k))
            ph=2*iv.pi*rat(F(row[1]+q[1],D*k))
            angular=iv.cos(ph).a if ph.b<(iv.pi/2).a else iv.mpf(0)
            four=max(angular,(1-s*W/30).a);five=max(angular,(1-s*W*5/192).a)
            must(four>0)
            # Solve the two inequalities for admissible excess mass.
            guaranteed=(2*iv.pi)**4*powernorm(row)*powernorm(q)*five/(24*W*10240*(4**5)*k**4)
            permitted=five/(10**6*rat(F.from_float(float(B))))
            must(guaranteed.a>delta.b and permitted.a>delta.b)
            least=min(least,float(guaranteed.a),float(permitted.a));ntest+=1
    print('PASS mpmath.iv transfer',M,'boxes',ntest,'excluded arcs',nexc,'minimum budget',least)
if __name__=='__main__':
    start=time.monotonic();run(json.load(gzip.open(sys.argv[1])),Path(sys.argv[2]));print('seconds',round(time.monotonic()-start,3))
