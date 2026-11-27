"""Arb enclosure via convex interpolation first in z, then in t."""
from fractions import Fraction as Q
from flint import arb, acb, ctx
import json,sys,time
from pathlib import Path
ctx.prec=160
def require(ok,msg):
    if not ok: raise ValueError(msg)
def num(q):
    q=Q(q)
    return arb(q.numerator)/q.denominator
def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def meet(a,b,c,d):
    if any(max(a[i],b[i])<min(c[i],d[i]) or max(c[i],d[i])<min(a[i],b[i]) for i in (0,1)): return False
    return cross(a,b,c)*cross(a,b,d)<=0 and cross(c,d,a)*cross(c,d,b)<=0
def check(path):
    data=json.loads(Path(path).read_text()); m=num(data['M']);require(m>=1,'M')
    rows=data['edges'];p=[tuple(map(Q,e['start'])) for e in rows];q=[tuple(map(Q,e['end'])) for e in rows]
    require(q==p[1:]+p[:1] and len(p)==len(set(p))>=3,'closure')
    for i,(a,b) in enumerate(zip(p,q)):
        c=q[(i+1)%len(p)]
        require(cross(a,b,c)!=0 or sum((b[k]-a[k])*(c[k]-b[k]) for k in (0,1))>0,'backtracking')
        for j in range(i+2,len(p)):
            if (i,j)!=(0,len(p)-1): require(not meet(a,b,p[j],q[j]),'self intersection')
    require(all(0<x<2 for x,y in p),'sinc strip')
    winding=0
    for a,b in zip(p,q):
        s=cross(a,b,(1,0))
        require(not (s==0 and min(a[0],b[0])<=1<=max(a[0],b[0]) and min(a[1],b[1])<=0<=max(a[1],b[1])),'boundary zero')
        winding+=int(a[1]<=0<b[1] and s>0)-int(b[1]<=0<a[1] and s<0)
    require(winding==1,'winding')
    pi=arb.pi();worst=-1.
    for i,(a,b,e) in enumerate(zip(p,q,rows)):
        U,V,H=map(num,[e['cos'],e['sin'],e['lambda']])
        amp=(U*U+V*V).sqrt();height=num(max(abs(a[1]),abs(b[1])))
        zerr=amp*pi*pi*(pi*height).exp()*num(sum((l-r)**2 for l,r in zip(a,b)))/8
        for n in (64,128,256,512,1024,2048,4096):
            values=[]
            for x,y in (a,b):
                k=2*pi*acb(num(y),num(x))
                step=(k/n).exp(); term=acb(U,-V)*(-k/2).exp()
                total=abs(term.real-H)/2
                for j in range(1,n+1):
                    term*=step
                    total+=abs(term.real-H)*(arb(1)/2 if j==n else 1)
                tol=amp*abs(k)**2*(pi*num(abs(y))).exp()/(8*n*n)
                values.append(H+m*(total/n+tol+zerr))
            if all(v<0 for v in values):break
        else: raise ValueError(f'edge {i} failed')
        worst=max(worst,*(float(v.upper()) for v in values))
    print(f'PASS Arb, {len(p)} edges, winding {winding}, largest upper bound {worst:.8g}')
if __name__=='__main__':
    start=time.monotonic();check(sys.argv[1]);print('seconds',round(time.monotonic()-start,3))
