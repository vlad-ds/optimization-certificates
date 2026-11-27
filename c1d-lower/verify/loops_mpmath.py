"""Independent mpmath.iv verifier with binary64 outward intervals for batched propagation."""
import os
for k in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','RAYON_NUM_THREADS','VECLIB_MAXIMUM_THREADS']:os.environ[k]='1'
import json,sys,time,gzip
from fractions import Fraction
import numpy as np
from mpmath import iv
iv.dps=48
D=10**8
def need(x):
    if not x:raise ArithmeticError('invalid odd-loop proof')
def down(x):return np.nextafter(x,-np.inf)
def up(x):return np.nextafter(x,np.inf)
def plus(a,b):return down(a[0]+b[0]),up(a[1]+b[1])
def minus(a,b):return down(a[0]-b[1]),up(a[1]-b[0])
def prod(a,b):
    s=[x*y for x in a for y in b]
    return down(np.minimum.reduce(s)),up(np.maximum.reduce(s))
def cmul(a,b):
    return minus(prod(a[0],b[0]),prod(a[1],b[1])),plus(prod(a[0],b[1]),prod(a[1],b[0]))
def scalar(q):
    q=Fraction(q);return iv.mpf(q.numerator)/q.denominator
def ball(x):return down(float(x.a)),up(float(x.b))
def rgb(v):return ball(v.real),ball(v.imag)
def expand(z):return tuple(tuple(c[:,None] for c in part) for part in z)
def winding(A):
    area=0
    for (a,b),(c,d) in zip(A,A[1:]):
        k=a*d-b*c
        need(k!=0 or a*c+b*d>0)
        if a>0>=c and k>0:area+=1
        if c>0>=a and k<0:area-=1
    return area
def replay(doc):
    M=Fraction(doc['M']);count=doc['J'];N=count-1;den=doc['den']
    need(M>1 and N>0 and den>0);ratio=M/(M-1);cap=2*ratio/N
    t=[Fraction(j,N)-Fraction(1,2) for j in range(count)]
    widths=[min(1./2,up(float(max(abs(t[max(j-1,0)]),abs(t[min(N,j+1)]))))) for j in range(count)]
    # All representable endpoints extracted from iv are expanded by one further binary64 ULP.
    piup=ball(iv.pi)[1];vis=0;leaves=0;worst=Fraction(-1000)
    def check(node,previous):
        nonlocal vis,leaves,worst
        vis+=1
        p=node['vertices'];h=node['anchor'];cs=node['arcs']
        need(p[0]==p[-1] and h[0]==h[-1] and len(p)==len(h)==len(cs)+1 and winding(h)%2==1)
        # A square has even image winding on every closed walk, including a nonsimple one.
        # Evaluate at both ends and the midpoint of every edge.
        refined=[]
        for x,y in zip(p,p[1:]):
            refined.extend([(2*x[0],2*x[1]),(x[0]+y[0],x[1]+y[1])])
        refined.append((2*p[-1][0],2*p[-1][1]))
        pts=[iv.mpc(scalar(Fraction(x,2*den)),scalar(Fraction(y,2*den))) for x,y in refined]
        # Each exact step can be raised to the integer node index by binary doubling.
        # Accumulating a whole block per level avoids long interval recurrences.
        alpha=[-2*iv.pi*iv.mpc(0,1)*z for z in pts]
        left=expand(np.array([rgb(iv.exp(-u/2)) for u in alpha]).transpose(1,2,0))
        step=expand(np.array([rgb(iv.exp(u/N)) for u in alpha]).transpose(1,2,0))
        vec=left;size=1
        while size<count:
            vals=cmul(vec,step)
            vec=tuple(tuple(np.concatenate([vec[k][j],vals[k][j]],axis=1) for j in (0,1)) for k in (0,1))
            step=cmul(step,step);size*=2
        offset=expand(np.array([rgb(scalar(ratio)*iv.sin(iv.pi*z)/(iv.pi*z)) for z in pts]).transpose(1,2,0))
        ker=tuple(minus(tuple(x[:,:count] for x in v),b) for v,b in zip(vec,offset))
        bundles=[[] for unused in node.get("groups",[])]
        for i,child in enumerate(cs):
            x,y=h[i];v,w=h[i+1]
            s=1 if x*w-y*v>=0 else -1
            a=complex(s*y,s*x);b=complex(-s*w,-s*v);c=complex(-x-v,y+w)
            normals=[a,b,c,c+a,c+b,c+3*a,c+3*b]
            for normal in normals:
                need(abs(normal.real)<2**40 and abs(normal.imag)<2**40)
                r,j=int(normal.real),int(normal.imag)
                need(r*x-j*y<=0 and r*v-j*w<=0)
            width=np.array(widths)
            # Universal t- and z-second derivative bounds on the whole edge.
            # Size-dependent exponential growth is computed as an iv stepwise geometric
            # progression at the t grid's adjacent vertices (true maxima at the four corners).
            X,Y=p[i];xx,yy=p[i+1];Ymax=scalar(Fraction(max(abs(Y),abs(yy)),den))
            ds2=scalar(Fraction((X-xx)**2+(Y-yy)**2,den**2))
            zmax=max(abs(pts[2*i]).b,abs(pts[2*i+2]).b)
            # ge[q,j] bounds exp(2*pi*y_q*t_j). Use the already enclosed complex
            # kernel BEFORE the constant offset: its modulus is exactly that exponential.
            rr=[np.maximum(np.abs(part[0][[2*i,2*i+2],:count]),np.abs(part[1][[2*i,2*i+2],:count])) for part in vec]
            mag=up(np.sqrt(up(up(rr[0]**2)+up(rr[1]**2)))).max(axis=0)
            grow=np.maximum.reduce([mag,np.r_[mag[0],mag[:-1]],np.r_[mag[1:],mag[-1]]])
            dtt=ball((2*iv.pi*zmax/N)**2/8)[1]
            dzz=ball(ds2*(2*iv.pi)**2/32)[1]
            szz=ball(ds2*scalar(ratio)*iv.pi**2*iv.exp(iv.pi*Ymax)/96)[1]
            rem=up(up(grow*up(dtt+up(dzz*up(width**2))))+szz)
            # Each of the two half-edges is interpolated in z, distortion in t uses one whole hat cell.
            A=[]
            for normal in normals:
                ar=scalar(Fraction(int(normal.real),20000));ai=scalar(Fraction(int(normal.imag),20000))
                R=tuple(p_[2*i:2*i+3] for p_ in ker[0])
                I=tuple(p_[2*i:2*i+3] for p_ in ker[1])
                val=minus(prod(ball(ar),R),prod(ball(ai),I))[1].max(axis=0)
                hi=up(val+up(rem*ball(iv.sqrt(ar**2+ai**2))[1]))
                need(np.all(np.isfinite(hi)) and np.max(abs(hi))<10**9)
                A.append(np.ceil(up(hi*D)).astype('int64').tolist())
            if type(child)==int:
                need(0<=child<len(bundles));bundles[child].append(A);continue
            stack=previous+A
            if isinstance(child,dict):check(child,stack);continue
            need(len(child)%2==0 and len(child)>0)
            weighted=[];sw=0
            for k,w0 in zip(child[::2],child[1::2]):
                need(type(k)==int and type(w0)==int and w0>0 and 0<=k<len(stack))
                weighted.append((stack[k],w0));sw+=w0
            scores=[sum(row[j]*w0 for row,w0 in weighted) for j in range(count)]
            # Split half-width endpoint buckets and full-width interior buckets into equal parcels.
            parcels=sorted(scores+scores[1:-1],reverse=True)
            f=2/cap;full=f.numerator//f.denominator
            result=sum(parcels[:full])*cap/2
            if full<len(parcels): result+=parcels[full]*(1-full*cap/2)
            need(result<0);worst=max(worst,result/(D*sw));leaves+=1
        for i,members in enumerate(bundles):
            need(len(members)>0)
            merged=[[max(a[k][j] for a in members) for j in range(count)] for k in range(7)]
            check(node['groups'][i],previous+merged)
    check(doc['tree'],[[-((-v*D)//1) for v in t]])
    print('PASS mpmath.iv dyadic propagation',M,vis,'loops',leaves,'excluded arcs, largest bound',float(worst))
if __name__=='__main__':
    tic=time.monotonic();replay(json.load(gzip.open(sys.argv[1])));print('seconds',round(time.monotonic()-tic,3))
