"""Independent finite-measure proof checker using smaller z rectangles and subcells in t."""
from mpmath import iv
from fractions import Fraction as Rat
from pathlib import Path
import sys,json,gzip,time,functools,math
iv.dps=43
SCALE=10**16
# Integer pairs denote twice the real and imaginary parts of a projection.
PH=[(2,0),(0,2),(0,-2),(1,2),(1,-2),(2,1),(2,-1),(-2,0),(-1,-2),(-1,2),(-2,-1),(-2,1)]
def ensure(test):
    if not test: raise ArithmeticError('invalid multi-contour certificate')
def ivr(q):
    q=Rat(q);return iv.mpf(q.numerator)/q.denominator
def ceilupper(x):
    sg,m,e,_=x.b._mpi_[1];v=-m if sg else m
    return v<<e if e>=0 else -((-v)//(1<<(-e)))
def box(v):
    return (-ceilupper(-v.real*SCALE),ceilupper(v.real*SCALE),-ceilupper(-v.imag*SCALE),ceilupper(v.imag*SCALE))
def mul(a,b):
    def prod(x,y,X,Y):
        v=(x*X,x*Y,y*X,y*Y);return min(v),max(v)
    l,h=prod(*a[:2],*b[:2]);L,H=prod(*a[2:],*b[2:])
    m,n=prod(*a[:2],*b[2:]);M,N=prod(*a[2:],*b[:2])
    return ((l-H)//SCALE,-((L-h)//SCALE),(m+M)//SCALE,-((-n-N)//SCALE))
def index(vertices):
    # Algebraic intersection with positive vertical ray.
    w=0
    for (x,y),(u,v) in zip(vertices,vertices[1:]+vertices[:1]):
        d=x*v-u*y
        ensure(d!=0 or x*u+y*v>0)
        w+=int(u<=0<x and d>0)-int(x<=0<u and d<0)
    return w
def check(doc):
    den=doc['coordinate_denominator'];J=doc['J'];m=Rat(doc['M']);hat=doc.get('hat',False)
    ensure(m>1 and J>=2 and den>0)
    n=J-1 if hat else J
    cap=2*m/((m-1)*n)
    caps=[cap/2 if hat and i in (0,J-1) else cap for i in range(J)]
    lower=[Rat(0)]
    centroid=[math.ceil(SCALE*(Rat(i if hat else i+1,n)-Rat(1,2))) for i in range(J)]
    massratio=m/(m-1)
    leaves=0
    @functools.lru_cache(None)
    def poly(idx):
        vv=doc['polygons'][idx];ensure(vv[0]==vv[-1]);v=vv[:-1]
        # Simple polygons are unnecessary for zero parity. The argument principle
        # uses the signed index about each zero, also for a closed polygonal walk.
        return sum(index([(x-den*j,y) for x,y in v]) for j in range(min(x for x,y in v)//den,max(x for x,y in v)//den+1) if j!=0)
    @functools.lru_cache(None)
    def columns(x,y): # (x,y) are rational coordinates
        z=iv.mpc(ivr(x),ivr(y));pi=iv.pi
        q=-2*iv.mpc(0,1)*pi*z
        g=pi*z/iv.sin(pi*z)
        # Half-cell mesh with rigorous fixed-point interval recurrence and periodic resets.
        step=box(iv.exp(q/(2*n)))
        out=[]
        for j in range(2*n+1):
            if j%24==0: v=box(g*iv.exp(q*ivr(Rat(j-n,2*n))))
            else:v=mul(v,step)
            out.append(v)
        return out
    @functools.lru_cache(None)
    def bounds(idx,edge,k):
        polyline=doc['polygons'][idx]
        a,b=[tuple(Rat(v,den) for v in p) for p in polyline[edge:edge+2]]
        # Subdivide z four ways, t two ways. Work directly with pi*z/sin(pi*z).
        ans=[[-10**50]*J for _ in range(k)]
        for sub in range(4):
            p=tuple(x+(y-x)*sub/4 for x,y in zip(a,b))
            q=tuple(x+(y-x)*(sub+1)/4 for x,y in zip(a,b))
            zp=columns(*p);zq=columns(*q)
            rect=iv.mpc(iv.mpf([ivr(min(p[0],q[0])).a,ivr(max(p[0],q[0])).b]),iv.mpf([ivr(min(p[1],q[1])).a,ivr(max(p[1],q[1])).b]))
            pi=iv.pi;sn=iv.sin(pi*rect);cs=iv.cos(pi*rect);Z=abs(rect).b
            inv=abs(pi*rect/sn).b
            diff=(1/abs(rect)+pi*abs(cs/sn)+pi)**2+1/(abs(rect)**2)+(pi/abs(sn))**2
            length=ivr(sum((v-w)**2 for v,w in zip(q,p)))
            # The hat rule approximates by interpolation on the original nodes in t.
            # Ordinary cells can use half-cell interpolation as well as z refinement.
            factor=inv*(diff.b*length/8+(2*pi*Z)**2/(8*n*n*(1 if hat else 4)))
            # exp(2*pi*y*t) on a node and its adjacent cell(s). Directed monotone recurrence.
            yy=[ivr(p[1]),ivr(q[1])]
            powrows=[]
            for Y in yy:
                e=iv.exp(-pi*Y);step=iv.exp(2*pi*Y/n);row=[]
                for j in range(n+1):
                    row.append(e.b);e*=step
                powrows.append(row)
            for j in range(J):
                ix=[2*j] if hat else [2*j,2*j+1,2*j+2]
                boxes=[v[i] for i in ix for v in (zp,zq)]
                ll=min(max(0,j-1) if hat else j,n);hh=min(n,j+1)
                mag=max(R[v] for R in powrows for v in (ll,hh))
                # |u| <= 3/2 for every projection. For the t-interpolation
                # error in the hat case retain the true norm to avoid excess.
                for h,(ar,ai) in enumerate(PH[:k]):
                    v=max((ar*(X[1] if ar>=0 else X[0])-ai*(X[2] if ai>=0 else X[3])+1)//2 for X in boxes)
                    e=ceilupper(factor*mag*iv.sqrt(ar*ar+ai*ai)*SCALE/2)
                    ans[h][j]=max(ans[h][j],v+e)
        return ans
    def visit(nd,vecs,targets):
        nonlocal leaves
        polygon=nd['polygon'];sw=poly(polygon);end=nd.get('terminal',False);k=len(PH) if end else 7
        arcs=nd['arcs'];ensure(len(arcs)==len(doc['polygons'][polygon])-1 and (end or sw%2==1));dirs=[]
        for i,child in enumerate(arcs):
            A=vecs+bounds(polygon,i,k);b=targets+[Rat(s,2)*massratio for s,_ in PH[:k]]
            if isinstance(child,dict):
                ensure(not end);visit(child,A,b);continue
            ensure(len(child)>0 and len(child)%2==0)
            coeff=[0]*len(A);normal=[0,0]
            for j,w in zip(child[::2],child[1::2]):
                ensure(type(j)==int and 0<=j<len(A) and type(w)==int and w>0)
                coeff[j]+=w
                if j>=len(vecs):
                    s,t=PH[j-len(vecs)];normal[0]-=s*w;normal[1]+=t*w
            dirs.append(tuple(normal))
            weighted=[(v,w) for v,w in zip(A,coeff) if w]
            order=[sum(w*v[j] for v,w in weighted) for j in range(J)]
            top=0;remaining=Rat(1)
            for j in sorted(range(J),key=order.__getitem__,reverse=True):
                amount=min(remaining,caps[j]);top+=amount*order[j];remaining-=amount
                if remaining==0:break
            ensure(remaining==0 and top<SCALE*sum(w*t for w,t in zip(coeff,b)))
            leaves+=1
        if end:ensure((sw+index(dirs))%2==1)
    visit(doc['tree'],[centroid],lower)
    print('PASS mpmath tube proof',m,'excluded leaves',leaves)
if __name__=='__main__':
    tic=time.monotonic();check(json.load(gzip.open(sys.argv[1])));print('seconds',round(time.monotonic()-tic,3))
