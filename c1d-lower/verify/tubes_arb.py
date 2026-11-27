"""Validate the full rational tube tree. Enclose each Fourier kernel by bilinear interpolation."""
import sys,json,gzip,time
from fractions import Fraction as Q
from flint import arb,acb,ctx
ctx.prec=160
D=10**8
U=[(2,0),(0,2),(0,-2),(1,2),(1,-2),(2,1),(2,-1),(-2,0),(-1,-2),(-1,2),(-2,-1),(-2,1)]
def ck(ok):
    if not ok: raise ValueError('tube proof rejected')
def a(q):
    q=Q(q);return arb(q.numerator)/q.denominator
def upper(v):
    return int((v*D).upper().ceil().fmpz())
def det(a,b):
    return a[0]*b[1]-a[1]*b[0]
def wind(points,center=(0,0)):
    points=[(x-center[0],y-center[1]) for x,y in points]
    w=0
    for p,q in zip(points,points[1:]+points[:1]):
        v=det(p,q);ck(v!=0 or p[0]*q[0]+p[1]*q[1]>0)
        w+=int(p[1]<=0<q[1] and v>0)-int(q[1]<=0<p[1] and v<0)
    return w
def make(pp,J,den,K):
    ck(pp[0]==pp[-1] and len(set(map(tuple,pp[:-1])))==len(pp)-1)
    vertices=[tuple(p) for p in pp[:-1]]
    # All other vertices strictly to the left of each side proves convexity and simplicity.
    for i,p in enumerate(vertices):
        q=pp[i+1]; ck(all(det((q[0]-p[0],q[1]-p[1]),(s[0]-p[0],s[1]-p[1]))>0 for s in vertices if s!=p and s!=tuple(q)))
    total=sum(wind(vertices,(k*den,0)) for k in range(min(x for x,y in pp)//den,max(x for x,y in pp)//den+1) if k)
    zs=[acb(a(Q(x,den)),a(Q(y,den))) for x,y in pp]
    pi=arb.pi(); cells=[a(Q(i,J)-Q(1,2)) for i in range(J+1)]
    cplx=[acb(a(Q(x,2)),a(Q(y,2))) for x,y in U[:K]]
    # Rational ceilings at vertices in each projection.
    vtx=[]
    for z in zs:
        q=(-2*pi*acb(0,1)*z);v=(q*(-arb(1)/2)).exp()/(pi*z).sinc()
        step=(q/J).exp();arr=[[] for _ in cplx]
        for _ in range(J+1):
            for row,u in zip(arr,cplx):row.append(upper((u*v).real))
            v*=step
        vtx.append(arr)
    table=[]
    for i,(p,q) in enumerate(zip(zs,zs[1:])):
        mid=(p+q)/2;r=abs(q-p)/2
        height=max(abs(pp[i][1]),abs(pp[i+1][1]))
        s=(pi*mid).sinc();sp=((pi*mid).cos()-s)/mid
        curvature=pi*pi/3*(pi*a(Q(height,den))).exp()
        lower=abs(s)-r*(abs(sp)+r*curvature/2);ck(lower>0)
        b=(abs(sp)+r*curvature)/lower
        zabs=abs(p).union(abs(q)).upper()
        rem=(((pi+b)**2+b*b+curvature/lower)*r*r/2+(2*pi*zabs)**2/(8*J*J))/lower
        rowset=[[] for _ in cplx]
        for j in range(J):
            exponent=max(yy*tt for yy in [pp[i][1],pp[i+1][1]] for tt in [2*j-J,2*j+2-J])
            err=rem*(pi*a(Q(exponent,J*den))).exp()
            for k,u in enumerate(cplx):
                vertex=max(vtx[i][k][j],vtx[i][k][j+1],vtx[i+1][k][j],vtx[i+1][k][j+1])
                rowset[k].append(vertex+upper(abs(u)*err))
        table.append(rowset)
    return total,table
def check(doc):
    J=doc['J'];M=Q(doc['M']);den=doc['coordinate_denominator'];ck(M>1 and J>=2 and den>0)
    cap=2*M/(J*(M-1));whole=int(1/cap);rest=1-whole*cap
    table={};leafcount=0
    centroid=[int(-(-(Q(i+1,J)-Q(1,2))*D//1)) for i in range(J)]
    def walk(node,rows,rhs):
        nonlocal leafcount
        k=node['polygon'];terminal=node.get('terminal',False);K=len(U) if terminal else 7
        if (k,K) not in table:table[k,K]=make(doc['polygons'][k],J,den,K)
        sw,edges=table[k,K]
        ck(len(node['arcs'])==len(edges) and (terminal or sw%2))
        normals=[]
        for item,ar in zip(node['arcs'],edges):
            mat=rows+ar;b=rhs+[Q(x,2)*M/(M-1) for x,y in U[:K]]
            if isinstance(item,dict):
                ck(not terminal);walk(item,mat,b);continue
            ck(len(item)%2==0 and len(item)>0)
            vec=[0]*J;lower=0;nx=ny=0
            for j,w in zip(item[::2],item[1::2]):
                ck(type(w)==int and w>0 and type(j)==int and 0<=j<len(b))
                lower+=w*b[j];vec=[v+w*a0 for v,a0 in zip(vec,mat[j])]
                if j>=len(rows):
                    ux,uy=U[j-len(rows)];nx+=w*ux;ny-=w*uy
            vec.sort(reverse=True)
            ck((cap*sum(vec[:whole])+rest*vec[whole])/D<lower)
            normals.append((nx,ny));leafcount+=1
        if terminal:ck((sw+wind(normals))%2==1)
    walk(doc['tree'],[centroid],[Q(0)])
    print('PASS Arb tube tree',M,'leaf exclusions',leafcount)
if __name__=='__main__':
    start=time.monotonic(); check(json.load(gzip.open(sys.argv[1])));print('seconds',round(time.monotonic()-start,3))
