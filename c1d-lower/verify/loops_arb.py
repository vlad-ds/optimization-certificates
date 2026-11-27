"""Rigorous loop proof via tensor linear interpolation, Arb balls and exact integer LP bounds."""
import sys,time,json,gzip
from fractions import Fraction as F
from flint import arb,acb,ctx
ctx.prec=160
scale=10**8
def ck(v,msg):
    if not v:raise ValueError(msg)
def a(q):
    q=F(q);return arb(q.numerator)/q.denominator
def ceil(v):return int((v*scale).upper().ceil().fmpz())
def cross(p,q):return p[0]*q[1]-p[1]*q[0]
def norm2(p):return p[0]**2+p[1]**2
def orientations(p,q):
    sign=1 if cross(p,q)>=0 else -1
    l=(sign*p[1],sign*p[0]);r=(-sign*q[1],-sign*q[0]);m=(-p[0]-q[0],p[1]+q[1])
    arr=[l,r,m]+[(m[0]+num*v[0],m[1]+num*v[1]) for num in (1,3) for v in (l,r)]
    for n in arr:ck(all(n[0]*v[0]-n[1]*v[1]<=0 for v in (p,q)),'unsafe normal')
    return arr
def proof(doc):
    m=F(doc['M']);j=doc['J'];den=doc['den'];n=j-1;ck(n>1 and m>1 and den>0,'header')
    cap=2*m/(n*(m-1));base=a(m/(m-1));pi=arb.pi()
    places=[F(i,n)-F(1,2) for i in range(j)]
    w=[1]+[2]*(j-2)+[1]
    stats=[0,0];worst=None
    def visit(node,history):
        nonlocal worst
        stats[0]+=1
        pts=node['vertices'];hs=node['anchor'];children=node['arcs']
        ck(len(pts)==len(children)+1==len(hs) and pts[0]==pts[-1] and hs[0]==hs[-1],'open curve')
        area=0
        for p,q in zip(hs,hs[1:]):
            d=cross(p,q);ck(d!=0 or p[0]*q[0]+p[1]*q[1]>0,'anchor zero')
            area+=int(p[1]<=0<q[1] and d>0)-int(q[1]<=0<p[1] and d<0)
        ck(area%2==1,'even reference winding')
        # Prove simplicity and counterclockwise orientation from a strictly convex vertex order.
        for i,(p,q) in enumerate(zip(pts,pts[1:])):
            e=(q[0]-p[0],q[1]-p[1])
            ck(all(cross(e,(x[0]-p[0],x[1]-p[1]))>0 for k,x in enumerate(pts[:-1]) if k not in (i,(i+1)%len(children))),'domain polygon')
        values=[];zz=[]
        for X,Y in pts:
            z=acb(a(F(X,den)),a(F(Y,den)));zz.append(z);exp=-2*pi*acb(0,1)*z
            e=(-exp/2).exp();inc=(exp/n).exp();offset=base*(pi*z).sinc()
            row=[]
            for _ in places:
                row.append(e-offset);e*=inc
            values.append(row)
        pooled={}
        for i,child in enumerate(children):
            p,q=pts[i:i+2];z,v=zz[i:i+2];slopes=orientations(hs[i],hs[i+1])
            ns=[acb(a(F(x,20000)),a(F(y,20000))) for x,y in slopes]
            length=a(F(norm2((p[0]-q[0],p[1]-q[1])),den*den))
            height=a(F(max(abs(p[1]),abs(q[1])),den))
            zat=abs(z).union(abs(v)).upper()
            dt=(2*pi*zat/n)**2/8
            baseerr=base*pi**2/3*(pi*height).exp()*length/8
            rows=[[] for _ in ns]
            for l,t in enumerate(places):
                tl=places[max(0,l-1)];tr=places[min(n,l+1)]
                maxprod=max(y*b for y in (p[1],q[1]) for b in (tl,tr))/den
                mag=(2*pi*a(maxprod)).exp()
                err=mag*(dt+(2*pi*a(max(abs(tl),abs(tr))))**2*length/8)+baseerr
                for row,u in zip(rows,ns):
                    bound=(u*values[i][l]).real.union((u*values[i+1][l]).real).upper()+abs(u)*err
                    row.append(ceil(bound))
            if type(child)==int:
                ck(0<=child<len(node['groups']),'group index')
                if child in pooled:
                    pooled[child]=[[max(u,v) for u,v in zip(old,new)] for old,new in zip(pooled[child],rows)]
                else:pooled[child]=rows
                continue
            mat=history+rows
            if isinstance(child,dict):visit(child,mat);continue
            ck(len(child)>0 and len(child)%2==0,'missing dual')
            cost=[0]*j;ss=0
            for h,mul in zip(child[::2],child[1::2]):
                ck(type(h) is int and 0<=h<len(mat) and type(mul) is int and mul>0,'dual')
                cost=[a0+mul*b0 for a0,b0 in zip(cost,mat[h])];ss+=mul
            # Remove denominators: each hat can take w_i*cap.numerator units,
            # and the total mass is 2*cap.denominator in these units.
            left=2*cap.denominator;total=0
            for k in sorted(range(j),key=cost.__getitem__,reverse=True):
                take=min(left,w[k]*cap.numerator);total+=take*cost[k];left-=take
                if left==0:break
            ck(left==0 and total<0,'nonnegative dual objective')
            score=F(total,2*cap.denominator*scale*ss)
            if worst is None or score>worst:worst=score
            stats[1]+=1
        ck(len(pooled)==len(node.get('groups',[])),'uncovered group')
        for k,branch in enumerate(node.get('groups',[])):
            visit(branch,history+pooled[k])
    visit(doc['tree'],[[int(-((-v*scale)//1)) for v in places]])
    print('PASS Arb',m,'loops and excluded arcs',*stats,'largest normalized dual bound',float(worst))
if __name__=='__main__':
    t=time.monotonic();proof(json.load(gzip.open(sys.argv[1])));print('seconds',round(time.monotonic()-t,3))
