"""Replay the numerical hypotheses of the finite-observation transfer, conditional on Tomar Prop. 6.12's certificate."""
from fractions import Fraction as Q
from flint import arb,acb,ctx
from math import isqrt
import hashlib,json,gzip,sys,time,os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from pathlib import Path
ctx.prec=160;P=arb.pi();T=10**4
def chk(k,msg):
    if not k:raise ValueError(msg)
def real(s):
    q=Q(s);return arb(q.numerator)/q.denominator
def cap(v):return int(v.upper().ceil().fmpz())
def audit(data,part):
    digest=hashlib.sha256(part.read_bytes()).hexdigest()
    chk(digest==data['part_sha256']=='fcab49afcbbfce900a814dd97828755bf3546645740d0d251f37f5171f79e30b','upstream part hash')
    with gzip.open(part,'rt') as f:head=json.loads(f.read(8192).split('"arcs"')[0].rstrip(', \n')+'}')
    chk(head['variant']=='Cp' and Q(head['tau'])==Q(1,4) and Q(head['iv_eps'])==Q(1,10**6),'upstream hypothesis')
    M=Q(data['M']);beta=1-1/M;d=real(beta-Q(1,4));chk(d>0 and M<Q(3,2),'target')
    den=data['scale'];chk(den>0,'scale')
    primary=[head['T1'][0],'0',*head['T1'][1:]]
    chk(set(map(tuple,data['tiles']))==set(map(tuple,head['tiles'].values())),'tile coverage')
    def cover(tile,boxes):
        N=len(boxes);chk(N%4==0 and N>0,'subdivision')
        cx,cy,rx,ry=map(real,tile)
        cols=[(cx+rx*(2*P*i/N).cos(),cy+ry*(2*P*i/N).sin()) for i in range(N+1)]
        for i,(x,X,y,Y) in enumerate(boxes):
            a,b=cols[i];c,e=cols[i+1]
            chk(x>0 and real(Q(x,den))<=a.union(c) and a.union(c)<=real(Q(X,den)) and real(Q(y,den))<=b.union(e) and b.union(e)<=real(Q(Y,den)),'invalid frequency rectangle')
    cover(primary,data['primary'])
    for a in ('current','older'):
        chk(len(data[a])==len(data['tiles']),'missing tile')
        for t,rect in zip(data['tiles'],data[a]):cover(t,rect)
    pri=data['primary'];old=sum(data['older'],[]);cur=sum(data['current'],[])
    # A surrogate must match two distinct Fourier samples and their conjugate exponents.
    chk(max(x[1] for x in pri)<min(x[0] for x in cur),'non-distinct frequencies')
    def ratio(row):
        a,b,c,e=row;s=a*a+max(0,c,-e)**2
        out=[]
        for x,X,y,Y in old:
            h=max(abs(Y-c),abs(y-e))**2
            rad=(max(abs(X-a),abs(b-x))**2+h)*((X+b)**2+h)
            root=isqrt(T*T*rad)
            out.append((root+1+s-1)//s)
        return np.array(out,dtype='int64')
    expold=np.array([cap(T*(P*real(Q(max(-o[2],o[3]),den))).exp()) for o in old],dtype='int64')
    ratios=np.stack([ratio(b) for b in cur])
    def strip(i,directions):
        cx,cy,rx,ry=map(real,primary);chk(Q(primary[2])==Q(primary[3]),'circle')
        count=len(directions);chk(count>0,'directions')
        # The deficit is nonnegative, its density is at most 2, and its mass is beta.
        for j,ns in enumerate(directions):
            normal=acb(*ns)/100000;ok=False
            for ref in [1,4,16]:
                ok=True
                for v in range(ref):
                    mid=2*P*(real(i)+(real(j)+(real(v)+real('1/2'))/ref)/count)/len(pri)
                    z=acb(cx+rx*mid.cos(),cy+ry*mid.sin())
                    rad=rx*P/(len(pri)*count*ref)
                    Y=abs(z.imag)+rad
                    H=(P*Y).exp();nn=abs(normal);J=1024
                    eta=nn*H*(2*P*(abs(z)+rad)/(2*J)+P*rad)
                    s=(P*z).sinc();s1=((P*z).cos()-s)/z
                    low=(normal*s).real-nn*rad*(abs(s1)+rad*P*P*H/6)
                    st=-2*P*acb(0,1)*z
                    g=normal*(st*(real(-1)/2+real(1)/(2*J))).exp();step=(st/J).exp()
                    ub=[]
                    for _ in range(J):
                        ub.append(cap(10**7*g.real));g*=step
                    ub.sort(reverse=True);w=beta*J/2;whole=int(w)
                    maxint=real(Q(2,J*10**7)*(sum(ub[:whole])+(w-whole)*ub[whole]))+real(beta)*eta
                    if not (low>0 and low>maxint):ok=False;break
                if ok:break
            chk(ok,'primary projection failed '+str(i))
    least=1;num=0;excluded=0
    chk(len(pri)==len(data['tests']),'primary coverage')
    for i,(p,test) in enumerate(zip(pri,data['tests'])):
        if 'directions' in test:
            strip(i,test['directions']);excluded+=1;continue
        ks=test['K'];chk(len(ks)==len(cur),'K coverage')
        u=ratio(p)
        chk(int(u.max())*int(expold.max())*int(ratios.max())<2**63,'product overflow')
        W=(ratios*(u*expold)).max(axis=1)
        x,X,y,Y=p;gy=real(Q(max(-y,Y),den));g=real(Q(x*x+max(0,y,-Y)**2,den**2))
        for k,b,rate in zip(ks,cur,W):
            chk(type(k)==int and k>0 and 2*X<den*k,'K and positive local test')
            xx,XX,yy,YY=b;G=real(Q(xx*xx+max(0,yy,-YY)**2,den**2))
            rho=(4*P*(gy+real(Q(max(-yy,YY),den)))/k).exp()
            theta=2*P*real(Q(X+XX,den*k))
            vv=8*P**2*real(Q(X*X+XX*XX,den**2*k*k))
            cc=theta.cos() if theta<P/2 else arb(0)
            a4=1-rho*vv/30;a5=1-rho*vv*5/192
            chk(a4>0 or cc>0,'order-four determinant')
            c5=a5 if a5>cc else cc
            gain=(2*P)**4*g*G*c5/(24*rho*4**5*10240*k**4)
            track=real(Q(T**3,10**6*int(rate)))*c5
            chk(gain>d and track>d,'transfer bound')
            least=min(least,float(gain.lower()),float(track.lower()));num+=1
    print('PASS Arb transfer',M,'query boxes',num,'excluded primary arcs',excluded,'certified budget',least,'required',float(d))
if __name__=='__main__':
    t=time.monotonic();audit(json.load(gzip.open(sys.argv[1])),Path(sys.argv[2]));print('seconds',round(time.monotonic()-t,3))
