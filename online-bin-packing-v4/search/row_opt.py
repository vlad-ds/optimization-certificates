"""Numerical row-wise separation for fixed rational proportions, followed by rational repair."""
from pathlib import Path
from fractions import Fraction as F
import sys
import numpy as np
from scipy.optimize import linprog
from bounded_oracle import oracle
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'verify'))
from exact import model,read
from bisect import bisect_left
d=Path(sys.argv[1]); target=float(sys.argv[2])
m=model(d/'bounds',d/'proportions',d/'bands')
b,p,cuts,B,r=m
E=len(b); L=b.index(F(1,3)); scale=10**24
v=[]; ids=[]; rate=[]
for j,row in sorted(p.items()):
    den=B if j==E else sum(i*a for i,a in row.items())
    for i,a in row.items():
        vol=r[i] if j==E else i*b[j-1]
        v.append(vol);ids.append(j);rate.append(float(a/den))
vol=np.array(list(map(float,v)))
trans=np.array([float(1-z if z>F(1,2) else z) for z in v])
pos=vol>.5;rate=np.array(rate);ids=np.array(ids)
starts=[tuple(map(F,row)) for row in read(d/'duals')]
bounds=np.array(list(map(float,b))); scaled=lambda q: -(-q*scale//1)
gridb=[scaled(z) for z in b]
def solve(x,y,uv,high,eps):
    xx=float(x); k=bisect_left(m.neg_boundaries,-x)
    ordinary=(~pos)|(trans<=xx)
    slope=np.where(pos,trans>xx,-(trans<=xx).astype(int)).astype(float)
    const=ordinary
    terms=np.zeros((E+4,4))
    terms[:,0]=np.bincount(ids,weights=const*rate,minlength=E+4)
    terms[:,3]=np.bincount(ids,weights=slope*rate,minlength=E+4)
    terms[1]=[0,0,0,1];terms[E+1]=[0,1,0,0];terms[E+2]=[0,0,1,0]
    ii=[1,*range(2,E)]; ss=[b[j] for j in ii]; gg=list(range(k,E));rr=[b[j] for j in gg]
    constraints=[]; rhs=[]
    if k<=L:
        delta=float(p[k][2]);a=1-delta
        ii[k-1]=E+2;ss[k-1]=x
        if x>b[k]: ii.append(E+1);ss.append(b[k])
        gg[0]=E+1
        constraints=[[0,1,-1,0],[0,-(1+delta),0,-a],[0,-delta,-1,0],[0,-2*delta,-a,delta]];rhs=[0,-1,-1,-a]
    split=m.anchor(x,y)
    if split:
        j,g=split
        q=float((g-b[j])*p[j][2]/(1+p[j][2]))
        terms[j,0]-=q;terms[j,3]+=q
        terms[E+3]=terms[j]+[float(g-b[j]),0,0,-float(g-b[j])]
        ii.append(E+3);ss.append(g)
    fs=[]
    for off,c,inds,sz in [(0,F(1),ii,ss),(1,y,gg,rr)]:
        fs.append((off,float(c),scaled(c)-1,np.array(inds,dtype=int),np.array(list(map(float,sz))),list(map(scaled,sz))))
    z=np.array([1,*uv],float);z[3]=min(max(z[3],.5 if high else 0),1 if high else .5)
    ceiling=-1; previous=3.; best=(3,z.copy())
    for it in range(22):
        heights=terms@z; den=heights[E]; peak=0
        for off,c,lim,inds,sz,gr in fs:
            pat,gain=oracle(heights[inds]-den*sz,gr,scale,lim,target-.0003-off-c*den)
            obj=off+c*den+gain
            peak=max(peak,obj)
            if obj>ceiling+1e-9:
                a=np.array([off,0.,0.,0.])+c*terms[E]
                for ix,n in pat:a+=n*(terms[inds[ix]]-sz[ix]*terms[E])
                constraints.append([-1,*a[1:]]);rhs.append(-a[0])
        if peak<best[0] and (it or high==(uv[2]>=.5)):best=(peak,z.copy())
        if it and (peak<target-eps or peak<=ceiling+2e-8):break
        ans=linprog([1,0,0,0],A_ub=constraints,b_ub=rhs,bounds=[(1,2),((0,1) if k<=L else (0,0)),((0,1) if k<=L else (0,0)),((.5,1) if high else (0,.5))],method='highs',options={'threads':1})
        if not ans.success:break
        ceiling=ans.x[0];z=np.r_[1.,ans.x[1:]]
    return best
# Avoid retaining arrays from every trial row in the discovery oracle cache.
import bounded_oracle, warnings
warnings.filterwarnings("ignore",message="Unrecognized options")
out=[]; records=[]; worst=0
for idx,(x,y,u,v,w) in enumerate(starts):
    hint=(float(u),float(v),float(w))
    primary=w>=F(1,2)
    sol=solve(x,y,hint,primary,.000015)
    if sol[0]>=target-.000015:
        alt=solve(x,y,hint,not primary,.000015)
        if alt[0]<sol[0]:sol=alt
    _,u,v,w=sol[1];u,v,w=(F(round(z*10**10),10**10) for z in (u,v,w))
    k=bisect_left(m.neg_boundaries,-x)
    if k<=L:
        delta=p[k][2];a=1-delta
        u=max(u,(1-a*w)/(1+delta),(1-a-(1-w)*delta)/(2*delta))
        v=max(v,u,1-delta*u)
        if a:v=max(v,(1-(2*u+1-w)*delta)/a)
    else:u=v=F(0)
    assert 0<=u<=v<=1 and 0<=w<=1,(x,u,v,w)
    records.append((x,y,sol[0]));out.append((x,y,u,v,w)); worst=max(worst,sol[0])
    bounded_oracle.cache.clear()
    if idx%300==0:print(idx, float(x), worst,flush=True)
(d/'duals').write_text(''.join(' '.join(map(str,row))+'\n' for row in out))
print('approximate maximum',worst)

(d/"numerical-prices").write_text("".join(f"{x} {y} {r}\n" for x,y,r in records))
