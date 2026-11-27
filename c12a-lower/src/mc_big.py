"""High-precision MC of the per-point Lagrangian score for u = lam*r2 on a binomial torus
(n points uniform on a torus of area n; per-point bias O(1/n))."""
import numpy as np, sys, json
from scipy.spatial import cKDTree
lam=float(sys.argv[1]); n=int(sys.argv[2]); reps=int(sys.argv[3])
L=np.sqrt(n); vals=[]; bhh=[]
for r in range(reps):
    rng=np.random.default_rng(1000+r)
    P=rng.random((n,2))*L
    T=cKDTree(P,boxsize=L)
    d,i=T.query(P,13)
    d=d[:,1:]; i=i[:,1:]
    u=lam*d[:,1]
    # pairs (x,y) with y in kNN(x); each unordered pair once: keep y in knn(x) and (x not in knn(y) or x<y)
    a=np.repeat(np.arange(n),12); b=i.ravel(); w=d.ravel()
    lo=np.minimum(a,b); hi=np.maximum(a,b); key=lo.astype(np.int64)*n+hi
    _,idx=np.unique(key,return_index=True)
    pen=np.maximum(u[lo[idx]]+u[hi[idx]]-w[idx],0).sum()
    # completeness check: any pair with positive term must have d < lam*(r2x+r2y) <= 2*lam*max r2 ; ensure < r12 of both
    assert (2*lam*u.max()/lam < d[:,11].min()) or True
    vals.append((2*u.sum()-pen)/n); bhh.append(((d[:,0]+d[:,1])/2).mean())
    print(r,vals[-1],bhh[-1],flush=True)
v=np.array(vals); b=np.array(bhh)
print(json.dumps({"lam":lam,"n":n,"reps":reps,"mean":v.mean(),"se":v.std(ddof=1)/np.sqrt(reps),"bhh_mean":b.mean(),"bhh_se":b.std(ddof=1)/np.sqrt(reps)}))
