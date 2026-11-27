import sys, numpy as np
from scipy.optimize import minimize
from multiprocessing import Pool
import cwrap
ns=[int(x) for x in sys.argv[1].split(',')]; NR=int(sys.argv[2]); KG=int(sys.argv[3]) if len(sys.argv)>3 else 128
def init(): cwrap.setup(ns,KG)
def run(seed):
    rng=np.random.default_rng(seed)
    x=[rng.uniform(-.04,.04),rng.uniform(0,.04)]
    for n in ns[1:]: x+=[rng.uniform(-.04,.04),rng.uniform(-.04,.04),rng.uniform(0,2*np.pi/n)]
    x=np.array(x); best=None
    for it in range(3):
        r=minimize(cwrap.area,x,method='Nelder-Mead',options=dict(maxiter=40000,maxfev=40000,xatol=1e-9,fatol=1e-13,adaptive=True,initial_simplex=None))
        x=r.x
    return r.fun, list(r.x)
if __name__=='__main__':
    with Pool(28,initializer=init) as P: res=P.map(run,range(NR))
    res.sort()
    for v,x in res[:10]: print(f"{v:.9f}", np.round(x,7).tolist())
