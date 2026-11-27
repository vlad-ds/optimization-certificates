import numpy as np, sys
from scipy.optimize import minimize
import cwrap
from area import hull_area
ns=[3,5,7]
starts=[[-1.6e-05, -0.0030362, -0.0154498, 0.0202663, 0.8109554, -0.0124309, -0.0038762, 0.494961],
        [-0.0026757, 0.0017459, 0.0251476, 0.0031124, 1.2298599, 0.002712, 0.0127327, 0.1977025],
        [0.0023536, -0.0016339, -0.0098177, 0.0237166, 0.8640335, 0.0094752, 0.008925, 1.0029298]]
cwrap.setup(ns,512)
def bodies(x): return [(3,(x[0],x[1]),0.0),(5,(x[2],x[3]),x[4]),(7,(x[5],x[6]),x[7])]
for s in starts:
    x=np.array(s)
    for it in range(4):
        r=minimize(cwrap.area,x,method='Nelder-Mead',options=dict(maxiter=60000,maxfev=60000,xatol=1e-10,fatol=1e-14,adaptive=True)); x=r.x
    print("KG512 lb %.10f"%r.fun, "inner N=2^20: %.10f"%hull_area(bodies(x),1<<20), np.round(x,8).tolist())
