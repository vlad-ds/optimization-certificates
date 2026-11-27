"""Floating-point discovery scores using Tomar's normalized hat density."""
from fractions import Fraction
from pathlib import Path
import json
import numpy as np

HERE = Path(__file__).resolve().parent
data = json.loads((HERE / "tomar.json").read_text())
q = lambda seq: np.array([float(Fraction(t)) for t in seq])
nodes = q(data["nodes"])
weights = q(data["rho"])
density = np.r_[0, 2*weights/(nodes[2:]-nodes[:-2]), 0] / weights.sum()
def quadrature(order):
    z, w = np.polynomial.legendre.leggauss(order)
    u = (1+z[:, None])/2
    x = nodes[:-1]+u*np.diff(nodes)
    mass = w[:,None]*np.diff(nodes)/2*(density[:-1]+u*np.diff(density))
    return x.ravel(), mass.ravel()

def score(p,x,mass):
    roots = np.roots(p)
    return np.log(p[0])+sum(np.dot(mass,np.log(abs(x-z))) for z in roots)
if __name__ == "__main__":
    x,mass=quadrature(6)
    polys=json.loads((HERE / "mckee.json").read_text())
    print("mass and mean",mass.sum(),np.dot(x,mass))
    for s,i,p in sorted((score(p,x,mass),i+1,p) for i,p in enumerate(polys))[:35]:
        print(f"{s:.9f}",i,p)
