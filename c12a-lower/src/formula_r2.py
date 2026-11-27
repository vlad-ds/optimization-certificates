"""Float evaluation of the exact expectation for the rule u = lam * r2."""
import numpy as np, sys
from scipy import integrate

def lens(s, t, d):
    if d >= s + t: return 0.0
    if d <= abs(s - t): return np.pi * min(s, t) ** 2
    a1 = np.arccos(np.clip((d * d + s * s - t * t) / (2 * d * s), -1, 1))
    a2 = np.arccos(np.clip((d * d + t * t - s * s) / (2 * d * t), -1, 1))
    k = 0.5 * np.sqrt(max(0.0, (-d + s + t) * (d + s - t) * (d - s + t) * (d + s + t)))
    return s * s * a1 + t * t * a2 - k

def S(s, t, d):
    l = lens(s, t, d)
    A = np.pi * s * s - l; B = np.pi * t * t - l
    U = A + B + l
    ka = s <= d; kb = t <= d
    if ka and kb: f = (1 + A) * (1 + B) + l
    elif ka: f = 1 + A
    elif kb: f = 1 + B
    else: f = 1.0
    return np.exp(-U) * f

def B(lam):
    def inner(d):
        c = d / lam
        pts = sorted(set([x for x in [c - d, d] if 0 < x < c]))
        v, _ = integrate.quad(lambda s: S(s, c - s, d), 0, c, points=pts or None, limit=200, epsabs=1e-12)
        return d * v
    I, err = integrate.quad(inner, 0, 6, limit=400, epsabs=1e-11)
    return 1.5 * lam - lam ** 3 / 4 - np.pi * lam * I, err

if __name__ == '__main__':
    for lam in [float(x) for x in sys.argv[1:]] or [0.5, 0.55]:
        print(lam, B(lam))
