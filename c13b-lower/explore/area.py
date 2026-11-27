import numpy as np
# Reuleaux n-gon of width 1: vertices at R_n*(cos(phi+2pi j/n), sin(...))
def Rn(n): return 1.0/(2*np.sin(np.pi*(n-1)/(2*n)))
def support_points(n, t, phi, psi):
    """support point of placed Reuleaux n-gon in directions psi (array)"""
    R = Rn(n)
    # relative angle
    a = (psi - phi) % (2*np.pi)
    k = np.floor(a/(np.pi/n) + 0.5).astype(int)  # sector index of width pi/n centered at k*pi/n
    # even k -> corner k/2 ; odd k -> arc, centered at direction k*pi/n = theta_j + pi
    k = k % (2*n)
    pts = np.empty((len(psi),2))
    even = (k%2==0)
    ck = (k//2)
    th = phi + 2*np.pi*ck/n
    pts[even,0] = R*np.cos(th[even]); pts[even,1] = R*np.sin(th[even])
    odd = ~even
    # arc direction k*pi/n (relative) = theta_j + pi -> theta_j = k*pi/n - pi
    thj = phi + k[odd]*np.pi/n - np.pi
    pts[odd,0] = R*np.cos(thj) + np.cos(psi[odd]); pts[odd,1] = R*np.sin(thj) + np.sin(psi[odd])
    pts += t
    return pts
def hull_area(bodies, N=8192):
    """bodies: list of (n, t, phi); disk radius 1/2 at origin. inner polygon area (lower approx)"""
    psi = (np.arange(N)+0.5)*2*np.pi/N
    u = np.stack([np.cos(psi), np.sin(psi)],1)
    best = 0.5*u.copy(); hb = np.full(N,0.5)
    for (n,t,phi) in bodies:
        p = support_points(n, np.asarray(t,float), phi, psi)
        h = (p*u).sum(1)
        m = h>hb
        best[m]=p[m]; hb[m]=h[m]
    x,y = best[:,0],best[:,1]
    return 0.5*np.sum(x*np.roll(y,-1)-np.roll(x,-1)*y)
def outer_area(bodies,N=8192):
    psi = (np.arange(N))*2*np.pi/N
    u = np.stack([np.cos(psi), np.sin(psi)],1)
    hb=np.full(N,0.5)
    for (n,t,phi) in bodies:
        p = support_points(n, np.asarray(t,float), phi, psi)
        hb=np.maximum(hb,(p*u).sum(1))
    d=2*np.pi/N
    # polygon from halfplanes: area = 0.5*sum h_k * len_k ; len_k = (h_{k-1}+h_{k+1}-2h_k cos d)/sin d ... 
    hm=np.roll(hb,1); hp=np.roll(hb,-1)
    L=(hm - hb*np.cos(d))/np.sin(d) + (hp - hb*np.cos(d))/np.sin(d)
    return 0.5*np.sum(hb*L)
