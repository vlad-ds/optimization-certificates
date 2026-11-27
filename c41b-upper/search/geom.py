"""Exploration geometry (float): area of H ∩ ⋂ L_k, where each L_k is
outer-cone minus open inner quadrant. Pieces are convex polygons."""
import numpy as np, math

def clip(poly, n, c):
    """keep n.p <= c"""
    out = []
    m = len(poly)
    if m == 0: return out
    for i in range(m):
        P = poly[i]; Q = poly[(i+1) % m]
        dp = n[0]*P[0]+n[1]*P[1]-c; dq = n[0]*Q[0]+n[1]*Q[1]-c
        if dp <= 0: out.append(P)
        if (dp < 0 < dq) or (dq < 0 < dp):
            t = dp/(dp-dq)
            out.append((P[0]+t*(Q[0]-P[0]), P[1]+t*(Q[1]-P[1])))
    return out

def area(poly):
    s = 0.0
    for i in range(len(poly)):
        x1,y1 = poly[i]; x2,y2 = poly[(i+1)%len(poly)]
        s += x1*y2-x2*y1
    return 0.5*s

def constraints(angles_types, params):
    """angles_types: list of (theta, typ) typ in {'L','R'}; params: list of (a,b).
    Returns outer halfplanes [(n,c)] meaning n.p<=c, and quadrants [((n1,c1),(n2,c2))]
    meaning {n1.p < c1 and n2.p < c2} (removed)."""
    outer = [((0.0,-1.0),0.0), ((0.0,1.0),1.0)]
    quads = []
    for (th,typ),(a,b) in zip(angles_types, params):
        c, s = math.cos(th), math.sin(th)
        n1 = (c,-s); n2 = (s,c)
        m1 = (-c,s); m2 = (-s,-c)
        if typ == 'L':
            outer += [(n1, a+1), (m2, -b)]
            quads.append(((n1, a), (m2, -(b+1))))
        else:
            outer += [(m1, -a), (n2, b)]
            quads.append(((m1, -(a+1)), (n2, b-1)))
    return outer, quads

BIG = 1e3
def pieces(outer, quads):
    K = [(-BIG,-BIG),(BIG,-BIG),(BIG,BIG),(-BIG,BIG)]
    for n,c in outer:
        K = clip(K, n, c)
        if len(K) < 3: return []
    cur = [K]
    for (n1,c1),(n2,c2) in quads:
        nxt = []
        for P in cur:
            A = clip(P, (-n1[0],-n1[1]), -c1)   # n1.p >= c1
            if len(A) >= 3 and area(A) > 1e-14: nxt.append(A)
            B = clip(P, n1, c1)
            B = clip(B, (-n2[0],-n2[1]), -c2)    # n2.p >= c2
            if len(B) >= 3 and area(B) > 1e-14: nxt.append(B)
        cur = nxt
        if not cur: return []
    return cur

def total_area(at, params):
    o,q = constraints(at, params)
    return sum(area(P) for P in pieces(o,q))
