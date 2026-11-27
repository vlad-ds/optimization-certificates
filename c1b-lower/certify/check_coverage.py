#!/usr/bin/env python3
"""Exact-rational check that the closed boxes of a certificate bundle cover the reduced domain
   D = [0,1/2] x [0,a] x [-a,a],  a = bundle['domain_a'] (checked rigorously to be >= 2/pi).
Method: every box lies in D, boxes are pairwise interior-disjoint, and sum of volumes == vol(D).
(A finite union of closed boxes inside D with disjoint interiors and full volume is closed, of full
 measure in D, hence equal to D.)"""
from fractions import Fraction as Fr
def check(boxes, a):
    from flint import arb
    pi=arb.pi(); assert (2/pi).upper() < arb(a.numerator)/arb(a.denominator), "domain bound a < 2/pi"
    D=[(Fr(0),Fr(1,2)),(Fr(0),a),(-a,a)]
    B=[[(Fr(b[0]),Fr(b[1])),(Fr(b[2]),Fr(b[3])),(Fr(b[4]),Fr(b[5]))] for b in boxes]
    vol=Fr(0)
    for bx in B:
        for (l,h),(L,H) in zip(bx,D):
            if not (L<=l<=h<=H): return False,"box outside domain: %s"%bx
        v=Fr(1)
        for l,h in bx: v*=h-l
        vol+=v
    VD=Fr(1,2)*a*(2*a)
    if vol!=VD: return False,f"volume mismatch: sum={float(vol)} domain={float(VD)}"
    # pairwise interior-disjointness (sort by first coordinate to prune)
    idx=sorted(range(len(B)),key=lambda i:B[i][0][0])
    for ii in range(len(idx)):
        bi=B[idx[ii]]
        for jj in range(ii+1,len(idx)):
            bj=B[idx[jj]]
            if bj[0][0]>=bi[0][1]: break
            if all(max(bi[d][0],bj[d][0])<min(bi[d][1],bj[d][1]) for d in range(3)):
                return False,f"overlapping boxes {bi} {bj}"
    return True,f"{len(B)} boxes tile D exactly (volume {float(VD)})"
