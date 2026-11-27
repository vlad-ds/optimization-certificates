#!/usr/bin/env python3
"""Verifier 1 for the C41b upper-bound certificate (exact rational arithmetic, python-flint fmpq).

Independent of the search engine and of verifier 2 (which is written in C with GMP).
It checks, in exact arithmetic:
  (a) the side conditions of the proof (unit rational directions, the angle window,
      the band-area bound for split corridors, the parameter-domain lemma);
  (b) that the bisection tree covers the root parameter box exactly;
  (c) that on every leaf box an exact upper bound on the area is < T.
The per-leaf bound is the minimum of
  U_fat : area of (strip ∩ relaxed outer half-planes) minus the intersection over the box of
          the inner quadrants  (computed by splitting into convex pieces), and
  U_tan : the Brunn-Minkowski tangent bound over the 2^K convex arm-pieces (PROOF.md, Lemma 6).
Usage: verifier1.py cert.json [--jobs N] [--T p/q] [--quiet]
Exit code 0 iff the certificate is accepted.
"""
import sys, json, gzip, hashlib, os, argparse
from flint import fmpq
from multiprocessing import Pool
import numpy as np

_SM = {}
def _subset_matrix(n):
    if n not in _SM:
        codes = np.arange(1 << n, dtype=np.int64)
        _SM[n] = (codes, ((codes[:, None] >> np.arange(n)) & 1).astype(float))
    return _SM[n][1]
def _subset_codes(n):
    _subset_matrix(n); return _SM[n][0]

ZERO = fmpq(0); ONE = fmpq(1); HALF = fmpq(1, 2)

def Q(s):
    if isinstance(s, int): return fmpq(s)
    if '/' in s:
        a, b = s.split('/'); return fmpq(int(a), int(b))
    return fmpq(int(s))

# ---------------- polygon kernel (exact) ----------------
def clip(poly, nx, ny, c):
    """keep nx*x+ny*y <= c ; poly = list of (x,y) in CCW order."""
    n = len(poly)
    if n == 0: return []
    out = []
    vals = [nx * p[0] + ny * p[1] - c for p in poly]
    for i in range(n):
        j = i + 1 if i + 1 < n else 0
        P, dp, dq = poly[i], vals[i], vals[j]
        if dp <= 0: out.append(P)
        if (dp < 0 and dq > 0) or (dp > 0 and dq < 0):
            Qp = poly[j]; t = dp / (dp - dq)
            out.append((P[0] + t * (Qp[0] - P[0]), P[1] + t * (Qp[1] - P[1])))
    # drop consecutive duplicates
    res = []
    for p in out:
        if not res or res[-1] != p: res.append(p)
    if len(res) > 1 and res[0] == res[-1]: res.pop()
    return res

def area2(poly):
    """twice the signed area"""
    s = ZERO; n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]; x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return s

def big_strip(B):
    return [(-B, ZERO), (B, ZERO), (B, ONE), (-B, ONE)]

# ---------------- problem description ----------------
class Problem:
    def __init__(self, cert):
        self.T = Q(cert['T'])
        self.cons = []
        for c in cert['constraints']:
            t = c['type']; co = Q(c['cos']); si = Q(c['sin'])
            self.cons.append((t, co, si))
        self.K = len(self.cons); self.D = 2 * self.K - 1
        self.root = [(Q(a), Q(b)) for a, b in cert['root_box']]
        # far-away coordinate for the initial strip polygon (strictly larger than any extent)
        self.B = fmpq(1000)
        # arm-piece half-planes: (nx, ny, o0, ox, oh)  meaning  n.q <= o0 + ox*x_k + oh*h_k
        self.pieces = []
        for (t, c, s) in self.cons:
            if t == 'L':
                A = [(c, -s, -ONE, c, -s), (-s, -c, ZERO, -s, -c), (s, c, ONE, s, c)]
                Bp = [(-c, s, ONE, -c, s), (c, -s, ZERO, c, -s), (-s, -c, ZERO, -s, -c)]
            else:
                A = [(-c, s, -ONE, -c, s), (-s, -c, ONE, -s, -c), (s, c, ZERO, s, c)]
                Bp = [(-c, s, ZERO, -c, s), (c, -s, ONE, c, -s), (s, c, ZERO, s, c)]
            self.pieces.append((A, Bp))

    def kr(self, box, k):
        """(x range, h range) of corridor k in the box"""
        if k == 0: return (ZERO, ZERO), box[0]
        return box[2 * k - 1], box[2 * k]

    # ---- side conditions ----
    def side_conditions(self):
        T = self.T; msgs = []
        ok = True
        if not (T >= fmpq(5, 3)): ok = False; msgs.append("T < 5/3")
        if self.cons[0][0] != 'L': ok = False; msgs.append("constraint 0 must be of type L")
        maxang_cos = None; minR_sin = None
        for i, (t, c, s) in enumerate(self.cons):
            if t not in ('L', 'R'): ok = False; msgs.append("bad type")
            if c * c + s * s != 1 or not (c > 0 and s > 0): ok = False; msgs.append(f"constraint {i}: not a unit vector in the open first quadrant")
            # split corridor -> band of area 1/s or 1/c must be <= T  (s*T >= 1, c*T >= 1)
            if not (s * T >= 1 and c * T >= 1): ok = False; msgs.append(f"constraint {i}: band area exceeds T")
            if t == 'R' and (minR_sin is None or s < minR_sin): minR_sin = s
            if maxang_cos is None or c < maxang_cos: maxang_cos = c
        # partial rotations: beta1 < max angle -> area <= 1/cos(beta1) < 1/cos(max angle) <= T
        if not (maxang_cos * T >= 1): ok = False; msgs.append("window: 1/cos(max angle) > T")
        if minR_sin is not None and not (minR_sin * T >= 1): ok = False; msgs.append("window: 1/sin(min right angle) > T")
        if minR_sin is None or all(t != 'L' for t, _, _ in self.cons): ok = False; msgs.append("need both turn types")
        # parameter domain lemma
        if len(self.root) != self.D: ok = False; msgs.append("root box dimension")
        ext = []  # (left reach, right reach) of the outer cone in the strip, as functions of the corner x
        for i, (t, c, s) in enumerate(self.cons):
            hr = self.root[0] if i == 0 else self.root[2 * i]
            if t == 'L':
                if hr != (-(s + c), ONE): ok = False; msgs.append(f"h-range of constraint {i} must be [-(s+c),1]")
                ext.append(((1 + s + c) * c / s, (1 + s + c) * s / c))
            else:
                if hr != (ZERO, 1 + s + c): ok = False; msgs.append(f"h-range of constraint {i} must be [0,1+s+c]")
                ext.append(((1 + s + c) * s / c, (1 + s + c) * c / s))
        L0, R0 = ext[0]
        for i in range(1, self.K):
            xl, xh = self.root[2 * i - 1]
            Lk, Rk = ext[i]
            # x_k > xh  =>  overlap of [-L0,R0] and [x-Lk,x+Rk] has length < R0 - (xh - Lk) <= T
            if not (R0 - (xh - Lk) <= T): ok = False; msgs.append(f"x-range upper end of constraint {i} too small")
            if not ((xl + Rk) - (-L0) <= T): ok = False; msgs.append(f"x-range lower end of constraint {i} too large")
        return ok, msgs

    # ---- bounds ----
    def u_fat(self, box):
        P = big_strip(self.B)
        quads = []
        for k, (t, c, s) in enumerate(self.cons):
            (x0, x1), (h0, h1) = self.kr(box, k)
            if t == 'L':
                P = clip(P, c, -s, c * x1 - s * h0)
                P = clip(P, -s, -c, -(s * x0 + c * h0))
                # removed open quadrant  {n1.q < c x0 - s h1 - 1} ∩ {n2.q > s x1 + c h1 + 1}
                quads.append(((c, -s, c * x0 - s * h1 - 1), (-s, -c, -(s * x1 + c * h1 + 1))))
            else:
                P = clip(P, -c, s, -(c * x0 - s * h1))
                P = clip(P, s, c, s * x1 + c * h1)
                # removed open quadrant {n1.q > c x1 - s h0 + 1} ∩ {n2.q < s x0 + c h0 - 1}
                quads.append(((-c, s, -(c * x1 - s * h0 + 1)), (s, c, s * x0 + c * h0 - 1)))
            if len(P) < 3: return ZERO
        cur = [P]
        for (a1, b1, c1), (a2, b2, c2) in quads:  # quadrant = {a1.q < c1} ∩ {a2.q < c2}
            nxt = []
            for R in cur:
                A = clip(R, -a1, -b1, -c1)            # a1.q >= c1
                if len(A) >= 3 and area2(A) > 0: nxt.append(A)
                Bp = clip(clip(R, a1, b1, c1), -a2, -b2, -c2)   # a1.q <= c1, a2.q >= c2
                if len(Bp) >= 3 and area2(Bp) > 0: nxt.append(Bp)
            cur = nxt
            if not cur: return ZERO
        return sum((area2(R) for R in cur), ZERO) / 2

    def u_tan(self, box):
        K, D = self.K, self.D
        # tangent point = exact centre of the box; w[d] = full width (half-width = w/2)
        pc = [(a + b) / 2 for a, b in box]
        w = [b - a for a, b in box]
        total = ZERO
        cands = []
        for sg in range(1 << K):
            hps = []
            for k in range(K):
                for hp in self.pieces[k][(sg >> k) & 1]:
                    hps.append((k, hp))
            # fattened piece
            P = big_strip(self.B)
            for k, (nx, ny, o0, ox, oh) in hps:
                (x0, x1), (h0, h1) = self.kr(box, k)
                P = clip(P, nx, ny, o0 + (ox * x1 if ox > 0 else ox * x0) + (oh * h1 if oh > 0 else oh * h0))
                if len(P) < 3: break
            if len(P) < 3: continue
            ufat = area2(P) / 2
            if ufat <= 0: continue
            # piece at the centre
            P = big_strip(self.B)
            offs = []
            for k, (nx, ny, o0, ox, oh) in hps:
                xk = ZERO if k == 0 else pc[2 * k - 1]; hk = pc[0] if k == 0 else pc[2 * k]
                o = o0 + ox * xk + oh * hk
                offs.append(o)
                P = clip(P, nx, ny, o)
                if len(P) < 3: break
            used = False
            if len(P) >= 3:
                a0 = area2(P) / 2
                if a0 > 0:
                    g = [ZERO] * D
                    n = len(P)
                    for e in range(n):
                        v1 = P[e]; v2 = P[(e + 1) % n]
                        # supporting half-planes of the edge; use the one with the smallest
                        # weighted parameter gradient (ties: first in order).  Any choice is a
                        # valid supergradient (PROOF.md, Lemma 6).
                        found = None; bestw = None
                        for idx, (k, (nx, ny, o0, ox, oh)) in enumerate(hps):
                            if nx * v1[0] + ny * v1[1] == offs[idx] and nx * v2[0] + ny * v2[1] == offs[idx]:
                                wt = (oh if oh >= 0 else -oh) * w[0 if k == 0 else 2 * k] / 2
                                if k > 0: wt += (ox if ox >= 0 else -ox) * w[2 * k - 1] / 2
                                if bestw is None or wt < bestw: bestw = wt; found = idx
                        if found is None:
                            # must be one of the strip edges y=0 or y=1 (offsets independent of parameters)
                            if (v1[1] == 0 and v2[1] == 0) or (v1[1] == 1 and v2[1] == 1): continue
                            raise RuntimeError("edge without a supporting constraint")
                        k, (nx, ny, o0, ox, oh) = hps[found]
                        ln = -ny * (v2[0] - v1[0]) + nx * (v2[1] - v1[1])
                        if ln < 0: ln = -ln
                        if k > 0: g[2 * k - 1] += ln * ox
                        g[0 if k == 0 else 2 * k] += ln * oh
                    m = ZERO
                    for d in range(D):
                        gd = g[d] if g[d] >= 0 else -g[d]
                        m += gd * w[d] / 2
                    cands.append((a0 + m * m / (4 * a0), ufat, g))
                    used = True
            if not used: total += ufat
        # choose the subset S of candidate pieces that get the tangent bound (any S is valid,
        # PROOF.md Lemma 7); the search is guided by floating point, the value is exact.
        return total + self._best_subset(cands, w)

    def _joint(self, cands, S, w):
        t = ZERO; G = [ZERO] * self.D
        for i, (ca, cf, g) in enumerate(cands):
            if (S >> i) & 1:
                t += ca
                for d in range(self.D): G[d] += g[d]
            else:
                t += cf
        for d in range(self.D):
            t += (G[d] if G[d] >= 0 else -G[d]) * w[d] / 2
        return t

    def _best_subset(self, cands, w):
        nc = len(cands)
        if nc == 0: return ZERO
        D = self.D
        ca = np.array([float(c[0]) for c in cands]); cf = np.array([float(c[1]) for c in cands])
        g = np.array([[float(x) for x in c[2]] for c in cands]); wf = np.array([float(x) / 2 for x in w])
        if nc <= 14:
            M = _subset_matrix(nc)
            t = M @ ca + (1 - M) @ cf + np.abs(M @ g) @ wf
            order = np.argsort(t, kind='stable')[:4]
            tries = [int(_subset_codes(nc)[i]) for i in order]
        else:  # greedy single toggles starting from the full set
            inn = np.ones(nc)
            def val(v): return v @ ca + (1 - v) @ cf + np.abs(v @ g) @ wf
            best = val(inn); imp = True
            while imp:
                imp = False
                for j in range(nc):
                    inn[j] = 1 - inn[j]; v = val(inn)
                    if v < best - 1e-15: best = v; imp = True
                    else: inn[j] = 1 - inn[j]
            tries = [sum(1 << i for i in range(nc) if inn[i] > 0.5)]
        best = None
        for S in tries:
            v = self._joint(cands, S, w)
            if best is None or v < best: best = v
            if best < self.T: break
        return best

    def leaf_ok(self, box):
        if self.u_fat(box) < self.T: return True
        return self.u_tan(box) < self.T

# ---------------- tree traversal ----------------
def leaves(tree, root, D):
    """yield leaf boxes in preorder; raise on malformed tree"""
    pos = 0; n = len(tree)
    stack = [list(root)]
    while stack:
        box = stack.pop()
        if pos >= n: raise ValueError("tree truncated")
        code = tree[pos]; pos += 1
        if code == 0:
            yield box
        elif 1 <= code <= D:
            d = code - 1
            lo, hi = box[d]; m = (lo + hi) / 2
            left = list(box); left[d] = (lo, m)
            right = list(box); right[d] = (m, hi)
            stack.append(right); stack.append(left)
        else:
            raise ValueError(f"invalid node code {code} at byte {pos-1}")
    if pos != n: raise ValueError("trailing bytes after tree")

_STOP = None
def _init_stop(ev):
    global _STOP
    _STOP = ev

def _worker(args):
    certd, tree, wid, nw, quiet = args
    prob = Problem(certd)
    n = 0; bad = None; cnt = 0
    for i, box in enumerate(leaves(tree, prob.root, prob.D)):
        n += 1
        if i % nw != wid: continue
        cnt += 1
        if not prob.leaf_ok(box):
            bad = i; _STOP.set(); break
        if cnt % 2000 == 0 and _STOP.is_set(): break
        if not quiet and wid == 0 and cnt % 50000 == 0:
            print(f"[v1] worker 0: {cnt} leaves checked", flush=True)
    return n, cnt, bad

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cert'); ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--T', default=None, help='override the claimed bound (negative controls)')
    ap.add_argument('--tree', default=None, help='override the tree file (negative controls)')
    ap.add_argument('--quiet', action='store_true')
    a = ap.parse_args()
    cert = json.load(open(a.cert))
    if a.T is not None: cert['T'] = a.T
    base = os.path.dirname(os.path.abspath(a.cert))
    tpath = a.tree if a.tree else os.path.join(base, cert['tree_file'])
    raw = open(tpath, 'rb').read()
    if a.tree is None:
        h = hashlib.sha256(raw).hexdigest()
        if h != cert['tree_sha256']:
            print("REJECT: tree sha256 mismatch"); sys.exit(1)
    tree = gzip.decompress(raw) if tpath.endswith('.gz') else raw
    prob = Problem(cert)
    ok, msgs = prob.side_conditions()
    if not ok:
        print("REJECT: side conditions failed:", "; ".join(msgs)); sys.exit(1)
    print(f"[v1] side conditions OK (T = {prob.T} = {float(prob.T):.10f}, K = {prob.K}, D = {prob.D})", flush=True)
    try:
        nl = sum(1 for _ in leaves(tree, prob.root, prob.D))
    except ValueError as e:
        print("REJECT: malformed tree:", e); sys.exit(1)
    print(f"[v1] tree parsed: {nl} leaf boxes; they tile the root box", flush=True)
    from multiprocessing import Manager
    with Manager() as man:
        ev = man.Event()
        with Pool(a.jobs, initializer=_init_stop, initargs=(ev,)) as pool:
            res = pool.map(_worker, [(cert, tree, w, a.jobs, a.quiet) for w in range(a.jobs)])
    tot = sum(r[1] for r in res)
    bads = [r[2] for r in res if r[2] is not None]
    if bads or tot != nl:
        print(f"REJECT: leaf {min(bads) if bads else '?'} has bound >= T (checked {tot}/{nl})"); sys.exit(1)
    print(f"[v1] ACCEPT: all {nl} leaves have exact area bound < T = {prob.T}")
    sys.exit(0)

if __name__ == '__main__':
    main()
