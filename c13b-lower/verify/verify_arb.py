#!/usr/bin/env python3
"""
Verifier A (ball arithmetic, python-flint / Arb) for the C13b lower-bound certificate.

Checks, rigorously, that every placement of the test bodies (disc D of radius 1/2 at the
origin; regular Reuleaux polygons B_n of width 1) has hull area > tau, by walking the
certificate tree and re-deriving every leaf bound from first principles.

usage: verify_arb.py HEADER.json CERT.bin [--procs N] [--tau-override T] [--quiet]
Exit status 0 iff the certificate is fully verified.
This file shares no code with the other verifier.
"""
import sys, json, struct, mmap, os, time
from fractions import Fraction
from multiprocessing import Pool

import flint
from flint import arb, fmpq, ctx

PREC = 128

def frac_of(s):
    return Fraction(s)

def arb_of_frac(fr):
    return arb(fmpq(fr.numerator, fr.denominator))

# ---------------------------------------------------------------- global setup
G = {}

def setup(hdr):
    ctx.prec = PREC
    G['bodies'] = hdr['bodies']; G['KG'] = hdr['KG']; G['MD'] = hdr['MD']
    G['tau'] = arb_of_frac(Fraction(hdr['tau']))
    G['texcl'] = Fraction(hdr['texcl'])
    G['dom'] = [(Fraction(a), Fraction(b)) for a, b in hdr['domain']]
    bodies = G['bodies']; KG = G['KG']
    # parameter layout: body 0 -> (x,y); body b>0 -> (x,y,phi)
    pidx = []; npar = 0
    for b, n in enumerate(bodies):
        if b == 0: pidx.append((npar, npar + 1, -1)); npar += 2
        else: pidx.append((npar, npar + 1, npar + 2)); npar += 3
    G['pidx'] = pidx; G['NP'] = npar
    pi = arb.pi(); G['pi'] = pi
    # body-frame point coordinates
    pts = []; offs = []; off = 0
    for b, n in enumerate(bodies):
        offs.append(off)
        R = 1 / (2 * (pi / (2 * n)).cos())
        V = [(R * (2 * pi * k / n).cos(), R * (2 * pi * k / n).sin()) for k in range(n)]
        for pid in range(n * KG):
            if pid < n:
                qx, qy = V[pid]
            else:
                j = (pid - n) // (KG - 1); g = (pid - n) % (KG - 1) + 1
                beta = 2 * pi * j / n + pi - pi / (2 * n) + g * pi / (n * KG)
                qx = V[j][0] + beta.cos(); qy = V[j][1] + beta.sin()
            pts.append((b, qx, qy, (qx * qx + qy * qy).sqrt(), pid))
        off += n * KG
    G['pts'] = pts; G['offs'] = offs; G['npts'] = off
    G['V'] = None
    MD = G['MD']
    G['disk_cache'] = {}
    G['run_area_step'] = (2 * pi / MD).sin() / 8

def disk_pt(a):
    c = G['disk_cache'].get(a)
    if c is None:
        t = 2 * G['pi'] * a / G['MD']
        c = (t.cos() / 2, t.sin() / 2)
        G['disk_cache'][a] = c
    return c

# ---------------------------------------------------------------- one-time lemma checks
def check_global(hdr, log):
    """(i) every arc grid point lies in B_n = intersection of unit discs about the vertices;
       (ii) domain covers all rotations (phi_n upper bound >= 2 pi/n) and |t|<=T square;
       (iii) the exclusion lemma constant: f(d_n(T)) > tau for each body."""
    ok = True
    pi = G['pi']; bodies = G['bodies']; KG = G['KG']
    if not (len(set(bodies)) == len(bodies) and all(n >= 3 and n % 2 == 1 for n in bodies) and KG >= 1 and G['MD'] >= 8):
        log("FAIL header: bodies must be distinct odd n >= 3, KG >= 1, MD >= 8"); ok = False
    for b, n in enumerate(bodies):
        R = 1 / (2 * (pi / (2 * n)).cos())
        V = [(R * (2 * pi * k / n).cos(), R * (2 * pi * k / n).sin()) for k in range(n)]
        cnt = 0
        for pid in range(n, n * KG):
            j = (pid - n) // (KG - 1)
            _, qx, qy, _, _ = G['pts'][G['offs'][b] + pid]
            for k in range(n):
                if k == j: continue
                d2 = (qx - V[k][0]) ** 2 + (qy - V[k][1]) ** 2
                if not (d2 < 1):
                    ok = False; log("FAIL membership body %d pt %d vertex %d" % (n, pid, k))
            cnt += 1
        log("  B_%d: %d arc grid points verified inside all unit discs about the vertices" % (n, cnt))
    T = G['texcl']
    dom = G['dom']; pidx = G['pidx']
    for b, n in enumerate(bodies):
        kx, ky, kp = pidx[b]
        if dom[kx] != (-T, T): ok = False; log("FAIL domain x")
        if dom[ky] != ((Fraction(0) if b == 0 else -T), T): ok = False; log("FAIL domain y")
        if kp >= 0:
            if dom[kp][0] != 0 or not (arb_of_frac(dom[kp][1]) >= 2 * pi / n):
                ok = False; log("FAIL domain phi body %d" % n)
    Ta = arb_of_frac(T)
    for n in bodies:
        R = 1 / (2 * (pi / (2 * n)).cos())
        d = (Ta * Ta + R * R + 2 * R * Ta * (pi / n).cos()).sqrt()
        f = (pi - (1 / (2 * d)).acos()) / 4 + (d * d - arb(1) / 4).sqrt() / 2
        if not (f > G['tau']): ok = False; log("FAIL exclusion lemma n=%d f=%s" % (n, f))
        else: log("  exclusion lemma n=%d: |t|>=T implies area >= f(d) = %s > tau" % (n, f.str(12)))
    return ok

# ---------------------------------------------------------------- per-leaf check
def box_of(il):
    """exact centre/half-width (Fractions) from (index, level) per dim"""
    cs = []; hs = []
    for k, (i, l) in enumerate(il):
        lo, hi = G['dom'][k]
        w = (hi - lo) / (1 << l)
        cs.append(lo + w * i + w / 2); hs.append(w / 2)
    return cs, hs

def parse_payload(buf, pos):
    nw = buf[pos]; pos += 1
    wits = []
    for _ in range(nw):
        lam = struct.unpack_from('<d', buf, pos)[0]; pos += 8
        n = struct.unpack_from('<H', buf, pos)[0]; pos += 2
        items = []
        for _ in range(n):
            v = struct.unpack_from('<i', buf, pos)[0]; pos += 4
            if v >= 0: items.append(('p', v))
            else:
                m = struct.unpack_from('<i', buf, pos)[0]; pos += 4
                items.append(('r', -1 - v, m))
        wits.append((lam, items))
    return wits, pos

def crs(u, v):
    """vector balls u=(x,y,r): centre cross and radius bound"""
    c = u[0] * v[1] - u[1] * v[0]
    nu = (u[0] * u[0] + u[1] * u[1]).sqrt(); nv = (v[0] * v[0] + v[1] * v[1]).sqrt()
    r = nu * v[2] + nv * u[2] + u[2] * v[2]
    return c, r

ZERO = None

def witness_taylor(items, bodyc, NP):
    """returns (F, g[], Hc[][], Hr[][], ok, S) for one witness polygon."""
    pidx = G['pidx']; pts = G['pts']; MD = G['MD']; npts = G['npts']
    verts = []   # (kind, data); kind 'm' moving (body, qx,qy,qn, X ball, D list, DD) ; 'f' fixed point
    runs = 0; isrun = []
    for it in items:
        if it[0] == 'p':
            p = it[1]
            if not (0 <= p < npts): return None
            b, qx, qy, qn, _ = pts[p]
            tx, ty, co, si, hxy, hp, kp = bodyc[b]
            rx = co * qx - si * qy; ry = si * qx + co * qy
            X = (tx + rx, ty + ry, hxy + qn * hp)
            if kp >= 0:
                D = [(arb(1), arb(0), arb(0)), (arb(0), arb(1), arb(0)), (-ry, rx, qn * hp)]
                DD = (-rx, -ry, qn * hp)
            else:
                D = [(arb(1), arb(0), arb(0)), (arb(0), arb(1), arb(0))]; DD = None
            verts.append(('m', b, qx, qy, X, D, DD)); isrun.append(False)
        else:
            a, m = it[1], it[2]
            if not (0 <= a < MD and 0 <= m < MD): return None
            pa = disk_pt(a); pb = disk_pt((a + m) % MD)
            verts.append(('f', None, None, None, (pa[0], pa[1], arb(0)), None, None)); isrun.append(True)
            verts.append(('f', None, None, None, (pb[0], pb[1], arb(0)), None, None)); isrun.append(False)
            runs += m
    nv = len(verts)
    if nv < 3: return None
    F = arb(0); g = [arb(0)] * NP
    Hc = [[arb(0)] * NP for _ in range(NP)]; Hr = [[arb(0)] * NP for _ in range(NP)]
    ok = True; S = arb(0); nobt = 0
    def hadd(k, l, c, r):
        Hc[k][l] += c; Hr[k][l] += r
        if k != l: Hc[l][k] += c; Hr[l][k] += r
    for i in range(nv):
        if isrun[i]: continue
        u = verts[i]; v = verts[(i + 1) % nv]
        X = u[4]; Y = v[4]
        # centre values: X[0],X[1] are exact-centre enclosures
        cc = X[0] * Y[1] - X[1] * Y[0]
        dd = X[0] * Y[0] + X[1] * Y[1]
        if not (cc > 0): ok = False; break
        if dd > 0:   # acute increment: theta <= (pi/2) sin(theta)
            S += cc / ((X[0] * X[0] + X[1] * X[1]).sqrt() * (Y[0] * Y[0] + Y[1] * Y[1]).sqrt())
        else:        # any increment with positive cross product: theta < pi
            nobt += 1
        if u[0] == 'm' and v[0] == 'm' and u[1] == v[1]:
            b = u[1]; kx, ky, kp = pidx[b]
            tx, ty, co, si, hxy, hp, _ = bodyc[b]
            wx = v[2] - u[2]; wy = v[3] - u[3]; wn = (wx * wx + wy * wy).sqrt()
            rx = co * wx - si * wy; ry = si * wx + co * wy
            axb = u[2] * v[3] - u[3] * v[2]
            tB = (tx, ty, hxy); RwB = (rx, ry, wn * hp)
            F += (axb + tx * ry - ty * rx) / 2
            c1, r1 = crs(tB, RwB)
            if not (axb + c1 - r1 > 0): ok = False; break
            g[kx] += ry / 2; g[ky] -= rx / 2
            if kp >= 0:
                g[kp] += (tx * rx + ty * ry) / 2
                hadd(kx, kp, rx / 2, wn * hp / 2); hadd(ky, kp, ry / 2, wn * hp / 2)
                hadd(kp, kp, -c1 / 2, r1 / 2)
        else:
            F += cc / 2
            c1, r1 = crs(X, Y)
            if not (c1 - r1 > 0): ok = False; break
            if u[0] == 'm':
                ks = pidx[u[1]]
                for t, Dt in enumerate(u[5]):
                    g[ks[t]] += (Dt[0] * Y[1] - Dt[1] * Y[0]) / 2
            if v[0] == 'm':
                ks = pidx[v[1]]
                for t, Dt in enumerate(v[5]):
                    g[ks[t]] += (X[0] * Dt[1] - X[1] * Dt[0]) / 2
            if u[0] == 'm' and u[6] is not None:
                c2, r2 = crs(u[6], Y); k = pidx[u[1]][2]; hadd(k, k, c2 / 2, r2 / 2)
            if v[0] == 'm' and v[6] is not None:
                c2, r2 = crs(X, v[6]); k = pidx[v[1]][2]; hadd(k, k, c2 / 2, r2 / 2)
            if u[0] == 'm' and v[0] == 'm':
                ku = pidx[u[1]]; kv = pidx[v[1]]
                for s, Ds in enumerate(u[5]):
                    for t, Dt in enumerate(v[5]):
                        c2, r2 = crs(Ds, Dt); hadd(ku[s], kv[t], c2 / 2, r2 / 2)
    if not ok: return (None, None, None, None, False, None)
    F += G['run_area_step'] * runs
    S = S / 4 + arb(fmpq(nobt, 2)) + arb(fmpq(runs, MD))
    if not (S < 2): ok = False
    return (F, g, Hc, Hr, ok, S)

def check_leaf(buf, pos, il):
    NP = G['NP']; pidx = G['pidx']
    cs, hs = box_of(il)
    ca = [arb_of_frac(x) for x in cs]; ha = [arb_of_frac(x) for x in hs]
    bodyc = []
    for b in range(len(G['bodies'])):
        kx, ky, kp = pidx[b]
        hxy = (ha[kx] * ha[kx] + ha[ky] * ha[ky]).sqrt()
        if kp >= 0: co = ca[kp].cos(); si = ca[kp].sin(); hp = ha[kp]
        else: co = arb(1); si = arb(0); hp = arb(0)
        bodyc.append((ca[kx], ca[ky], co, si, hxy, hp, kp))
    wits, _ = parse_payload(buf, pos)
    lamsum = Fraction(0)
    Fl = arb(0); gl = [arb(0)] * NP
    Hcl = [[arb(0)] * NP for _ in range(NP)]; Hrl = [[arb(0)] * NP for _ in range(NP)]
    if len(wits) == 0: return (False, 'no witness', None)
    for lam, items in wits:
        if not (lam >= 0.0) or lam != lam: return (False, 'bad lambda', None)
        lamsum += Fraction(lam)
        res = witness_taylor(items, bodyc, NP)
        if res is None: return (False, 'malformed witness', None)
        F, g, Hc, Hr, ok, S = res
        if not ok: return (False, 'star/angle check failed', None)
        la = arb(lam)
        Fl += la * F
        for k in range(NP):
            gl[k] += la * g[k]
            for l in range(NP):
                Hcl[k][l] += la * Hc[k][l]; Hrl[k][l] += la * Hr[k][l]
    if lamsum > 1: return (False, 'lambda sum > 1', None)
    L = Fl
    for k in range(NP):
        Gk = abs(gl[k]); al = (Hcl[k][k] - Hrl[k][k]) / 2; hk = ha[k]
        if al > 0 and Gk < 2 * al * hk:
            L -= Gk * Gk / (4 * al)
        elif al > 0 and Gk >= 2 * al * hk:
            L += -Gk * hk + al * hk * hk
        else:
            L += -Gk * hk + (al - abs(al)) / 2 * hk * hk
        for l in range(NP):
            if l != k:
                L -= (abs(Hcl[k][l]) + Hrl[k][l]) * hk * ha[l] / 2
    if L > G['tau']: return (True, None, L)
    return (False, 'bound %s not > tau' % L.str(10), L)

def check_excl(il):
    cs, hs = box_of(il); T = G['texcl']
    for b in range(len(G['bodies'])):
        kx, ky, _ = G['pidx'][b]
        mx = max(Fraction(0), abs(cs[kx]) - hs[kx]); my = max(Fraction(0), abs(cs[ky]) - hs[ky])
        if mx * mx + my * my >= T * T: return True
    return False

# ---------------------------------------------------------------- worker plumbing
WBUF = None
def winit(hdr, path):
    global WBUF
    setup(hdr)
    f = open(path, 'rb'); WBUF = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)

def wcheck(chunk):
    out = []; minL = None; nfail = 0; first = None
    for kind, pos, il in chunk:
        if kind == 'E':
            if not check_excl(il):
                nfail += 1; first = first or ('excl', pos, il)
            continue
        ok, why, L = check_leaf(WBUF, pos, il)
        if not ok:
            nfail += 1
            if first is None: first = (why, pos, il)
        else:
            lo = float(L.lower().mid())
            if minL is None or lo < minL: minL = lo
    return (len(chunk), nfail, minL, first)

def walk_tree(buf, NP):
    """returns list of leaves (kind, payload_pos, ((i,l)...)) and end position; raises on malformed tree"""
    if bytes(buf[:8]) != b'C13BCERT': raise ValueError('bad magic')
    pos = 8; leaves = []
    stack = [tuple((0, 0) for _ in range(NP))]
    nodes = 0
    while stack:
        il = stack.pop(); nodes += 1
        if pos >= len(buf): raise ValueError('truncated tree')
        t = buf[pos]; pos += 1
        if t < NP:
            i, l = il[t]
            lo = il[:t] + ((2 * i, l + 1),) + il[t + 1:]
            hi = il[:t] + ((2 * i + 1, l + 1),) + il[t + 1:]
            stack.append(hi); stack.append(lo)       # low child processed first (preorder)
        elif t == 254:
            leaves.append(('E', pos, il))
        elif t == 255:
            leaves.append(('L', pos, il))
            _, pos = parse_payload(buf, pos)
        else:
            raise ValueError('bad node byte %d at %d' % (t, pos - 1))
    if pos != len(buf): raise ValueError('trailing bytes after tree')
    return leaves, nodes

def main():
    args = sys.argv[1:]
    procs = os.cpu_count() or 1; quiet = False; tau_override = None
    if '--procs' in args: i = args.index('--procs'); procs = int(args[i + 1]); del args[i:i + 2]
    if '--tau-override' in args: i = args.index('--tau-override'); tau_override = args[i + 1]; del args[i:i + 2]
    if '--quiet' in args: quiet = True; args.remove('--quiet')
    hdr = json.load(open(args[0])); path = args[1]
    if tau_override is not None: hdr['tau'] = tau_override
    log = (lambda s: None) if quiet else (lambda s: print(s, flush=True))
    t0 = time.time()
    setup(hdr)
    log("verifier A (Arb ball arithmetic, %d-bit): bodies %s, tau = %s" % (PREC, hdr['bodies'], hdr['tau']))
    okg = check_global(hdr, log)
    f = open(path, 'rb'); buf = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
    try:
        leaves, nodes = walk_tree(buf, G['NP'])
    except ValueError as e:
        print("REJECT: malformed certificate:", e); sys.exit(1)
    nT = sum(1 for x in leaves if x[0] == 'L'); nE = len(leaves) - nT
    log("  tree: %d nodes, %d leaves (%d Taylor, %d excluded); structure complete" % (nodes, len(leaves), nT, nE))
    CH = 200
    chunks = [leaves[i:i + CH] for i in range(0, len(leaves), CH)]
    tot = 0; fails = 0; minL = None; first = None
    with Pool(procs, initializer=winit, initargs=(hdr, path)) as P:
        for k, (n, nf, mL, fi) in enumerate(P.imap_unordered(wcheck, chunks)):
            tot += n; fails += nf
            if mL is not None and (minL is None or mL < minL): minL = mL
            if fi and first is None: first = fi
            if not quiet and (k % max(1, len(chunks) // 20) == 0):
                print("  ... %d/%d leaves checked, failures %d" % (tot, len(leaves), fails), flush=True)
    log("  leaves checked: %d, failures: %d, min certified leaf bound: %s" % (tot, fails, minL))
    if first: log("  first failure: %s" % (first,))
    good = okg and fails == 0 and tot == len(leaves)
    print("VERIFIER A RESULT: %s  (tau = %s, %.1f s)" % ("PASS" if good else "FAIL", hdr['tau'], time.time() - t0))
    sys.exit(0 if good else 1)

if __name__ == '__main__':
    main()
