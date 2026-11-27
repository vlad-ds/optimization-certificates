"""Joint linearization of the proportion and scenario-dual design problem."""

import os, sys
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from bisect import bisect_right
import numpy as np
import highspy as hs
from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack, eye
from bounded_oracle import oracle


def rows(name):
    return [line.split() for line in Path(name).read_text().splitlines()]


def emit(path, data):
    Path(path).write_text("".join(" ".join(map(str, row)) + "\n" for row in data))


seed_dir=Path(__file__).resolve().parent/"seed"
oldb = [F(v) for _, v in rows(seed_dir/"bounds")]
op = defaultdict(dict)
for j, i, a in rows(seed_dir/"proportions"):
    op[int(j)][int(i)] = F(a)
od = [tuple(map(F, row)) for row in rows(seed_dir/"duals")]
oldcuts = {x for x, *_ in od} | {F(1, 2)}
targets = [F(q) for _, q in rows(seed_dir/"reserves")]
extra = [F(s) for s in "3/16 7/32 7/30 4/15 9/32 7/25 11/40 7/24 5/16 13/40 5/14 3/7 5/12".split()]
targets+= [q for q in [F(k,60) for k in range(5,60)]+[1-F(17,60),1-F(1,8),1-F(3,7)] if q not in targets]
H = oldb[-1]
fine = set()
b = sorted(set(oldb) | fine, reverse=True)
E = len(b)
L = b.index(F(1, 3))
T = len(targets)
cuts = set(b[1:]) | {min(t, 1-t) for t in targets}
sups, seed, vols, div = {}, {}, {}, {}
for j in range(2, E+1):
    if j == E:
        volumes = dict(enumerate(targets, 1))
        starting = op[len(oldb)]
        fills = {i: cap-H*F(94,100) for i, cap in volumes.items()}
        ii = list(volumes)
    else:
        h = b[j-1]
        if h <= oldb[-1]:
            starting = defaultdict(F)
            for i, a in op[len(oldb)].items():
                starting[int(targets[i-1]/h)] += a
        else:
            parent = next(k for k in range(2,len(oldb)) if oldb[k] < h <= oldb[k-1])
            starting = op[parent]
        if j <= L:
            ii = [1,2]
        elif b[j] >= F(1,64):
            ii = list(range(1,int(1/h)+1))
        else:
            ii = sorted(set(starting) | {int(t/h) for t in targets if t>=h})
        volumes = {i:i*h for i in ii}
        fills = {i:F(i) for i in ii}
    cuts.update(min(volumes[i], 1-volumes[i]) for i in starting)
    sups[j], seed[j], vols[j], div[j] = ii, starting, volumes, fills
intervals=[tuple(map(F,row)) for row in rows(seed_dir/"optimization-intervals")]
starts,ends=map(list,zip(*intervals))
M = len(starts)
emit("certificate/bounds", enumerate(b))
emit("certificate/reserves", enumerate(targets, 1))
Path("certificate/bands").write_text("")
cols = [(j, i) for j, ii in sups.items() for i in ii]
N = len(cols)
ci = {ji: n for n, ji in enumerate(cols)}
first = np.array([ci[j, sups[j][0]] for j in sups])
lens = np.diff(np.r_[first, N])
attr = np.array([float(div[j][i]) for j, i in cols])
vlist = [vols[j][i] for j, i in cols]
v = np.array([float(x) for x in vlist])
gaps = np.array([float(1 - x) for x in vlist])
x = np.array(list(map(float, starts)))[:, None]
# C + w*S gives each reservation's charge. Compare rationals before converting.
right=np.array(list(map(float,ends)))[:,None]
C = np.where((v > 0.5) & (gaps >= right), 0, 1).astype(np.int8)
S = np.where(C == 0, 1, np.where((v <= 0.5) & (v <= x), -1, 0)).astype(np.int8)
K = np.array([next((j for j in range(2, E) if b[j] <= low), E) for low in starts])
Z = N + 3 * M
goal = Z
g = np.zeros(Z + 1)
for j in sups:
    den = sum(div[j][i] * a for i, a in seed[j].items())
    for i, a in seed[j].items():
        g[ci[j, i]] = float(a / den)
old_starts = [r[0] for r in od]
for t, low in enumerate(starts):
    old = od[bisect_right(old_starts, low) - 1]
    g[N + 3 * t : N + 3 * t + 3] = list(map(float, old[2:]))
grid = 10**24


# Rounded-up infima are used only during discovery. Replay prices exact rationals.
def scaled(q):
    return -(-q * grid // 1)


families = []
for t, lo in enumerate(starts):
    k = K[t]
    full = [(F(1, 2), 1)]
    gap = []
    for j in range(2, E):
        if j == k and k <= L:
            full.append((lo, E + 2))
            gap.append((b[j], E + 1))
            if lo > b[j]:
                full.append(gap[-1])
        else:
            full.append((b[j], j))
            if b[j]<ends[t]:
                gap.append((b[j], j))
    for off, cap, items in [(0, F(1), full), (1, ends[t], gap)]:
        families.append(
            (
                t,
                off,
                float(cap),
                scaled(cap) - 1,
                [scaled(s) for s, j in items],
                np.array([float(s) for s, j in items]),
                np.array([j for s, j in items], int),
            )
        )


def evaluate(z):
    uvw = z[N:Z].reshape(-1, 3)
    slope = np.add.reduceat(S * z[:N], first, axis=1)
    W = np.zeros((M, E + 3))
    W[:, 2 : E + 1] = (
        np.add.reduceat(C * z[:N], first, axis=1) + slope * uvw[:, 2, None]
    )
    W[:, 1] = uvw[:, 2]
    W[:, E + 1 : E + 3] = uvw[:, :2]
    return W, slope


# A discovery-only relaxation: tiny discrete proxies may act as divisible fluid.
# Its active inequality is represented by a fractional multiplicity in the LP.
liquid = []
old = evaluate(g)[0]
for t,off,cap,limit,sz,frac,ids in families:
    options = np.flatnonzero(frac <= 0.08)
    if not len(options) or starts[t] >= F(1,3):
        liquid.append([])
        continue
    d = max(old[t,E], max(old[t,ids[options]] / frac[options]))
    _, gain = oracle(old[t,ids]-d*frac, sz, grid, limit, 1.564-off-cap*d)
    liquid.append(options if off+cap*d+gain <= 1.5702 else [])
print("fluid families", sum(bool(len(a)) for a in liquid),flush=True)


def price(z):
    W, _ = evaluate(z)
    found = []
    for f,(t, off, cap, limit, sz, frac, ids) in enumerate(families):
        d = W[t,E]
        i = None
        if len(liquid[f]):
            options = liquid[f]
            a = options[np.argmax(W[t,ids[options]] / frac[options])]
            if W[t,ids[a]] > d*frac[a]:
                i = a
                d = W[t,ids[a]] / frac[a]
        pat, gain = oracle(W[t,ids]-d*frac, sz, grid, limit, 1.565-off-cap*d)
        if i is not None:
            rem = cap-sum(frac[k]*n for k,n in pat)
            pat = pat+((int(i), rem/frac[i]),)
        found.append((off+cap*d+gain, f, pat))
    return found


def sides(z):
    out = []
    for t, k in enumerate(K):
        if k > L:
            continue
        ui = N + 3 * t
        vi = ui + 1
        wi = vi + 1
        u, v, w = z[ui : wi + 1]
        h = ci[k, 1]
        B = z[h]
        for val, du, dv, dw, db in [
            (u - v, 1, -1, 0, 0),
            ((1 + B) / 2 - u - w * B, -1, 0, -B, 0.5 - w),
            (
                ((1 + B) * (1 - v) - (1 - B) * u) / 2,
                -(1 - B) / 2,
                -(1 + B) / 2,
                0,
                (1 - v + u) / 2,
            ),
            (
                (1 + B) / 2 - v * B - (1 - B) * (u + (1 - w) / 2),
                -(1 - B),
                -B,
                (1 - B) / 2,
                0.5 - v + u + (1 - w) / 2,
            ),
        ]:
            out.append(({ui: du, vi: dv, wi: dw, h: db}, -val))
    return out


def cut(z, W, slope, f, pat):
    t, off, cap, _, _, frac, ids = families[f]
    ui = N + 3 * t
    wi = ui + 2
    grad = defaultdict(float)
    value = off
    remaining = cap - sum(frac[i] * m for i, m in pat)
    for j, m in [(ids[i], m) for i, m in pat] + [(E, remaining)]:
        value += m * W[t, j]
        if j == 1:
            grad[wi] += m
        elif j > E:
            grad[ui + j - E - 1] += m
        else:
            grad[wi] += m * slope[t, j - 2]
            for a in range(first[j - 2], first[j - 2] + lens[j - 2]):
                grad[a] += m * (C[t, a] + z[wi] * S[t, a])
    grad[goal] = -1
    return grad, -value


def matrix(rr):
    ii = []
    jj = []
    vv = []
    rhs = []
    for h, r in rr:
        for j, v in h.items():
            if v:
                ii.append(len(rhs))
                jj.append(j)
                vv.append(v)
        rhs.append(r)
    return coo_matrix((vv, (ii, jj)), shape=(len(rhs), Z + 1)).tocsr(), np.array(rhs)


eq, _ = matrix([({ci[j, i]: float(div[j][i]) for i in sups[j]}, 0) for j in sups if j!=E])
tiny_grid={H/2,H}|{H*(200+i)/400 for i in range(1,200)}
for q in targets:
    tiny_grid.update(q/i for i in range(1+q//H,1+q//(H/2)))
edgegrid=[F(0)]+sorted(tiny_grid)
fills=np.array([[float(max(q-hi,lo*(q//hi))) for q in targets] for lo,hi in zip(edgegrid,edgegrid[1:])])
tiny_cols=np.array([ci[E,i] for i in sups[E]])
g[tiny_cols]/=np.min(fills@g[tiny_cols])



def save(z):
    p = {}
    for j in sups:
        raw = {
            i: F(round(z[ci[j, i]] * 10**13), 10**13)
            for i in sups[j]
            if round(z[ci[j, i]] * 10**13) > 0
        }
        p[j] = {i: q / sum(raw.values()) for i, q in raw.items()}
    emit(
        "search/output/proportions",
        ((j, i, a) for j, row in p.items() for i, a in row.items()),
    )
    ds = []
    for t, x in enumerate(starts):
        k = K[t]
        u, v, w = [
            max(F(0), min(F(1), F(round(q * 10**12), 10**12)))
            for q in z[N + 3 * t : N + 3 * t + 3]
        ]
        if k <= L:
            d = p[k][2]
            a = 1 - d
            u = max(u, (1 - w * a) / (1 + d), (1 - a - (1 - w) * d) / (2 * d))
            v = max(v, u, 1 - u * d)
            if a:
                v = max(v, (1 - (2 * u + 1 - w) * d) / a)
            assert u <= 1 and v <= 1
        else:
            u = v = 0
        ds.append((x, ends[t], u, v, w))
    emit("search/output/duals", ds)


print("cases", M, "classes", E, "type variables", N, flush=True)
if os.getenv("START_FROM_CHECKPOINT") == "1":
    checkpoint = Path(__file__).resolve().parent / "checkpoint"
    checkpoint_shares = defaultdict(dict)
    for cls, kind, part in rows(checkpoint / "proportions"):
        checkpoint_shares[int(cls)][int(kind)] = F(part)
    g[:N] = 0.
    for j, shares in checkpoint_shares.items():
        divisor = sum(i*a for i,a in shares.items()) if j<E else F(1)
        for i,a in shares.items():
            g[ci[j,i]] = float(a/divisor)
    g[tiny_cols] /= np.min(fills @ g[tiny_cols])
    saved = [tuple(map(F,row)) for row in rows(checkpoint / "duals")]
    left_edges = [r[0] for r in saved]
    for t,x in enumerate(starts):
        du = saved[bisect_right(left_edges,x)-1]
        g[N+3*t:N+3*t+3] = list(map(float,du[2:]))
if Path("work/state.npy").exists():
    g = np.load("work/state.npy")
patterns = set()
rad = 0.07
best = 2
ident = eye(Z, format="csr")
mask = hstack([ident, csr_matrix((Z, 1))], format="csr")
ab = vstack([hstack([mask, -ident]), hstack([-mask, -ident])], format="csr")
eql = hstack([eq, csr_matrix((eq.shape[0], Z))], format="csr")
obj = np.r_[np.zeros(Z), 1.0, 7e-7 * np.maximum(attr, 1), np.full(3*M,3e-8)]
# Local upper changes at the two endpoints in w imply a uniform bound
# at intermediate w. Each local row involves only one class.
trust = []
for j in sups:
    ids = [ci[j, i] for i in sups[j]]
    c0 = C[:, ids]
    c1 = c0 + S[:, ids]
    unique = np.unique(np.vstack([c0, c1]), axis=0)
    for row in unique:
        if any(row):
            trust.append(
                (
                    {h: float(v) for h, v in zip(ids, row) if v},
                    0.008 * (float(b[j]) if j < E else 1.0),
                )
            )
trustA, trustR = matrix(trust)
for iteration in range(int(os.getenv("DESIGN_STEPS", "100"))):
    vals = price(g)
    upper = max(a for a, *_ in vals)
    if upper < best:
        save(g)
        np.save("work/state.npy", g)
        best = upper
    patterns.update((f, p) for a, f, p in vals if a > max(1.566, upper - 0.008))
    W, slope = evaluate(g)
    caprows = []
    for j in sups:
        scale = float(b[j]) if j < E else 1.0
        left, right = first[j-2], first[j-2] + lens[j-2]
        baseline = sum(float(a) for a in seed[j].values())/sum(float(a*div[j][i]) for i,a in seed[j].items())
        if j != E and baseline <= 1.571 * scale:
            grad = {a: 1.0 for a in range(left,right)}
            grad[goal] = -scale
            caprows.append((grad, -sum(g[left:right])))
    scores=fills@g[tiny_cols]
    thin=np.argsort(scores)[:180]
    tf=[({col:-val for col,val in zip(tiny_cols,fills[row])},scores[row]-1.0) for row in thin]
    cons = tf+caprows + sides(g) + [cut(g, W, slope, f, p) for f, p in sorted(patterns)]
    limits = [
        (max(-rad / max(attr[i], 1), -g[i]), rad / max(attr[i], 1)) for i in range(N)
    ]
    for t, k in enumerate(K):
        for j in range(3):
            h = N + 3 * t + j
            limits.append(
                (0, 0)
                if k > L and j < 2
                else (max(-0.024, -g[h]), min(0.024, 1 - g[h]))
            )
    limits += [(max(1.55,upper-.0006), 2)] + [(0, None)] * Z
    model = hs.Highs()
    for key, val in [
        ("output_flag", False),
        ("threads", 1),
        ("primal_feasibility_tolerance", 1e-9),
        ("dual_feasibility_tolerance", 1e-9),
    ]:
        model.setOptionValue(key, val)
    low = np.array([a for a, b0 in limits])
    high = np.array([np.inf if b0 is None else b0 for a, b0 in limits])
    model.addCols(len(low), obj, low, high, 0, [], [], [])

    def add(A, lb, ub):
        A = A.tocsr()
        model.addRows(A.shape[0], lb, ub, len(A.data), A.indptr, A.indices, A.data)

    add(eql, np.zeros(eq.shape[0]), np.zeros(eq.shape[0]))
    add(ab, np.full(ab.shape[0], -np.inf), np.zeros(ab.shape[0]))
    add(
        hstack([trustA, csr_matrix((trustA.shape[0], Z))]),
        np.full(len(trustR), -np.inf),
        trustR,
    )
    pos = 0
    for inner in range(35):
        A, rhs = matrix(cons[pos:])
        pos = len(cons)
        add(hstack([A, csr_matrix((A.shape[0], Z))]), np.full(A.shape[0], -np.inf), rhs)
        model.run()
        if model.getModelStatus() != hs.HighsModelStatus.kOptimal:
            print(model.modelStatusToString(model.getModelStatus()), flush=True)
            sys.exit(1)
        step = np.array(model.getSolution().col_value)
        trial = g + step[: Z + 1]
        trial[goal] = step[goal]
        cand = price(trial)
        nxt = max(a for a, *_ in cand)
        short=fills@trial[tiny_cols]
        shortrows=[row for row in np.argsort(short)[:12] if short[row]<1-1e-8 and row not in thin]
        if shortrows:
            thin=np.r_[thin,shortrows]
            cons.extend(({col:-val for col,val in zip(tiny_cols,fills[row])},scores[row]-1.) for row in shortrows)
        new = {(f, p) for a, f, p in cand if a > trial[goal] + 1e-8} - patterns
        if inner % 4 == 0:
            print(iteration, inner, nxt, trial[goal], len(new), flush=True)
        if inner%3==0 and nxt<best:
            save(trial)
            np.save("work/state.npy",trial)
            best=nxt
        if (not new and not shortrows) or (not shortrows and inner>=3 and nxt<upper-.000005 and nxt<trial[goal]+.00005):
            break
        patterns.update(new)
        cons.extend(cut(g, W, slope, f, p) for f, p in sorted(new))
    print(
        iteration,
        upper,
        "trial",
        nxt,
        "lp",
        trial[goal],
        "cuts",
        len(patterns),
        "inner",
        inner,
        flush=True,
    )
    if nxt < upper - 1e-11:
        g = trial
    else:
        for power in range(1, 8):
            probe = g + (trial - g) * (0.5**power)
            if max(a for a, *_ in price(probe)) < upper - 1e-11:
                g = probe
                break
        else:
            rad *= 0.35
    if rad < 1e-7 or (iteration > 3 and abs(nxt - upper) < 3e-10):
        break
