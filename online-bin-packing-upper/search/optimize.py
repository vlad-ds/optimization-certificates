"""Sequential LP on packing proportions and duals; all outputs are independently repriced."""

import sys, math, os
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, csr_matrix, hstack, vstack

sys.path.insert(0, "verify")
from exact import read, model, ONE, HALF, THIRD, RESERVES

b, p, edges, usable = model(
    "certificate/bounds", "search/seed/proportions", "search/seed/method-bands"
)
rows = [tuple(map(F, row)) for row in read("search/seed/duals")]
end = len(b)
large = b.index(THIRD)
# Obtain the integer-grid pricing routine without executing an optimization.
from oracle import oracle
from tiers import strata

tiers = strata(p[end], [F(r[0]) for r in read("certificate/bands")] + [b[-1]])
allcuts = {v for row in rows for v in row[:2]}
cols = {}
for j in range(2, end):
    if j <= large:
        types = [1, 2]
    else:
        types = sorted(
            set(p[j])
            | {
                i
                for i in range(1, int(1 / b[j - 1]) + 1)
                if min(i * b[j - 1], 1 - i * b[j - 1]) in allcuts
            }
        )
    for i in types:
        cols[j, i] = len(cols)
tinycol = len(cols)
nc = tinycol + 1
nv = nc + 3 * len(rows) + 1
goal = nv - 1
base = np.zeros(nv)
base[tinycol] = float(p[end][1])
for (j, i), h in cols.items():
    base[h] = float(p[j].get(i, 0) / sum(t * q for t, q in p[j].items()))
for z, (_, __, u, v, w) in enumerate(rows):
    base[nc + 3 * z : nc + 3 * z + 3] = [float(u), float(v), float(w)]
support = defaultdict(list)
for (j, i), h in cols.items():
    support[j].append((i, h))


def required(vol, x):
    if vol > HALF:
        return (1, 0) if vol >= 1 - x else (0, 1)
    return (1, -1) if vol <= x else (1, 0)


# One alpha for all tiny pools. Prefix minima are piecewise affine.
edges_tiny = [F(r[0]) for r in read("certificate/bands")] + [b[-1]]
layerpairs = {}
pairs = []
for lo, hi in zip([F(0)] + edges_tiny, edges_tiny):
    pair = tuple(
        float(T - hi if hi <= F(1, 100) else lo * (T // hi)) for T in RESERVES.values()
    )
    pairs.append(pair)
    if hi <= F(1, 100):
        layerpairs[lo] = pairs.copy()
layerpairs[F(1, 100)] = pairs.copy()
# Keep only undominated guaranteed load vectors.
for floor, values in layerpairs.items():
    layerpairs[floor] = [
        v
        for v in values
        if not any(w != v and w[0] <= v[0] and w[1] <= v[1] for w in values)
    ]


class Family:
    def __init__(self, case, typ, items, cap, tiny_floor, fill):
        self.gap = typ
        self.case = case
        self.items = items
        self.floor = tiny_floor
        self.grid = math.lcm(
            cap.denominator, tiny_floor.denominator, *(s.denominator for s, k in items)
        )
        self.sizes = [int(s * self.grid) for s, k in items]
        self.cap = int((cap - tiny_floor) * self.grid) - 1
        self.frac = np.array([float(s) for s, k in items])
        self.ids = np.array([k for s, k in items], int)
        self.capacity = float(cap)
        self.cuts = set()

    def density(self, z):
        theta = z[tinycol]
        w = z[self.case.w]
        r0, s0 = self.case.charge[0]
        r1, s1 = self.case.charge[1]
        n0 = r0 + s0 * w
        n1 = r1 + s1 * w
        N = theta * n0 + (1 - theta) * n1
        load1, load2 = min(
            layerpairs[self.floor], key=lambda ab: theta * ab[0] + (1 - theta) * ab[1]
        )
        B = theta * load1 + (1 - theta) * load2
        return (
            N / B,
            (theta * s0 + (1 - theta) * s1) / B,
            ((n0 - n1) * B - N * (load1 - load2)) / (B * B),
        )

    def price(self, z, W, sand):
        sand = self.density(z)[0]
        pat, gain = oracle(
            W[self.ids] - self.frac * sand,
            self.sizes,
            self.grid,
            self.cap,
            1.56 - self.capacity * sand - self.gap,
        )
        return gain + self.capacity * sand + self.gap, tuple(sorted(pat))

    def cut(self, pat, base, W, rho, sigma):
        c = self.case
        u, v, w = base[c.u : c.w + 1]
        grad = defaultdict(float)
        room = self.capacity
        value = self.gap
        for k, m in pat:
            j = self.ids[k]
            room -= m * self.frac[k]
            value += m * W[j]
            if j == end + 1:
                grad[c.u] += m
            elif j == end + 2:
                grad[c.v] += m
            elif j == 1:
                grad[c.w] += m
            else:
                grad[c.w] += m * sigma[j]
                for h, a, d in c.terms[j]:
                    grad[h] += m * (a + d * w)
        rho, deriv_w, deriv_theta = self.density(base)
        value += room * rho
        grad[c.w] += room * deriv_w
        grad[tinycol] += room * deriv_theta
        grad[goal] = -1
        return grad, -value


class Case:
    def __init__(self, z, row):
        x, y, *_ = row
        self.u = nc + 3 * z
        self.v = self.u + 1
        self.w = self.v + 1
        self.k = next((j for j in range(2, end) if b[j] <= x), end)
        self.terms = defaultdict(list)
        self.s0 = self.ds = 0
        rr = []
        cc = []
        a = []
        d = []
        for (j, i), h in cols.items():
            coeff, slope = required(i * b[j - 1], x)
            self.terms[j].append((h, coeff, slope))
            rr.append(j)
            cc.append(h)
            a.append(coeff)
            d.append(slope)
        from scipy.sparse import csr_matrix

        self.A = csr_matrix((a, (rr, cc)), shape=(end + 3, nc))
        self.D = csr_matrix((d, (rr, cc)), shape=(end + 3, nc))
        self.charge = [required(RESERVES[i], x) for i in (1, 2)]
        for i, q in p[end].items():
            a, d = required(RESERVES[i], x)
            self.s0 += float(q * a / usable)
            self.ds += float(q * d / usable)
        full = [(HALF, 1)]
        gap = []
        for j in range(2, end):
            if self.k == j and j <= large:
                full.append((x, end + 2))
                if x > b[j]:
                    full.append((b[j], end + 1))
                gap.append((b[j], end + 1))
            else:
                full.append((b[j], j))
                if j >= self.k:
                    gap.append((b[j], j))
        self.fams = [
            Family(self, typ, items, cap, lo, fill)
            for typ, items, cap in [(0, full, ONE), (1, gap, y)]
            for lo, fill in tiers
            if lo < cap
        ]

    def eval(self, z):
        u, v, w = z[self.u : self.w + 1]
        sigma = self.D @ z[:nc]
        W = self.A @ z[:nc] + w * sigma
        W[1] = w
        W[end + 1] = u
        W[end + 2] = v
        return W, self.s0 + self.ds * w, sigma

    def invariants(self, z):
        k = self.k
        if k > large:
            return []
        u, v, w = z[self.u : self.w + 1]
        # At unit item rate there are B singletons and (1-B)/2 pairs.
        h = cols.get((k, 1))
        B = z[h] if h is not None else 0
        out = []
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
            grad = {self.u: du, self.v: dv, self.w: dw}
            if h is not None:
                grad[h] = db
            out.append((grad, -val))
        return out


def matrix(constr):
    rr = []
    cc = []
    vs = []
    r = []
    for h, rhs in constr:
        for k, v in h.items():
            if v:
                rr.append(len(r))
                cc.append(k)
                vs.append(v)
        r.append(rhs)
    return coo_matrix((vs, (rr, cc)), shape=(len(r), nv)).tocsr(), np.array(r)


cases = [Case(z, row) for z, row in enumerate(rows)]
eq, eqrhs = matrix([({h: i for i, h in support[j]}, 0) for j in range(2, end)])


def price_all(z, add):
    upper = 0
    n = 0
    for c in cases:
        W, rho, sigma = c.eval(z)
        for f in c.fams:
            val, pat = f.price(z, W, rho)
            upper = max(upper, val)
            if add and (val > z[goal] + 1e-10 or not f.cuts) and pat not in f.cuts:
                f.cuts.add(pat)
                n += 1
    return upper, n


def write(z):
    def q(x):
        return F(round(x * 10**12), 10**12)

    new = {j: {} for j in range(2, end)}
    for j, supp in support.items():
        masses = {i: q(z[h]) for i, h in supp if q(z[h]) > 0}
        total = sum(masses.values())
        new[j] = {i: m / total for i, m in masses.items()}
    new[end] = {1: q(z[tinycol]), 2: 1 - q(z[tinycol])}
    Path("search/output/proportions").write_text(
        "".join(f"{j} {i} {v}\n" for j, row in new.items() for i, v in row.items())
    )
    lines = []
    for (x, y, *_), c in zip(rows, cases):
        u, v, w = (max(F(0), min(F(1), q(t))) for t in z[c.u : c.w + 1])
        if c.k <= large:
            d = new[c.k][2]
            a = 1 - d
            u = max(u, (1 - w * a) / (1 + d))
            # Ensure an admissible v <= 1 when the matched-pair constraint binds.
            u = max(u, (1 - a - (1 - w) * d) / (2 * d))
            v = max(v, u, 1 - u * d)
            if a:
                v = max(v, (1 - (2 * u + 1 - w) * d) / a)
            assert u <= 1 and v <= 1
        else:
            u = v = 0
        lines.append(f"{x} {y} {u} {v} {w}\n")
    Path("search/output/duals").write_text("".join(lines))


rad = 0.03
best = 2.0
for step in range(25):
    upper, n = price_all(base, True)
    base[goal] = upper
    if upper < best:
        best = upper
        write(base)
    constr = []
    for c in cases:
        W, rho, sigma = c.eval(base)
        constr.extend(c.invariants(base))
        for f in c.fams:
            for pat in f.cuts:
                constr.append(f.cut(pat, base, W, rho, sigma))
    A, rhs = matrix(constr)
    limits = [(max(-rad, -base[h]), rad) for h in range(nc)]
    for c in cases:
        for h in (c.u, c.v, c.w):
            if h != c.w and c.k > large:
                limits.append((0, 0))
            else:
                limits.append((max(-0.06, -base[h]), min(0.06, 1 - base[h])))
    limits[tinycol] = (
        max(-0.02, -base[tinycol] + 0.001),
        min(0.02, 1 - base[tinycol] - 0.001),
    )
    limits.append((0, 2))
    obj = np.zeros(nv)
    obj[-1] = 1
    ident = eye(nv - 1, format="csr")
    mask = hstack([ident, csr_matrix((nv - 1, 1))], format="csr")
    absrows = vstack([hstack([mask, -ident]), hstack([-mask, -ident])], format="csr")
    obje = np.r_[obj, np.r_[np.full(nc, 8e-7), np.full(nv - nc - 1, 1e-7)]]
    eql = hstack([eq, csr_matrix((eq.shape[0], nv - 1))], format="csr")
    # Proximal bounds keep the bilinear remainder small. The separation loop
    # retains each observed pattern and relinearizes at the accepted point.
    for inner in range(100):
        A, rhs = matrix(constr)
        ine = vstack(
            [hstack([A, csr_matrix((A.shape[0], nv - 1))]), absrows], format="csr"
        )
        s = linprog(
            obje,
            A_ub=ine,
            b_ub=np.r_[rhs, np.zeros(2 * (nv - 1))],
            A_eq=eql,
            b_eq=eqrhs,
            bounds=limits + [(0, None)] * (nv - 1),
            method="highs",
            options={
                "threads": 1,
                "primal_feasibility_tolerance": 1e-10,
                "dual_feasibility_tolerance": 1e-10,
            },
        )
        if not s.success:
            print(s.message, flush=True)
            break
        z = base + s.x[:nv]
        z[goal] = s.x[goal]
        candidate = 0
        added = 0
        for c in cases:
            W, rho, sig = c.eval(z)
            for f in c.fams:
                val, pat = f.price(z, W, rho)
                candidate = max(candidate, val)
                if val > z[goal] + 1e-9 and pat not in f.cuts:
                    f.cuts.add(pat)
                    constr.append(f.cut(pat, base, *c.eval(base)))
                    added += 1
        if not added:
            break
    if not s.success:
        break
    if abs(candidate - upper) < 1e-12 and step > 3:
        break
    print(
        step,
        inner,
        "base",
        upper,
        "next",
        candidate,
        "lp",
        z[-1],
        "rad",
        rad,
        flush=True,
    )
    if candidate > upper + 1e-10:
        accepted = False
        for ls in range(1, 9):
            trial = base + (z - base) * (0.5**ls)
            v, _ = price_all(trial, False)
            if v < upper - 1e-11:
                base = trial
                accepted = True
                break
        if not accepted:
            rad *= 0.6
    else:
        base = z
    if rad < 1e-8:
        break
