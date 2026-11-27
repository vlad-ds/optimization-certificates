"""Real, variable-swap invariant robust SDP, in SCS lower-triangular svec format."""

import os

for key in [
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "RAYON_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "BLIS_NUM_THREADS",
    "MKL_NUM_THREADS",
]:
    os.environ[key] = "1"
import argparse, json, sys, time
from pathlib import Path
from fractions import Fraction
import numpy as np
from scipy import sparse
import scs

ap = argparse.ArgumentParser()
ap.add_argument("K", type=int)
ap.add_argument("radius")
ap.add_argument("--iters", type=int, default=5000)
ap.add_argument("--eps", type=float, default=1e-7)
ap.add_argument("--warm", action="store_true")
ap.add_argument("--lift", type=Path)
ap.add_argument("--tag", default="")
ap.add_argument("--tail", choices=("newman", "elementary"), default="elementary")
args = ap.parse_args()
K = args.K
R = Fraction(args.radius)
r = float(R)
out = Path("results")
checkpoint = out / f"warm{K}{args.tag}.npz"
I = [(a, d - a) for d in range(K + 1) for a in range(d, -1, -1)]
N = len(I)
sw = [I.index((b, a)) for a, b in I]
up = [I.index((a + 1, b)) if a + b < K else -1 for a, b in I]
v = {}
row = []
col = []
data = []
rhs = []
cone = []


def variable(key):
    if key not in v:
        v[key] = len(v)
    return v[key]


def z0(p, q):
    if p == 0 or q == 0:
        if p == q:
            return (variable(("B",)), -0.5)
        return (-1, r / 2 if max(p, q) in (1, 2) else 0.0)
    return (
        variable(("0", min(tuple(sorted(t)) for t in [(p, q), (sw[p], sw[q])]))),
        1.0,
    )


def za(m, p, q):
    if p * q == 0:
        return (-1, 0.5 * r ** sum(I[m]) if p == m and q == 0 else 0.0)
    return (variable(("z", min((m, p, q), (sw[m], sw[p], sw[q])))), 1.0)


def pq(typ, m, p, q):
    return (variable((typ, m, min(p, q), max(p, q))), 1.0)


def differential(fn, p, q):
    j, x = fn(p, q)
    yield j, -x
    if up[p] >= 0 and up[q] >= 0:
        yield fn(up[p], up[q])


def addcone(n, entries, m=None):
    cone.append(n)
    for q in range(n):
        for p in range(q, n):
            idx = len(rhs)
            const = 0.0
            scale = 1 if p == q else 2**0.5
            scale *= (r ** (-sum(I[m])) if m is not None else 1.0) * 1.6 ** (
                (sum(I[p % N]) + sum(I[q % N])) / 2
            )
            for j, x in entries(p, q):
                if j < 0:
                    const += x
                else:
                    row.append(idx)
                    col.append(j)
                    data.append(-scale * x)
            rhs.append(scale * const)


def main(p, q):
    yield from differential(z0, p, q)
    for m in range(3, N):
        for typ in "PQ":
            j, x = pq(typ, m, p, q)
            yield j, -x


addcone(N, main)
for m in range(3, N):

    def block(p, q):
        if p < N:
            yield pq("P", m, p, q)
        elif q >= N:
            yield pq("Q", m, p - N, q - N)
        else:
            yield from differential(lambda i, j: za(m, i, j), q, p - N)

    addcone(2 * N, block, m)
A = sparse.csc_matrix((data, (row, col)), shape=(len(rhs), len(v)))
c = np.zeros(len(v))
c[variable(("B",))] = 1
model = scs.SCS(
    dict(A=A, b=np.array(rhs), c=c),
    {"s": cone},
    eps_abs=args.eps,
    eps_rel=args.eps,
    max_iters=args.iters,
    verbose=True,
    acceleration_lookback=10,
)
if args.lift:
    from warmstart import lift

    init = lift(args.lift, I, sw, v, A, np.array(rhs), c, r)
else:
    init = dict(np.load(checkpoint)) if args.warm else {}
sol = model.solve(**init)
np.savez(checkpoint, **{k: sol[k] for k in ["x", "y", "s"]})
x = sol["x"]


def mat(f):
    return np.array([[get(f(i, k)) for k in range(N)] for i in range(N)])


def get(term):
    j, val = term
    return val if j < 0 else x[j] * val


def D(a):
    shifted = np.zeros_like(a)
    t = np.flatnonzero(np.array(up) >= 0)
    u = np.array(up)[t]
    shifted[np.ix_(t, t)] = a[np.ix_(u, u)]
    return shifted - a


scale = 2**48


def rounded(a):
    return np.rint(scale * a).astype(np.int64)


z = mat(z0)
main = D(z)
B = get((variable(("B",)), 1))
Z = []
P = []
Q = []
for m in range(3, N):
    # Store the unweighted Z in the certificate.
    M = rounded(mat(lambda p, q: za(m, p, q)) / r ** sum(I[m]))
    A = r ** sum(I[m]) * D(M / scale)
    Z.append(M.tolist())
    p = rounded(mat(lambda i, j: pq("P", m, i, j)))
    q = rounded(mat(lambda i, j: pq("Q", m, i, j)))
    eig = np.linalg.eigvalsh(np.block([[p / scale, A], [A.T, q / scale]]))[0]
    shift = int(np.ceil(scale * (max(0, -eig) + 2e-12)))
    p.flat[:: N + 1] += shift
    q.flat[:: N + 1] += shift
    main -= (p + q) / scale
    P.append(p.tolist())
    Q.append(q.tolist())
tau = max(0, -np.linalg.eigvalsh(main)[0]) + 5e-12
z -= np.diag([tau * (K + 1 - a - b) for a, b in I])
finalB = Fraction(int(np.ceil(scale * (-2 * z[0, 0]))), scale)
encoded = rounded(z)
encoded[0, :] = 0
encoded[:, 0] = 0


def swap(M):
    return np.array(M)[np.ix_(sw, sw)].tolist()


d = dict(
    K=K,
    r=str(R),
    B=str(finalB),
    scale=scale,
    Z0=encoded.tolist(),
    Z=Z,
    P=[P, [swap(P[sw[m] - 3]) for m in range(3, N)]],
    Q=[Q, [swap(Q[sw[m] - 3]) for m in range(3, N)]],
)
d["tail"] = args.tail
path = out / f"k{K}_{args.radius.replace(chr(47), chr(45))}{args.tag}.json"
with path.open("w") as f:
    json.dump(d, f, separators=(",", ":"))
print(
    "raw",
    B,
    "tau",
    tau,
    "B",
    float(finalB),
    "total",
    float(finalB)
    + sum(
        2 * (n + int(args.tail == "elementary")) ** 0.5 * r**n for n in range(K + 1, 80)
    ),
    "file",
    path,
    flush=True,
)
