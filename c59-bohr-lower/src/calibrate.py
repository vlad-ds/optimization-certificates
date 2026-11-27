"""Convert the pinned PR 403 certificate to the real-symmetric format by affine averaging."""

import json, zipfile
from fractions import Fraction as F
from pathlib import Path
import numpy as np

with zipfile.ZipFile("src/reference.zip") as archive:
    d = json.loads(archive.read("c59_lower_certificate.json"))
K = 5
N = 21
I = [(k - b, b) for k in range(K + 1) for b in range(k + 1)]
s = [I.index((b, a)) for a, b in I]
U = [I.index((a + 1, b)) for a, b in I if a + b < K]
scale = 2**48


def matrix(data, offset):
    M = np.zeros((N, N))
    for key, (real, imag) in data.items():
        i, j = map(int, key.split(","))
        M[i + offset, j + offset] = float(F(*real))
    return M


def flip(a):
    return a[np.ix_(s, s)]


def rnd(a):
    return np.rint(a * scale).astype(np.int64)


z = matrix(d["Z0_block"], 1)
z = rnd((z + flip(z)) / 2)
p = []
q = []
zs = []
for m in range(3, N):
    a = I[m]
    b = a[::-1]
    v = (matrix(d["Za"][str(a)], 1) + flip(matrix(d["Za"][str(b)], 1))) / 2
    v[m, 0] = 0.5
    zs.append(rnd(v).tolist())
    for key, store in [("P", p), ("Q", q)]:
        mat = (matrix(d[key][f"{a}|0"], 0) + flip(matrix(d[key][f"{b}|1"], 0))) / 2
        mm = rnd(mat)
        mm.flat[:: N + 1] += 16
        store.append(mm.tolist())
z -= np.diag([4096 * (6 - sum(a)) for a in I])
z[0, 0] = 0
B = F(*d["B"]) + F(2 * 4096 * 6, scale)


def expand(m):
    return [m, [flip(np.array(m[s[i] - 3])).tolist() for i in range(3, N)]]


data = dict(
    K=K,
    r="189/625",
    B=str(B),
    scale=scale,
    Z0=z.tolist(),
    Z=zs,
    P=expand(p),
    Q=expand(q),
)
with open("results/calibration.json", "w") as f:
    json.dump(data, f, separators=(",", ":"))
