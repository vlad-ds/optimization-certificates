"""Write cert.json for a tree produced by bnb2.  usage: mkcert.py T tree outdir L:p/q/r ..."""
import sys, json, hashlib, gzip, os
from fractions import Fraction as F
T, tree, outdir = sys.argv[1], sys.argv[2], sys.argv[3]; cons = sys.argv[4:]
raw = open(tree, 'rb').read()
gz = gzip.compress(raw, 9, mtime=0)
os.makedirs(outdir, exist_ok=True)
open(os.path.join(outdir, 'tree.bin.gz'), 'wb').write(gz)
C = []; root = []
for i, cs in enumerate(cons):
    t, v = cs.split(':'); p, q, r = map(int, v.split('/'))
    s, c = F(p, r), F(q, r)
    C.append({"type": t, "cos": str(c), "sin": str(s)})
    hr = (-(s + c), F(1)) if t == 'L' else (F(0), 1 + s + c)
    if i > 0: root.append(("-5", "5"))
    root.append((str(hr[0]), str(hr[1])))
Tq = F(T).limit_denominator(10**6)
cert = {"problem": "C41b (ambidextrous moving sofa) upper bound",
        "T": str(Tq), "T_decimal": float(Tq),
        "constraints": C,
        "parameters": "p[0] = h_0 (corner height of corridor 0, whose corner x is fixed to 0); p[2k-1], p[2k] = x_k, h_k (outer-corner coordinates of corridor k)",
        "root_box": root,
        "tree_file": "tree.bin.gz", "tree_encoding": "preorder bytes: 0 = leaf, d+1 = bisect coordinate d at its midpoint (lower half first)",
        "tree_sha256": hashlib.sha256(gz).hexdigest(),
        "n_nodes": len(raw), "n_leaves": raw.count(0)}
json.dump(cert, open(os.path.join(outdir, 'cert.json'), 'w'), indent=1)
print(json.dumps({k: cert[k] for k in ("T", "n_nodes", "n_leaves")}))
