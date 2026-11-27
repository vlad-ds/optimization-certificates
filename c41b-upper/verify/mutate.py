#!/usr/bin/env python3
"""Build corrupted copies of the certificate for the negative controls (stdlib only).
usage: mutate.py results/cert.json OUTDIR
Writes OUTDIR/<name>/cert.json (+ tree.bin.gz) for each control; the sha256 field is
updated so that the verifiers reach the mathematical checks (except for 'badhash')."""
import sys, os, json, gzip, hashlib, shutil

src, outdir = sys.argv[1], sys.argv[2]
base = os.path.dirname(os.path.abspath(src))
cert = json.load(open(src))
raw = open(os.path.join(base, cert['tree_file']), 'rb').read()
tree = bytearray(gzip.decompress(raw))
D = 2 * len(cert['constraints']) - 1

def write(name, c, t):
    d = os.path.join(outdir, name); os.makedirs(d, exist_ok=True)
    gz = gzip.compress(bytes(t), 6, mtime=0)
    open(os.path.join(d, 'tree.bin.gz'), 'wb').write(gz)
    c = dict(c); c['tree_file'] = 'tree.bin.gz'; c['tree_sha256'] = hashlib.sha256(gz).hexdigest()
    json.dump(c, open(os.path.join(d, 'cert.json'), 'w'), indent=1)
    return d

def subtree_end(t, i):
    need = 1
    while need:
        need += -1 if t[i] == 0 else 1
        i += 1
    return i

# 1. truncated tree (last byte removed)
write('truncated', cert, tree[:-1])
# 2. missing boxes: the first internal node at depth >= 24 is collapsed into a single leaf
stack = [0]; i = 0; target = None
while i < len(tree):
    dep = stack.pop()
    if tree[i] != 0:
        if dep >= 24 and target is None: target = i; break
        stack += [dep + 1, dep + 1]
    i += 1
j = subtree_end(tree, target)
write('collapsed_subtree', cert, tree[:target] + bytes([0]) + tree[j:])
# 3. wrong split coordinate at the root
t3 = bytearray(tree); t3[0] = (t3[0] % D) + 1
write('changed_split', cert, t3)
# 4. flipped turn type of corridor 1 (R -> L), with the domain made consistent with an L corridor
c4 = json.loads(json.dumps(cert))
c4['constraints'][1]['type'] = 'L' if c4['constraints'][1]['type'] == 'R' else 'R'
from fractions import Fraction as F
s1, co1 = F(c4['constraints'][1]['sin']), F(c4['constraints'][1]['cos'])
c4['root_box'][2] = [str(-(s1 + co1)), "1"] if c4['constraints'][1]['type'] == 'L' else ["0", str(1 + s1 + co1)]
write('flipped_turn', c4, tree)
# 5. flipped turn type without touching the domain (side conditions must fail)
c5 = json.loads(json.dumps(cert)); c5['constraints'][1]['type'] = c4['constraints'][1]['type']
write('flipped_turn_domain', c5, tree)
# 6. non-unit direction
c6 = json.loads(json.dumps(cert)); c6['constraints'][0]['cos'] = "81/100"
write('nonunit_angle', c6, tree)
# 7. corrupted hash
d7 = write('badhash', cert, tree)
c7 = json.load(open(os.path.join(d7, 'cert.json'))); c7['tree_sha256'] = '0' * 64
json.dump(c7, open(os.path.join(d7, 'cert.json'), 'w'), indent=1)
print("controls written (" + str(len(os.listdir(outdir))) + " corrupted certificates) | collapsed node at byte", target, "subtree bytes", j - target)
