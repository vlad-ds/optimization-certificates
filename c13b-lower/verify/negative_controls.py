#!/usr/bin/env python3
"""
Negative controls: build tampered copies of a certificate/header and confirm that BOTH
verifiers reject every one of them (non-zero exit status).

usage: negative_controls.py HEADER.json CERT.bin ALT_HEADER.json ALT_CERT.bin WORKDIR OUT.txt PY
  ALT_* is a valid certificate for a smaller body family (used for the 'dropped body' control).
"""
import sys, os, json, struct, subprocess, shutil

hdr_path, cert_path, alt_hdr, alt_cert, work, out_path, PY = sys.argv[1:8]
here = os.path.dirname(os.path.abspath(__file__))
VA = [PY, os.path.join(here, 'verify_arb.py')]
VB = [os.path.join(here, 'verify_mpfr')]
hdr = json.load(open(hdr_path))
NP = 2 + 3 * (len(hdr['bodies']) - 1)
buf = bytearray(open(cert_path, 'rb').read())

def payload_end(pos):
    nw = buf[pos]; pos += 1
    for _ in range(nw):
        pos += 8; n = struct.unpack_from('<H', buf, pos)[0]; pos += 2
        for _ in range(n):
            v = struct.unpack_from('<i', buf, pos)[0]; pos += 4
            if v < 0: pos += 4
    return pos

# structural scan: list of nodes (pos, type, payload_end)
nodes = []; pos = 8; pending = 1
while pending:
    t = buf[pos]; pending -= 1
    if t < NP: nodes.append((pos, 's', pos + 1)); pos += 1; pending += 2
    elif t == 254: nodes.append((pos, 'e', pos + 1)); pos += 1
    else: e = payload_end(pos + 1); nodes.append((pos, 'l', e)); pos = e
assert pos == len(buf)

def first_leaf(pred):
    for (p, t, e) in nodes:
        if t == 'l' and pred(p): return p
    raise RuntimeError('no target leaf')

def items_of(p):
    """returns list of (lam_pos, n_pos, [(item_pos, value, is_run)]) for leaf at p"""
    q = p + 1; nw = buf[q]; q += 1; out = []
    for _ in range(nw):
        lp = q; q += 8; npos = q; n = struct.unpack_from('<H', buf, q)[0]; q += 2; its = []
        for _ in range(n):
            v = struct.unpack_from('<i', buf, q)[0]
            if v >= 0: its.append((q, v, False)); q += 4
            else: its.append((q, v, True)); q += 8
        out.append((lp, npos, its))
    return out

controls = []
def add(name, desc, cert_bytes=None, hdr_obj=None, cert_file=None, hdr_file=None):
    controls.append((name, desc, cert_bytes, hdr_obj, cert_file, hdr_file))

# C1 claimed threshold above the true minimum for this family
h = dict(hdr); h['tau'] = '8366/10000'; add('tau_raised', 'claim tau = 0.8366 (above the numerical minimum 0.83649 of this family)', hdr_obj=h)
# C2 insufficient subdivision: collapse a split node whose children are both leaves into its first child
for i in range(len(nodes) - 2):
    if nodes[i][1] == 's' and nodes[i + 1][1] == 'l' and nodes[i + 2][1] == 'l':
        sp = nodes[i][0]; l1s, _, l1e = nodes[i + 1]; l2s, _, l2e = nodes[i + 2]; break
b = buf[:sp] + buf[l1s:l1e] + buf[l2e:]
add('coarse_box', 'merge two sibling leaf boxes into their parent box (insufficient subdivision)', cert_bytes=b)
# C3 swapped orientation: reverse the vertex order of the first single-witness leaf
p = first_leaf(lambda p: buf[p + 1] == 1)
(lp, npos, its) = items_of(p)[0]
seg_start = its[0][0]; seg_end = its[-1][0] + (8 if its[-1][2] else 4)
chunks = [bytes(buf[q:q + (8 if r else 4)]) for (q, v, r) in its]
b = bytearray(buf); b[seg_start:seg_end] = b''.join(reversed(chunks))
add('reversed_orientation', 'reverse the cyclic order (clockwise polygon) of one witness', cert_bytes=b)
# C4 lambda inflated beyond a convex combination
b = bytearray(buf); struct.pack_into('<d', b, lp, 2.0)
add('lambda_sum_gt_1', 'set a witness weight to 2 (weights no longer sum to <= 1)', cert_bytes=b)
# C5 disc run extended so that it overlaps the next sector
p = first_leaf(lambda p: any(r for (_, _, its) in items_of(p) for (_, _, r) in its))
for (lp2, npos2, its2) in items_of(p):
    for (q, v, r) in its2:
        if r: runpos = q; break
    else: continue
    break
b = bytearray(buf); m = struct.unpack_from('<i', b, runpos + 4)[0]; struct.pack_into('<i', b, runpos + 4, (m + 12000) % 65536)
add('disc_run_overlap', 'lengthen one disc arc of a witness by 12000 grid steps (sectors overlap)', cert_bytes=b)
# C6 domain shrunk: heptagon rotations no longer cover [0, 2pi/7]
h = json.loads(json.dumps(hdr)); h['domain'][-1][1] = '4/5'
add('rotation_domain_short', 'heptagon rotation range [0, 4/5] < 2pi/7 (orientations dropped)', hdr_obj=h)
# C7 exclusion radius too small for the translation lemma
h = json.loads(json.dumps(hdr)); h['texcl'] = '1/8'
add('translation_lemma_broken', 'translation cut-off T = 1/8 (lemma f(d_n(T)) > tau fails)', hdr_obj=h)
# C8 replace a corner of the triangle by a corner of the heptagon in one witness
p = first_leaf(lambda p: buf[p + 1] == 1 and any((not r) and v < 3 for (_, _, its) in items_of(p) for (_, v, r) in its))
(lp3, npos3, its3) = items_of(p)[0]
q = [q for (q, v, r) in its3 if (not r) and v < 3][0]
nb = hdr['KG'] * 3 + hdr['KG'] * 5   # first point of the heptagon block = its corner 0
b = bytearray(buf); struct.pack_into('<i', b, q, nb)
add('wrong_body_point', 'swap a Reuleaux-triangle vertex for a Reuleaux-heptagon vertex in one witness', cert_bytes=b)
# C9 truncated file
add('truncated', 'drop the final 1000 bytes of the certificate', cert_bytes=buf[:-1000])
# C10 a split dimension altered
sp2 = [n for n in nodes if n[1] == 's'][5000][0]
b = bytearray(buf); b[sp2] = (b[sp2] + 3) % NP
add('split_dim_changed', 'change the split coordinate of one internal node', cert_bytes=b)
# C11 dropped body: the triangle+pentagon certificate offered as proof of the heptagon-family threshold
h = json.load(open(alt_hdr)); h['tau'] = hdr['tau']
add('dropped_heptagon', 'certificate for disc+B3+B5 only, claimed at the heptagon-family threshold', hdr_obj=h, cert_file=alt_cert)

os.makedirs(work, exist_ok=True)
lines = []; allok = True
for (name, desc, cb, ho, cf, hf) in controls:
    cpath = cert_path if cb is None and cf is None else (cf if cf else os.path.join(work, name + '.bin'))
    if cb is not None: open(cpath, 'wb').write(cb)
    hpath = hdr_path
    if ho is not None:
        hpath = os.path.join(work, name + '.hdr.json'); json.dump(ho, open(hpath, 'w'))
    ra = subprocess.run(VA + [hpath, cpath, '--quiet'], capture_output=True, text=True)
    rb = subprocess.run(VB + [hpath, cpath, '28'], capture_output=True, text=True)
    lastA = (ra.stdout.strip().splitlines() or ['(no output)'])[-1]
    lastB = (rb.stdout.strip().splitlines() or ['(no output)'])[-1]
    rej = ra.returncode != 0 and rb.returncode != 0
    allok &= rej
    lines.append('%-26s %s\n    A: exit %d | %s\n    B: exit %d | %s\n    => %s' % (
        name, desc, ra.returncode, lastA[:150], rb.returncode, lastB[:150], 'REJECTED by both' if rej else '*** NOT REJECTED ***'))
    print(lines[-1], flush=True)
    if cb is not None: os.remove(cpath)
    if ho is not None: os.remove(hpath)
shutil.rmtree(work, ignore_errors=True)
open(out_path, 'w').write('\n'.join(lines) + '\n\nALL CONTROLS REJECTED BY BOTH VERIFIERS: %s\n' % allok)
print('ALL CONTROLS REJECTED BY BOTH VERIFIERS:', allok)
sys.exit(0 if allok else 1)
