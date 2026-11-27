#!/usr/bin/env python3
"""Calibration and sanity checks for the C41b upper bound (see PROOF.md §7).

1. Pat2026 one-angle relaxation (45 deg in each turn):
   (a) an explicit configuration has area 2*sqrt(2)-1 (40-digit mpmath arithmetic);
   (b) random-restart maximisation (C engine) finds 1.82842712..., matching 2*sqrt(2)-1;
   (c) the branch-and-bound engine certifies (in floating point) the 45-deg relaxation at T = 1.8285.
2. Our 4-corridor relaxation: an explicit configuration with area 1.73172..., computed
   exactly in rational arithmetic, so the certified 1.732 is within 3e-4 of this
   relaxation's supremum.
3. A 6-corridor configuration (three angles per turn inside the window) with exact area 1.7219...
4. Romik's ambidextrous sofa constant (closed form) = 1.6449552184... < 1.732.
Exit code 0 iff every check passes.
"""
import os, sys, subprocess
from fractions import Fraction as Fr
from mpmath import mp, mpf, sqrt, cbrt, atan

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ok = True

def check(cond, msg):
    global ok
    print(("PASS  " if cond else "FAIL  ") + msg)
    ok = ok and cond

# ---------- generic polygon kernel (works for mpf and Fraction) ----------
def clip(poly, nx, ny, c):
    out = []; n = len(poly)
    for i in range(n):
        P = poly[i]; Q = poly[(i + 1) % n]
        dp = nx * P[0] + ny * P[1] - c; dq = nx * Q[0] + ny * Q[1] - c
        if dp <= 0: out.append(P)
        if (dp < 0 < dq) or (dq < 0 < dp):
            t = dp / (dp - dq); out.append((P[0] + t * (Q[0] - P[0]), P[1] + t * (Q[1] - P[1])))
    return out

def area(poly):
    s = 0
    for i in range(len(poly)):
        x1, y1 = poly[i]; x2, y2 = poly[(i + 1) % len(poly)]
        s += x1 * y2 - x2 * y1
    return s / 2

def region_area(cons, corners, one, zero, big):
    """cons: list of (type, c, s); corners: list of (x, h). Area of H ∩ ⋂ corridors."""
    K = [(-big, zero), (big, zero), (big, one), (-big, one)]
    quads = []
    for (t, c, s), (x, h) in zip(cons, corners):
        A = c * x - s * h; B = s * x + c * h
        if t == 'L':
            K = clip(K, c, -s, A); K = clip(K, -s, -c, -B)
            quads.append(((c, -s, A - one), (-s, -c, -(B + one))))   # {n1.q < A-1} ∩ {n2.q > B+1}
        else:
            K = clip(K, -c, s, -A); K = clip(K, s, c, B)
            quads.append(((-c, s, -(A + one)), (s, c, B - one)))     # {n1.q > A+1} ∩ {n2.q < B-1}
        if len(K) < 3: return zero
    cur = [K]
    for (a1, b1, c1), (a2, b2, c2) in quads:
        nxt = []
        for R in cur:
            P1 = clip(R, -a1, -b1, -c1)
            if len(P1) >= 3 and area(P1) > 0: nxt.append(P1)
            P2 = clip(clip(R, a1, b1, c1), -a2, -b2, -c2)
            if len(P2) >= 3 and area(P2) > 0: nxt.append(P2)
        cur = nxt
    return sum((area(R) for R in cur), zero)

# ---------- 1(a) explicit 45-degree configuration ----------
mp.dps = 40
r = sqrt(2) / 2
cons45 = [('L', r, r), ('R', r, r)]
a45 = region_area(cons45, [(mpf(0), mpf(1) / 2 - sqrt(2)), (mpf(0), mpf(1) / 2 + sqrt(2))], mpf(1), mpf(0), mpf(1000))
print(f"      45-deg explicit configuration: area = {mp.nstr(a45, 30)}")
print(f"                          2*sqrt(2)-1 = {mp.nstr(2 * sqrt(2) - 1, 30)}")
check(abs(a45 - (2 * sqrt(2) - 1)) < mpf(10) ** -35, "1(a) explicit 45-deg configuration attains 2*sqrt(2)-1 (Pat2026 is sharp for this relaxation)")

# ---------- 1(b),(c) engine runs ----------
src = os.path.join(ROOT, "src")
for prog in ("bnb2", "rsearch"):
    if not os.path.exists(os.path.join(src, prog)):
        subprocess.run(["cc", "-O2", "-o", os.path.join(src, prog), os.path.join(src, prog + ".c"), "-lm"], check=True)
spec = os.path.join(HERE, "spec45.txt")
out = subprocess.run([os.path.join(src, "rsearch"), spec, "1500", "1"], capture_output=True, text=True).stdout.strip().splitlines()
best = float(out[-1].split()[1])
print(f"      45-deg random-restart maximum: {best:.10f}")
check(abs(best - float(2 * sqrt(2) - 1)) < 1e-7, "1(b) numerical maximum of the 45-deg relaxation = 2*sqrt(2)-1 to 1e-7")
res = subprocess.run([os.path.join(src, "bnb2"), spec, os.devnull], capture_output=True, text=True)
print("      " + res.stdout.strip())
check(res.returncode == 0 and "fails 0" in res.stdout, "1(c) branch-and-bound closes the 45-deg relaxation at T = 1.8285")

# ---------- 2. near-optimal configuration of our relaxation (exact rationals) ----------
F5 = Fr
cons4 = [('L', F5(4, 5), F5(3, 5)), ('R', F5(3, 5), F5(4, 5)), ('L', F5(3, 5), F5(4, 5)), ('R', F5(4, 5), F5(3, 5))]
corners4 = [(Fr(0), Fr("-0.82958")), (Fr(0), Fr("1.82958")), (Fr("-0.58779"), Fr("-0.82958")), (Fr("-0.58779"), Fr("1.82958"))]
a4 = region_area(cons4, corners4, Fr(1), Fr(0), Fr(1000))
print(f"      4-corridor explicit configuration: area = {a4} = {float(a4):.10f}")
check(Fr(17317, 10000) < a4 < Fr(433, 250), "2. the relaxation's supremum is in (1.7317, 1.732): the certified bound is within 3e-4 of optimal for this relaxation")

# ---------- 3. six corridors (three angles per turn inside the window) ----------
cons6 = cons4 + [('L', F5(21, 29), F5(20, 29)), ('R', F5(20, 29), F5(21, 29))]
z = ["0.0313", "-0.8217", "0.0313", "1.8217", "-0.5466", "-0.8219", "-0.5466", "1.8219", "-0.2071", "-0.8516", "-0.2071", "1.8516"]
z = [Fr(v) for v in z]
corners6 = [(z[2 * i] - z[0], z[2 * i + 1]) for i in range(6)]
a6 = region_area(cons6, corners6, Fr(1), Fr(0), Fr(1000))
print(f"      6-corridor configuration found by search: area = {float(a6):.10f}")
check(a6 > Fr(172, 100), "3. a third angle per turn (inside the window) still allows area > 1.72")

# ---------- 4. Romik ----------
mp.dps = 30
romik = cbrt(3 + 2 * sqrt(2)) + cbrt(3 - 2 * sqrt(2)) - 1 + atan((cbrt(sqrt(2) + 1) - cbrt(sqrt(2) - 1)) / 2)
print(f"      Romik's ambidextrous sofa area (closed form) = {mp.nstr(romik, 20)}")
check(abs(romik - mpf("1.64495521")) < 1e-8 and romik < mpf(433) / 250, "4. Romik's constant 1.64495521... is below the new bound 1.732")

print("CALIBRATION:", "ALL PASS" if ok else "FAILURES")
sys.exit(0 if ok else 1)
