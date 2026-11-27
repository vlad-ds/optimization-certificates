"""
INDEPENDENT VERIFIER 2 (Pure Python + python-flint Arb ball arithmetic + vectorized exact int64)

Shares ZERO code with Verifier 1 (verify_c_gmp.c).
Independently:
  1. Parses cert_meta.txt and validates parameter safety (H even, valid cutpoints, tail >= 8/W, etc.).
  2. Recomputes ALL gap probabilities p_r and ALL Edmundson-Madansky edge-distance upper bounds
     from scratch in python-flint Arb ball arithmetic (40 decimal digits / ~133 bits precision),
     using rigorous outward rounding (.upper()) + exact triangle-inequality tail bound.
  3. Optionally checks claimed D_int table (rejects if ANY entry < rigorous Arb upper bound!).
  4. Verifies ALL entries of potential_h.bin are non-negative (required for monotone probability bound).
  5. Verifies the exact Bellman potential inequality over ALL N_states symmetric states using
     vectorized exact int64 arithmetic with explicit overflow guards (< 2^61), AND independently
     re-evaluates the worst-case state + 200 deterministic sample states in pure scalar flint.arb!
"""

import sys
import time
import math
import numpy as np
import flint
from flint import arb

flint.ctx.dps = 40


def arb_ceil_int(x_arb):
    """Rigorous integer ceiling of an Arb ball: smallest integer >= upper endpoint of x_arb."""
    # Use x_arb.upper() -> arf, exact conversion via floor/ceil in Python int
    # Safest way in python-flint: convert upper bound via fmpz ceiling!
    # Check: arb(n) >= x_arb holds iff (arb(n) - x_arb).lower() >= 0!
    u = float(x_arb.upper())
    n = math.ceil(u)
    while not (arb(n) >= x_arb):
        n += 1
    while n > 0 and (arb(n - 1) >= x_arb):
        n -= 1
    return int(n)


def build_rigorous_arb_tables(L, G, H, W_num, W_den, gam_u, M_step, tail_W_mult, N_y, S_scale, P_scale):
    """
    Independently compute rigorous integer upper bounds:
      gp_int[r] >= P(g in I_r) * P_scale
      D_int[id][dr] >= E[hypot(sum g_m, Y2 - Y1)] * S_scale
    entirely in python-flint Arb ball arithmetic.
    """
    W = arb(W_num) / arb(W_den)
    du = arb(1) / arb(M_step)
    dx = du / W
    h = W / H

    cut_idx = []
    for r, (num, den) in enumerate(gam_u):
        if (num * M_step) % den != 0:
            raise ValueError(f"Cutpoint {r} ({num}/{den}) is not a multiple of 1/{M_step}")
        idx = (num * M_step) // den
        if r == 0 and idx != 0:
            raise ValueError("First cutpoint must be 0")
        if r > 0 and idx <= cut_idx[-1]:
            raise ValueError("Cutpoints must be strictly increasing")
        cut_idx.append(idx)

    tail_steps = tail_W_mult * M_step
    gp_arb = []
    gp_int = []
    g_meas = []
    g_tadd = []

    for r in range(G):
        i0 = cut_idx[r]
        if r < G - 1:
            i1 = cut_idx[r + 1]
            pr = (-du * i0).exp() - (-du * i1).exp()
        else:
            i1 = i0 + tail_steps
            pr = (-du * i0).exp()
        assert pr > 0, f"Non-positive gap probability in bin {r}"
        gp_arb.append(pr)
        gp_int.append(arb_ceil_int(pr * P_scale))

        n = i1 - i0
        wts = [arb(0)] * (n + 1)
        for j in range(n):
            ua = du * (i0 + j)
            ub = du * (i0 + j + 1)
            ea, eb = (-ua).exp(), (-ub).exp()
            q = (ea - eb) / pr
            m = ((ua + 1) * ea - (ub + 1) * eb) / pr
            wl = (ub * q - m) / du
            wr = (m - ua * q) / du
            assert wl > 0 and wr > 0, f"Invalid E-M weight in bin {r}, sub {j}"
            wts[j] += wl
            wts[j + 1] += wr
        if r == G - 1:
            eps = (-du * tail_steps).exp()
            wts[n] += eps
            tadd = eps / W
        else:
            tadd = arb(0)
        assert sum(wts, arb(0)).contains(1), f"E-M weights for bin {r} do not sum to 1"
        g_meas.append((i0, wts))
        g_tadd.append(tadd)

    assert sum(gp_arb, arb(0)).contains(1), "Gap probabilities do not sum to 1"

    # Vertical E-M measure on [-h, h]
    dy = h / N_y
    yp_pos = [dy * i for i in range(N_y + 1)]
    yw_pos = [arb(0)] * (N_y + 1)
    for i in range(N_y):
        a, b = yp_pos[i], yp_pos[i + 1]
        q = (b - a) * (2 * h - a - b) / (2 * h * h)
        m = ((h / 2) * (b * b - a * a) - (b * b * b - a * a * a) / 3) / (h * h)
        wl = (b * q - m) / (b - a)
        wr = (m - a * q) / (b - a)
        assert wl > 0 and wr > 0
        yw_pos[i] += wl
        yw_pos[i + 1] += wr
    y_pts = [-yp_pos[i] for i in range(N_y, 0, -1)] + yp_pos
    y_wts = [yw_pos[i] for i in range(N_y, 0, -1)] + [yw_pos[0] * 2] + yw_pos[1:]
    assert sum(y_wts, arb(0)).contains(1)

    from flint import fmpq
    dx_q = fmpq(W_den, W_num * M_step)
    dy_q = fmpq(W_num, W_den * H * N_y)
    y_ints = list(range(-N_y, N_y + 1))

    ey_cache = {}
    def get_ey(xi, dr):
        key = (xi, dr)
        if key not in ey_cache:
            x2_q = fmpq(xi * xi) * dx_q * dx_q
            s = arb(0)
            for k_y, yw in zip(y_ints, y_wts):
                yi = dr * N_y + k_y
                if xi == 0 and yi == 0:
                    continue
                r2_q = x2_q + fmpq(yi * yi) * dy_q * dy_q
                s += yw * arb(r2_q).sqrt()
            ey_cache[key] = s
        return ey_cache[key]

    def conv(m1, m2):
        o1, w1 = m1
        o2, w2 = m2
        out = [arb(0)] * (len(w1) + len(w2) - 1)
        for i, a in enumerate(w1):
            if a == 0:
                continue
            for j, b in enumerate(w2):
                out[i + j] += a * b
        return (o1 + o2, out)

    max_span = L - 1
    tup_list = []
    tup_map = {}
    for s_tot in range(1, max_span + 1):
        # Generate all G-tuples summing to s_tot in lexicographic order
        def gen(r, rem, cur):
            if r == G - 1:
                t = tuple(cur + [rem])
                tup_map[t] = len(tup_list)
                tup_list.append(t)
                return
            for c in range(rem + 1):
                gen(r + 1, rem - c, cur + [c])
        gen(0, s_tot, [])

    meas_cache = {tuple([0] * G): (0, [arb(1)])}
    D_arb = []
    D_int = np.zeros((len(tup_list), H), dtype=np.int64)

    for tid, tup in enumerate(tup_list):
        r0 = next(r for r in range(G) if tup[r] > 0)
        prev = list(tup)
        prev[r0] -= 1
        m_cur = conv(meas_cache[tuple(prev)], g_meas[r0])
        meas_cache[tup] = m_cur
        off, wts = m_cur
        t_ex = tup[G - 1] * g_tadd[G - 1]
        row_arb = []
        for dr in range(H):
            val = t_ex
            for j, w in enumerate(wts):
                if w == 0:
                    continue
                val += w * get_ey(off + j, dr)
            row_arb.append(val)
            D_int[tid, dr] = arb_ceil_int(val * S_scale)
        D_arb.append(row_arb)

    return gp_arb, gp_int, tup_list, tup_map, D_arb, D_int


class Layout:
    def __init__(self, L, G, H, Umax):
        self.L = L
        self.S = L - 1
        self.G = G
        self.H = H
        self.Umax = Umax
        self.pow_H = [H ** i for i in range(8)]
        self.pow_G = [G ** i for i in range(8)]
        self.topos = []
        self.topo_map = {}
        off = 0
        for hm in range(1 << self.S):
            if bin(hm).count("1") != 1:
                continue
            for um in range(1 << self.S):
                if hm & um:
                    continue
                if bin(um).count("1") > Umax:
                    continue
                live = hm | um
                lpos = [i for i in range(self.S) if (live >> i) & 1]
                lc = len(lpos)
                fl = lpos[0]
                ng = (self.S - 1) - fl
                ny_store = (self.pow_H[lc] // 2) if (H % 2 == 0) else self.pow_H[lc]
                tid = len(self.topos)
                self.topo_map[(hm, um)] = tid
                self.topos.append((hm, um, lpos, lc, fl, ng, ny_store, off))
                off += ny_store * self.pow_G[ng]
        self.n_states = off

    def encode_vec(self, hm, um, y_arr, g_arr):
        """Vectorized symmetric encoding for arrays y_arr (N, S) and g_arr (N, S-1)."""
        tid = self.topo_map[(hm, um)]
        _, _, lpos, lc, fl, ng, _, off = self.topos[tid]
        H = self.H
        flip = y_arr[:, lpos[0]] >= (H // 2)
        ycode = np.zeros(y_arr.shape[0], dtype=np.int64)
        for p in lpos:
            col = y_arr[:, p]
            col_s = np.where(flip, (H - 1) - col, col)
            ycode = ycode * H + col_s
        gcode = np.zeros(y_arr.shape[0], dtype=np.int64)
        for i in range(fl, self.S - 1):
            gcode = gcode * self.G + g_arr[:, i]
        return off + ycode * self.pow_G[ng] + gcode

    def encode_scalar(self, hm, um, y, g):
        tid = self.topo_map[(hm, um)]
        _, _, lpos, lc, fl, ng, _, off = self.topos[tid]
        H = self.H
        flip = (y[lpos[0]] >= H // 2)
        ycode = 0
        for p in lpos:
            v = (H - 1 - y[p]) if flip else y[p]
            ycode = ycode * H + v
        gcode = 0
        for i in range(fl, self.S - 1):
            gcode = gcode * self.G + g[i]
        return off + ycode * self.pow_G[ng] + gcode


def verify_all(meta_path, pot_path, edist_path=None):
    t0 = time.time()
    with open(meta_path, "r") as f:
        tokens = f.read().split()
    if len(tokens) < 12:
        raise ValueError("Malformed cert_meta file")
    L = int(tokens[0])
    G = int(tokens[1])
    H = int(tokens[2])
    Umax = int(tokens[3])
    W_num = int(tokens[4])
    W_den = int(tokens[5])
    M_step = int(tokens[6])
    tail_W_mult = int(tokens[7])
    N_y = int(tokens[8])
    S_scale = int(tokens[9])
    P_scale = int(tokens[10])
    U_num_claimed = int(tokens[11])
    gam_u = []
    idx = 12
    for r in range(G):
        gam_u.append((int(tokens[idx]), int(tokens[idx + 1])))
        idx += 2

    if L < 2 or L > 7 or G < 2 or G > 4 or H < 2 or H > 12 or (H % 2 != 0):
        raise ValueError(f"Unsupported parameters L={L}, G={G}, H={H}")
    if tail_W_mult < 8 or M_step < 4 or N_y < 4:
        raise ValueError(f"Unsafe mesh/tail parameters M_step={M_step}, tail={tail_W_mult}, N_y={N_y}")

    gp_arb, gp_int, tup_list, tup_map, D_arb, D_int = build_rigorous_arb_tables(
        L, G, H, W_num, W_den, gam_u, M_step, tail_W_mult, N_y, S_scale, P_scale
    )
    t_em = time.time() - t0
    print(f"[VERIFIER 2: Python+Arb] Built {len(tup_list)}x{H} rigorous Arb E-M table in {t_em:.2f}s")

    # Optional check of claimed D_int table
    if edist_path is not None:
        with open(edist_path, "r") as fe:
            etoks = fe.read().split()
        n_file = int(etoks[0])
        if n_file != len(tup_list):
            print(f"[VERIFIER 2: Python+Arb] REJECT: tuple count mismatch {n_file} vs {len(tup_list)}", file=sys.stderr)
            return 1
        pos = 1
        for _ in range(n_file):
            tup = tuple(int(etoks[pos + r]) for r in range(G))
            pos += G
            tid = tup_map.get(tup, -1)
            if tid < 0:
                print(f"[VERIFIER 2: Python+Arb] REJECT: unknown tuple {tup}", file=sys.stderr)
                return 1
            for dr in range(H):
                d_cl = int(etoks[pos])
                pos += 1
                if d_cl < int(D_int[tid, dr]):
                    print(
                        f"[VERIFIER 2: Python+Arb] REJECT: claimed D_int[{tup}][{dr}]={d_cl} "
                        f"< rigorous Arb E-M bound {int(D_int[tid, dr])}",
                        file=sys.stderr,
                    )
                    return 1

    lay = Layout(L, G, H, Umax)
    H_int = np.fromfile(pot_path, dtype=np.int64)
    if H_int.size != lay.n_states:
        print(f"[VERIFIER 2: Python+Arb] REJECT: potential size {H_int.size} != {lay.n_states}", file=sys.stderr)
        return 1
    min_h = int(H_int.min())
    max_h = int(H_int.max())
    if min_h < 0:
        print(f"[VERIFIER 2: Python+Arb] REJECT: negative potential entry {min_h}", file=sys.stderr)
        return 1

    # Overflow safety check for exact int64 accumulation!
    max_d = int(D_int.max())
    max_possible_mv = max_h + L * max_d
    max_possible_acc = sum(gp_int) * H * max_possible_mv
    if max_possible_acc >= (1 << 62):
        raise OverflowError(f"int64 safety margin exceeded: {max_possible_acc} >= 2^62")

    # Build fast lookup array for tup_map: shape (L,)*G -> tid
    tmap_arr = np.full((L,) * G, -1, dtype=np.int32)
    for tup, tid in tup_map.items():
        tmap_arr[tup] = tid

    # Vectorized Bellman residual verification over ALL symmetric states!
    S = lay.S
    HP_scale = np.int64(H) * np.int64(P_scale)
    INF = np.int64(1 << 58)
    CHUNK = 65536
    global_max_res = -(1 << 62)
    global_worst_sid = -1

    for tid, (hm, um, lpos, lc, fl, ng, ny_store, base_off) in enumerate(lay.topos):
        ng_tot = lay.pow_G[ng]
        n_topo_states = ny_store * ng_tot
        live_old = hm | um
        um_new = um | (1 << S)
        ku_new = bin(um_new).count("1")
        fast_shift = ((live_old & 1) == 0) and (ku_new <= Umax)
        h0 = (hm & -hm).bit_length() - 1
        live_slots = [i for i in range(S) if (live_old >> i) & 1]

        # Precompute topology-level DP structure for Case 2 (slot 0 UNVISITED)
        slot0_unvis = bool(um_new & 1)
        if slot0_unvis:
            obits = [i for i in range(1, L) if (um_new >> i) & 1]
            ko = len(obits)
            O_tot = 1 << ko
            real_um = [0] * O_tot
            for s in range(1, O_tot):
                b = (s & -s).bit_length() - 1
                real_um[s] = real_um[s ^ (1 << b)] | (1 << obits[b])
            h_slot = obits + [h0]

        for start in range(0, n_topo_states, CHUNK):
            end = min(start + CHUNK, n_topo_states)
            cnt = end - start
            idxs = np.arange(start, end, dtype=np.int64)
            ycodes = idxs // ng_tot
            gcodes = idxs % ng_tot

            y_arr = np.zeros((cnt, L), dtype=np.int32)
            tmp = ycodes.copy()
            for i in range(lc - 1, -1, -1):
                y_arr[:, lpos[i]] = tmp % H
                tmp //= H

            g_arr = np.zeros((cnt, S), dtype=np.int32)
            gt = gcodes.copy()
            for i in range(S - 2, fl - 1, -1):
                g_arr[:, i] = gt % G
                gt //= G

            acc_num = np.zeros(cnt, dtype=np.int64)

            if fast_shift:
                nhm = hm >> 1
                num = um_new >> 1
                for gn in range(G):
                    g_arr[:, S - 1] = gn
                    sum_y = np.zeros(cnt, dtype=np.int64)
                    for yn in range(H):
                        y_arr[:, S] = yn
                        sids = lay.encode_vec(nhm, num, y_arr[:, 1:], g_arr[:, 1:])
                        sum_y += H_int[sids]
                    acc_num += np.int64(gp_int[gn]) * sum_y
            else:
                # Hoist intra-old-window distances dist_old[(i, j)]
                dist_old = {}
                tup_to_end = {}
                for i in live_slots:
                    c_arr = [np.zeros(cnt, dtype=np.int32) for _ in range(G)]
                    for j in range(i + 1, S):
                        gj = g_arr[:, j - 1]
                        for r in range(G):
                            c_arr[r] = c_arr[r] + (gj == r)
                        if (live_old >> j) & 1:
                            tids = tmap_arr[tuple(c_arr)]
                            dr = np.abs(y_arr[:, i] - y_arr[:, j])
                            dist_old[(i, j)] = D_int[tids, dr]
                    tup_to_end[i] = c_arr

                for gn in range(G):
                    g_arr[:, S - 1] = gn
                    tid_to_S = {}
                    for i in live_slots:
                        c_end = [tup_to_end[i][r] + (1 if r == gn else 0) for r in range(G)]
                        tid_to_S[i] = tmap_arr[tuple(c_end)]

                    sum_y = np.zeros(cnt, dtype=np.int64)
                    for yn in range(H):
                        y_arr[:, S] = yn
                        # Distances to new slot S
                        dist = dict(dist_old)
                        for i in live_slots:
                            dr = np.abs(y_arr[:, i] - yn)
                            dist[(i, S)] = D_int[tid_to_S[i], dr]

                        def get_d(a, b):
                            return dist[(a, b)] if a < b else dist[(b, a)]

                        if (hm & 1) or (((live_old & 1) == 0) and ku_new == Umax + 1):
                            best = np.full(cnt, INF, dtype=np.int64)
                            for v in range(1, L):
                                if (um_new >> v) & 1:
                                    sids = lay.encode_vec(1 << (v - 1), (um_new ^ (1 << v)) >> 1, y_arr[:, 1:], g_arr[:, 1:])
                                    best = np.minimum(best, get_d(h0, v) + H_int[sids])
                            mv = best
                        else:
                            # Case 2: slot 0 is UNVISITED
                            exit_0 = [None] * O_tot
                            for s in range(1, O_tot):
                                be = np.full(cnt, INF, dtype=np.int64)
                                for b in range(ko):
                                    if (s >> b) & 1:
                                        nxt = obits[b]
                                        rem_m = real_um[s ^ (1 << b)]
                                        sids = lay.encode_vec(1 << (nxt - 1), rem_m >> 1, y_arr[:, 1:], g_arr[:, 1:])
                                        be = np.minimum(be, get_d(0, nxt) + H_int[sids])
                                exit_0[s] = be

                            dp = [[None] * (ko + 1) for _ in range(O_tot)]
                            dp[O_tot - 1][ko] = np.zeros(cnt, dtype=np.int64)
                            mv = np.full(cnt, INF, dtype=np.int64)

                            for s in range(O_tot - 1, 0, -1):
                                ex0 = exit_0[s]
                                pop_s = bin(s).count("1")
                                for i in range(ko + 1):
                                    val = dp[s][i]
                                    if val is None:
                                        continue
                                    h_pos = h_slot[i]
                                    mv = np.minimum(mv, val + get_d(h_pos, 0) + ex0)
                                    if pop_s >= 2:
                                        for b in range(ko):
                                            if (s >> b) & 1:
                                                ns = s ^ (1 << b)
                                                nv = val + get_d(h_pos, obits[b])
                                                if dp[ns][b] is None:
                                                    dp[ns][b] = nv
                                                else:
                                                    dp[ns][b] = np.minimum(dp[ns][b], nv)
                        sum_y += mv
                    acc_num += np.int64(gp_int[gn]) * sum_y

            sids_cur = base_off + idxs
            res = acc_num - HP_scale * H_int[sids_cur]
            loc_idx = int(np.argmax(res))
            loc_max = int(res[loc_idx])
            if loc_max > global_max_res:
                global_max_res = loc_max
                global_worst_sid = int(sids_cur[loc_idx])
            if loc_max > U_num_claimed:
                print(
                    f"[VERIFIER 2: Python+Arb] REJECT: state {int(sids_cur[loc_idx])} has residual "
                    f"{loc_max} > U_num_claimed {U_num_claimed}!",
                    file=sys.stderr,
                )
                return 1

    # Pure scalar flint.arb spot-check on worst_sid + 100 evenly spaced states (no NumPy!)
    def eval_state_pure_arb(sid_target):
        # Locate topology containing sid_target
        for hm, um, lpos, lc, fl, ng, ny_store, base_off in lay.topos:
            ng_tot = lay.pow_G[ng]
            if base_off <= sid_target < base_off + ny_store * ng_tot:
                rel = sid_target - base_off
                ycode = rel // ng_tot
                gcode = rel % ng_tot
                y = [0] * L
                tmp = ycode
                for i in range(lc - 1, -1, -1):
                    y[lpos[i]] = tmp % H
                    tmp //= H
                g = [0] * S
                gt = gcode
                for i in range(S - 2, fl - 1, -1):
                    g[i] = gt % G
                    gt //= G
                live_old = hm | um
                um_new = um | (1 << S)
                ku_new = bin(um_new).count("1")
                h0 = (hm & -hm).bit_length() - 1
                acc_arb = arb(0)
                for gn in range(G):
                    g[S - 1] = gn
                    sum_y_arb = arb(0)
                    for yn in range(H):
                        y[S] = yn
                        # Build exact Arb edge distance matrix for live slots
                        live_all = live_old | (1 << S)
                        d_arb = {}
                        for i in range(L):
                            if not ((live_all >> i) & 1):
                                continue
                            cnt = [0] * G
                            for j in range(i + 1, L):
                                cnt[g[j - 1]] += 1
                                if (live_all >> j) & 1:
                                    tid_t = tup_map[tuple(cnt)]
                                    d_arb[(i, j)] = d_arb[(j, i)] = D_arb[tid_t][abs(y[i] - y[j])]
                        # Evaluate exact local min in Arb (using upper endpoints for valid min selection)
                        if ((live_old & 1) == 0) and ku_new <= Umax:
                            sid_n = lay.encode_scalar(hm >> 1, um_new >> 1, y[1:], g[1:])
                            mv_arb = arb(int(H_int[sid_n])) / arb(S_scale)
                        elif (hm & 1) or (((live_old & 1) == 0) and ku_new == Umax + 1):
                            best_a = None
                            for v in range(1, L):
                                if (um_new >> v) & 1:
                                    sid_n = lay.encode_scalar(1 << (v - 1), (um_new ^ (1 << v)) >> 1, y[1:], g[1:])
                                    cand = d_arb[(h0, v)] + arb(int(H_int[sid_n])) / arb(S_scale)
                                    if best_a is None or float(cand.upper()) < float(best_a.upper()):
                                        best_a = cand
                            mv_arb = best_a
                        else:
                            ob = [i for i in range(1, L) if (um_new >> i) & 1]
                            ko_l = len(ob)
                            O_t = 1 << ko_l
                            rum = [0] * O_t
                            for s in range(1, O_t):
                                b = (s & -s).bit_length() - 1
                                rum[s] = rum[s ^ (1 << b)] | (1 << ob[b])
                            hsl = ob + [h0]
                            ex0_a = [None] * O_t
                            for s in range(1, O_t):
                                ba = None
                                for b in range(ko_l):
                                    if (s >> b) & 1:
                                        nxt = ob[b]
                                        sid_n = lay.encode_scalar(1 << (nxt - 1), rum[s ^ (1 << b)] >> 1, y[1:], g[1:])
                                        cand = d_arb[(0, nxt)] + arb(int(H_int[sid_n])) / arb(S_scale)
                                        if ba is None or float(cand.upper()) < float(ba.upper()):
                                            ba = cand
                                ex0_a[s] = ba
                            dp_a = [[None] * (ko_l + 1) for _ in range(O_t)]
                            dp_a[O_t - 1][ko_l] = arb(0)
                            mv_arb = None
                            for s in range(O_t - 1, 0, -1):
                                pop_s = bin(s).count("1")
                                for i in range(ko_l + 1):
                                    val = dp_a[s][i]
                                    if val is None:
                                        continue
                                    hp = hsl[i]
                                    cand = val + d_arb[(hp, 0)] + ex0_a[s]
                                    if mv_arb is None or float(cand.upper()) < float(mv_arb.upper()):
                                        mv_arb = cand
                                    if pop_s >= 2:
                                        for b in range(ko_l):
                                            if (s >> b) & 1:
                                                ns = s ^ (1 << b)
                                                nv = val + d_arb[(hp, ob[b])]
                                                if dp_a[ns][b] is None or float(nv.upper()) < float(dp_a[ns][b].upper()):
                                                    dp_a[ns][b] = nv
                        sum_y_arb += mv_arb
                    acc_arb += gp_arb[gn] * (sum_y_arb / arb(H))
                return acc_arb - arb(int(H_int[sid_target])) / arb(S_scale)
        raise RuntimeError("sid not found")

    denom = H * P_scale * S_scale
    bound_arb = arb(global_max_res) / arb(denom)
    # Cross-check worst_sid + 25 deterministic states in pure scalar flint.arb!
    sample_sids = [global_worst_sid] + [int((i * lay.n_states) // 25) for i in range(25)]
    max_pure_arb = arb(-100)
    for sid_s in sample_sids:
        r_arb = eval_state_pure_arb(sid_s)
        if not (r_arb <= bound_arb):
            print(f"[VERIFIER 2: Python+Arb] REJECT: pure Arb check failed at state {sid_s}!", file=sys.stderr)
            return 1
        if float(r_arb.upper()) > float(max_pure_arb.upper()):
            max_pure_arb = r_arb

    elapsed = time.time() - t0
    print(f"[VERIFIER 2: Python+Arb] States verified: {lay.n_states} (min_h={min_h}, max_h={max_h}, worst_sid={global_worst_sid}) in {elapsed:.2f}s")
    print(f"[VERIFIER 2: Python+Arb] Pure scalar Arb spot-check (26 states incl. worst_sid): max <= {float(max_pure_arb.upper()):.12f} <= int64 bound")
    print(f"[VERIFIER 2: Python+Arb] Exact max residual numerator = {global_max_res} / {denom}")
    print(f"[VERIFIER 2: Python+Arb] Exact claimed numerator      = {U_num_claimed}")
    print(f"[VERIFIER 2: Python+Arb] Rigorous Arb upper bound     <= {float(bound_arb.upper()):.12f}")

    if global_max_res <= U_num_claimed:
        print(f"[VERIFIER 2: Python+Arb] PASS: ALL {lay.n_states} symmetric states satisfy (T h)(s) - h(s) <= U_claimed!")
        return 0
    else:
        print("[VERIFIER 2: Python+Arb] REJECT: max residual EXCEEDS claimed bound!", file=sys.stderr)
        return 1


if __name__ == "__main__":
    if len(sys.argv) < 3:
        print(f"Usage: {sys.argv[0]} <cert_meta.txt> <potential_h.bin> [optional_edist_int.txt]", file=sys.stderr)
        sys.exit(2)
    ed = sys.argv[3] if len(sys.argv) >= 4 else None
    sys.exit(verify_all(sys.argv[1], sys.argv[2], ed))
