#!/usr/bin/env python3
"""
Generator for Korenblum's constant (C_68) lower-bound certificates in exact rational format.
Generates:
  1. certificates/record_0.4505.json      (Main record: c = 901/2000 = 0.4505, exact d_A + Kirszbraun + Minkowski-Jensen)
  2. certificates/cal_kirszbraun_0.446.json (Calibration: c = 223/500 = 0.446, exact d_A + Kirszbraun, no p_0 bonus)
  3. certificates/cal_pinho_0.432.json    (Calibration: c = 54/125 = 0.432, exact Pinho 2026 12-atom certificate, 2-zero strip + Jung)
  4. certificates/cal_wikstrom_0.4263.json (Calibration: c = 4263/10000 = 0.4263, 2-zero strip + Jung baseline)
"""
from fractions import Fraction
import json
import math
import os
import numpy as np
from scipy.optimize import linprog


def gA(c, r, ra, dphi, N=3):
    L = math.log(1.0 / c)
    x = math.pi * math.log(r / c) / L
    xa = math.pi * math.log(ra / c) / L
    T = 2.0 * math.pi * math.pi / L
    dphi = (dphi + math.pi) % (2.0 * math.pi) - math.pi
    dy0 = math.pi * dphi / L
    s = 0.0
    for n in range(-N, N + 1):
        dy = dy0 + n * T
        if abs(dy) < 300.0:
            s2 = math.sinh(dy / 2.0) ** 2
            a = math.sin((x - xa) / 2.0) ** 2
            b = math.sin((x + xa) / 2.0) ** 2
            s += 0.5 * math.log((s2 + b) / (s2 + a))
    return s


def DA(c, r, theta, N=3):
    theta = abs(theta) % (2.0 * math.pi)
    if theta > math.pi:
        theta = 2.0 * math.pi - theta
    if theta <= 1e-13:
        return 0.0
    g = gA(c, r, r, theta, N=N) + gA(c, r, c / r, math.pi, N=N)
    return 2.0 * math.atanh(math.exp(-g))


def tau0_sq_exact(c, t, N=3):
    if t <= c * c + 1e-15 or t >= 1.0 - 1e-15:
        return 1.0
    r = math.sqrt(t)
    R0 = DA(c, r, math.pi, N=N) / 2.0
    return math.tanh(R0 / 2.0) ** 2


def tau_sq_strip_jung(c, t):
    if t <= c * c + 1e-15 or t >= 1.0 - 1e-15:
        return 1.0
    L = math.log(1.0 / c)
    r = math.sqrt(t)
    x = math.pi * math.log(r / c) / L
    y = math.pi * math.pi / L
    s0 = math.sinh(y / 2.0)
    d1 = s0 / math.sqrt(s0 * s0 + math.sin(x) ** 2)
    d2 = d1 * d1
    S = (2.0 / math.sqrt(3.0)) * d2 / math.sqrt(1.0 - d2 * d2)
    tau = S / (1.0 + math.sqrt(1.0 + S * S))
    return tau * tau


def analytic_tail_slope_exact(c, R_tail):
    """Exact 5-line elementary lower bound K_tail on (1 - tau0(t)^2) / (1 - t) for t in [R_tail, 1)."""
    L = math.log(1.0 / c)
    u_max = (math.pi / (2.0 * L)) * math.log(1.0 / R_tail)
    alpha0 = (math.sin(u_max) / u_max) * (math.pi / (2.0 * L))
    s0 = math.sinh((math.pi * math.pi) / (2.0 * L))
    beta0 = 1.0 / (s0 * s0) + 1.0 / (s0 * s0 + 1.0)
    gamma0 = math.sqrt(2.0 * beta0 / (1.0 + 2.0 * beta0 * (math.sin(u_max) ** 2)))
    ga = gamma0 * alpha0
    return (2.0 * ga) / (1.0 + ga * (1.0 - R_tail))


def analytic_tail_slope_strip_jung(c, R_tail):
    """Elementary lower bound on (1 - tau_jung(t)^2) / (1 - t) for t in [R_tail, 1)."""
    L = math.log(1.0 / c)
    u_max = (math.pi / (2.0 * L)) * math.log(1.0 / R_tail)
    alpha0 = (math.sin(u_max) / u_max) * (math.pi / (2.0 * L))
    s0 = math.sinh((math.pi * math.pi) / (2.0 * L))
    # d2 = s0^2 / (s0^2 + sin^2 x), 1 - d2^2 = sin^2 x * (2 s0^2 + sin^2 x) / (s0^2 + sin^2 x)^2
    # S = (2/sqrt(3)) d2 / sqrt(1 - d2^2) <= (2/sqrt(3)) s0 / (sqrt(2) * sin x) = sqrt(2/3) * s0 / sin x
    # Actually check exact S = (2/sqrt(3)) s0^2 / (sin x * sqrt(2 s0^2 + sin^2 x)) <= sqrt(2/3) * s0 / sin x!
    # Since 1 - tau^2 = 2 / (1 + sqrt(1 + S^2)) (Wait: tau = S/(1 + sqrt(1+S^2)) => 1 - tau^2 = 2/(1 + sqrt(1+S^2))?
    # Check! 1 - S^2 / (1 + sqrt(1+S^2))^2 = (1 + 2sqrt(1+S^2) + 1 + S^2 - S^2) / (1+sqrt)^2 = 2(1+sqrt)/(1+sqrt)^2 = 2/(1+sqrt(1+S^2))! YES!)
    # Upper bound S <= (sqrt(2/3) * s0) / (alpha0 * (1 - t)) =>
    # 1 + sqrt(1 + S^2) = 1 + S * sqrt(1 + 1/S^2) <= S * (1 + 1/S_min + 1/(2 S_min^2))
    # Even simpler: sqrt(1 + S^2) <= S + 1/(2 S) <= S + (alpha0*(1-R))/(2*sqrt(2/3)*s0)? Wait: S >= S_min at t = R_tail!
    S_max_coeff = math.sqrt(2.0 / 3.0) * s0 / alpha0
    # 1 - tau^2 = 2 / (1 + sqrt(1 + S^2)) >= 2 / (1 + S + 1/(2*S_min)) = (2/S_max_coeff)*(1-t) / (1 + (1 + 1/(2*S_min))*(1-R)/S_max_coeff)
    S_min = S_max_coeff / (1.0 - R_tail)
    denom = 1.0 + (1.0 + 0.5 / S_min) * (1.0 - R_tail) / S_max_coeff
    return (2.0 / S_max_coeff) / denom


def min_circle_dist_vec(sL, sR, a, b):
    out = np.full_like(sL, math.pi)
    for shift in (-2.0 * math.pi, 0.0, 2.0 * math.pi):
        d = np.maximum(0.0, np.maximum(sL - (b + shift), (a + shift) - sR))
        out = np.minimum(out, d)
    return out


def max_circle_dist_scalar(a2, b2, a3, b3):
    def cdist(x, y):
        d = abs(x - y) % (2.0 * math.pi)
        return min(d, 2.0 * math.pi - d)
    for shift in (-2.0 * math.pi, 0.0, 2.0 * math.pi):
        if a3 + shift - b2 <= math.pi <= b3 + shift - a2:
            return math.pi
        if a3 + shift - b2 <= -math.pi <= b3 + shift - a2:
            return math.pi
    return max(cdist(a2, a3), cdist(a2, b3), cdist(b2, a3), cdist(b2, b3))


def rigorous_C_v3(c, r, eta, n_R=28, n_th=96, n_sub=6, N=3):
    R0 = DA(c, r, math.pi, N=N) / 2.0
    chR0 = math.cosh(R0)
    tab_n = 2000
    tab_phi = np.linspace(0.0, math.pi, tab_n + 1)
    tab_ch = np.array([math.cosh(DA(c, r, float(p), N=N)) for p in tab_phi])

    def inv_ch_lb(target):
        if target <= 1.0:
            return 0.0
        if target > tab_ch[-1]:
            return math.pi + 1.0
        idx = int(np.searchsorted(tab_ch, target, side="left"))
        return float(tab_phi[max(0, idx - 1)])

    tab_f = tab_ch[::-1]

    def f_upper(d_arr):
        idx = np.clip((d_arr / math.pi * tab_n).astype(int), 0, tab_n)
        return tab_f[idx]

    u = np.concatenate([[0.0], np.geomspace(1e-4, 0.5, n_th // 2)])
    u = np.unique(np.concatenate([u, 1.0 - u]))
    th_edges = u * math.pi
    th_L, th_R = th_edges[:-1], th_edges[1:]
    dth = (th_R - th_L) / math.pi
    X1 = np.array([math.cosh(DA(c, r, float(t), N=N)) for t in th_R])

    R_floor = max(0.01, R0 - 1.4)
    best_min = (2.0 / (math.cosh(R_floor) - 1.0) - 2.0 / (chR0 - 1.0)) + eta

    dRs = np.unique(np.concatenate([
        [0.0],
        np.geomspace(1e-4, 0.05, 10),
        np.linspace(0.05, R0 - R_floor, n_R),
    ]))
    q_edges = np.unique(np.concatenate([[0.0], np.geomspace(1e-5, 1.0 / 3.0, 14)]))

    def score_sides(S_pos, S_neg, chRa, chRb):
        ch_p = np.minimum(chRb, S_pos / chRa)
        ch_n = np.minimum(chRb, S_neg / chRa)
        Dp = np.maximum(0.0, 2.0 / (ch_p - 1.0) - 2.0 / (chR0 - 1.0))
        Dn = np.maximum(0.0, 2.0 / (ch_n - 1.0) - 2.0 / (chR0 - 1.0))
        return math.exp(0.5 * float(np.sum(dth * (np.log(Dp + eta) + np.log(Dn + eta)))))

    for j in range(len(dRs) - 1):
        R_b, R_a = R0 - dRs[j], R0 - dRs[j + 1]
        chRa, chRb, sh2 = math.cosh(R_a), math.cosh(R_b), math.sinh(R_a) ** 2

        ph2 = inv_ch_lb(math.cosh(2.0 * R_a))
        del2 = max(0.0, math.pi - ph2)
        a2_edges = np.linspace(0.0, del2, n_sub + 1) if del2 > 1e-6 else np.array([0.0, 0.0])
        for k2 in range(len(a2_edges) - 1):
            a2, b2 = float(a2_edges[k2]), float(a2_edges[k2 + 1])
            X2_p = f_upper(min_circle_dist_vec(th_L, th_R, a2, b2))
            X2_n = f_upper(min_circle_dist_vec(-th_R, -th_L, a2, b2))
            val = score_sides(0.5 * (X1 + X2_p), 0.5 * (X1 + X2_n), chRa, chRb)
            if val < best_min:
                best_min = val

        for iq in range(len(q_edges) - 1):
            qa, qb = float(q_edges[iq]), float(q_edges[iq + 1])
            p3_hi = (1.0 + qb) / 4.0
            if qa < 0.02:
                p3_edges = np.unique(np.concatenate([
                    [qa], np.geomspace(max(1e-5, qa), 0.04, 4), np.linspace(0.04, p3_hi, 8)
                ]))
            else:
                p3_edges = np.linspace(qa, p3_hi, 8)
            for ip in range(len(p3_edges) - 1):
                p3a, p3b = float(p3_edges[ip]), float(p3_edges[ip + 1])
                qb_eff = min(qb, p3b)
                if qb_eff < qa:
                    continue
                p2_min = max(p3a, (1.0 + qa) / 2.0 - p3b)
                p2_max = min((1.0 - qa) / 2.0, (1.0 + qb_eff) / 2.0 - p3a)
                if p2_max < p2_min - 1e-15:
                    continue
                r12 = 0.5 if p2_min <= 0 else min(0.5, qb_eff / (2.0 * p2_min))
                d12 = (2.0 / (1.0 - qa)) * (1.0 - r12)
                r31 = 0.5 if p3a <= 0 else min(0.5, qb_eff / (2.0 * p3a))
                d31 = (2.0 / (1.0 - qa)) * (1.0 - r31)
                d23 = qa / (2.0 * p2_max * p3b) if p3b > 0 else 0.0
                ph12 = inv_ch_lb(1.0 + sh2 * d12)
                ph23 = inv_ch_lb(1.0 + sh2 * d23)
                ph31 = inv_ch_lb(1.0 + sh2 * d31)
                if ph12 + ph23 + ph31 > 2.0 * math.pi:
                    continue
                del12 = max(0.0, math.pi - ph12)
                del31 = max(0.0, math.pi - ph31)

                def max_S(X2, X3):
                    return (
                        0.5 * (X1 + X2)
                        + 0.5 * np.where(X2 >= X1, qb_eff * (X2 - X1), qa * (X2 - X1))
                        + np.where(X3 >= X2, p3b * (X3 - X2), p3a * (X3 - X2))
                    )

                X2_near = f_upper(np.maximum(0.0, th_L - del12))
                X2_far = f_upper(np.minimum(th_L, np.maximum(0.0, 2.0 * math.pi - th_R - del12)))
                X3_near = f_upper(np.maximum(0.0, th_L - del31))
                X3_far = f_upper(np.minimum(th_L, np.maximum(0.0, 2.0 * math.pi - th_R - del31)))
                v_coarse = min(
                    score_sides(max_S(X2_near, X3_near), max_S(X2_far, X3_far), chRa, chRb),
                    score_sides(max_S(X2_near, X3_far), max_S(X2_far, X3_near), chRa, chRb),
                )
                if v_coarse >= best_min:
                    continue
                a2_ed = np.linspace(0.0, del12, n_sub + 1) if del12 > 1e-6 else np.array([0.0, 0.0])
                a3_ed = np.linspace(-del31, del31, 2 * n_sub + 1) if del31 > 1e-6 else np.array([0.0, 0.0])
                box_min = 1e30
                for k2 in range(len(a2_ed) - 1):
                    a2, b2 = float(a2_ed[k2]), float(a2_ed[k2 + 1])
                    X2_p = f_upper(min_circle_dist_vec(th_L, th_R, a2, b2))
                    X2_n = f_upper(min_circle_dist_vec(-th_R, -th_L, a2, b2))
                    for k3 in range(len(a3_ed) - 1):
                        a3, b3 = float(a3_ed[k3]), float(a3_ed[k3 + 1])
                        if max_circle_dist_scalar(a2, b2, a3, b3) < ph23 - 1e-12:
                            continue
                        X3_p = f_upper(min_circle_dist_vec(th_L, th_R, a3, b3))
                        X3_n = f_upper(min_circle_dist_vec(-th_R, -th_L, a3, b3))
                        val = score_sides(max_S(X2_p, X3_p), max_S(X2_n, X3_n), chRa, chRb)
                        if val < box_min:
                            box_min = val
                if box_min < best_min:
                    best_min = box_min
    return best_min


def merge_clusters(active, gap=0.12):
    clusters = [[active[0]]]
    for t, w in active[1:]:
        prev_t = clusters[-1][-1][0]
        if prev_t > active[0][0] + 1e-12 and t < active[-1][0] - 1e-12:
            if abs(math.log(1.0 - t) - math.log(1.0 - prev_t)) < gap:
                clusters[-1].append((t, w))
                continue
        clusters.append([(t, w)])
    return [sum(t * w for t, w in cl) / sum(w for _, w in cl) for cl in clusters]


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def quantize_weight(x: float, den: int = 10**12) -> Fraction:
    return Fraction(int(round(x * den)), den)


def quantize_floor(x: float, den: int = 10**12) -> Fraction:
    return Fraction(int(math.floor(x * den)), den)


def build_cert_json(name, c_frac, R_frac, mode, n_bonus_atoms=0, eta_mult=1e-4, w_last_min=5e-5, merge_gap=0.12, R1_frac=Fraction(9998, 10000), R2_frac=Fraction(9999, 10000)):
    c = float(c_frac)
    R = float(R_frac)
    assert mode in ("strip_jung", "exact_kirszbraun", "minkowski_jensen")
    if mode == "strip_jung":
        tau_fn = tau_sq_strip_jung
        slope_raw = analytic_tail_slope_strip_jung(c, R)
    else:
        tau_fn = tau0_sq_exact
        slope_raw = analytic_tail_slope_exact(c, R)
    # Use 99.99% floor rational for K_tail so verifiers have huge margin proving K_tail <= exact analytic lower bound
    K_tail_frac = quantize_floor(slope_raw * 0.9999, 10**12)
    K_tail = float(K_tail_frac)

    ts_grid = np.unique(np.concatenate([
        [c * c],
        np.linspace(c * c, 0.92, 60),
        1.0 - np.geomspace(0.08, 1.0 - R, 80),
        [R],
    ]))
    ks_init = sorted(list(set(list(range(1, 300)) + [int(x) for x in np.geomspace(300, 30000, 180)])))

    def solve_lp(ts_arr, deltas_arr, tau2_arr, ks_list, equal_mass=False):
        m = len(ts_arr)
        A_ub, b_ub = [], []
        A_eq, b_eq = None, None
        if equal_mass:
            A_eq = np.zeros((1, m + 1))
            A_eq[0, :m] = 1.0
            b_eq = np.array([R])
        else:
            r0a = np.zeros(m + 1); r0a[:m] = 1.0
            A_ub.append(r0a); b_ub.append(R - 1e-6)
            r0b = np.zeros(m + 1); r0b[:m] = -(1.0 + deltas_arr); r0b[m] = 1.0
            A_ub.append(r0b); b_ub.append(-R)
        for k in ks_list:
            tk = ts_arr ** k
            rhs1 = (R ** (k + 1)) / (k + 1)
            tail_k = K_tail * ((1.0 / (k + 1) - 1.0 / (k + 2)) - (R ** (k + 1) / (k + 1) - R ** (k + 2) / (k + 2)))
            r1 = np.empty(m + 1); r1[:m] = -tk / rhs1; r1[m] = 1.0
            A_ub.append(r1); b_ub.append(-1.0)
            r2 = np.empty(m + 1); r2[:m] = (tau2_arr * tk) / rhs1; r2[m] = 1.0
            A_ub.append(r2); b_ub.append(1.0 + tail_k / rhs1)
        c_obj = np.zeros(m + 1); c_obj[m] = -1.0
        bounds = [(0.0, None)] * (m - 1) + [(w_last_min, None)] + [(-1.0, 1.0)]
        return linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")

    # Initial grid solve
    m0 = len(ts_grid)
    t0_sq_g = np.array([tau_fn(c, float(t)) for t in ts_grid])
    omt_g = 1.0 - t0_sq_g
    if mode == "minkowski_jensen":
        tau2_g = np.where(ts_grid > c * c + 1e-12, 1.0 / (1.0 / np.maximum(t0_sq_g, 1e-9) - eta_mult * omt_g), 1.0)
        delta_g = np.where((ts_grid > c * c + 1e-12) & (ts_grid < 0.996), 1.38 * omt_g, 0.0)
        res0 = solve_lp(ts_grid, delta_g, tau2_g, ks_init, equal_mass=False)
    else:
        res0 = solve_lp(ts_grid, np.zeros(m0), t0_sq_g, ks_init, equal_mass=True)
    assert res0.success and res0.x[-1] > 0, f"{name}: initial LP failed, margin={res0.x[-1] if res0.success else None}"
    active0 = [(float(ts_grid[i]), float(res0.x[i])) for i in range(m0) if res0.x[i] > 1e-9]
    ts_merged = merge_clusters(active0, gap=merge_gap)

    # Exact rational atoms: t_0 = c^2 exact, interior rounded to 10^-6, t_{m-1} = R exact
    t_fracs = [c_frac * c_frac]
    for t in ts_merged[1:-1]:
        tf = Fraction(int(round(t * 10**6)), 10**6)
        if tf > t_fracs[-1] and tf < R_frac:
            t_fracs.append(tf)
    t_fracs.append(R_frac)
    ts_clean = np.array([float(tf) for tf in t_fracs])
    m = len(t_fracs)

    deltas = np.zeros(m)
    tau2s = np.ones(m)
    eta_fracs = [Fraction(0, 1)] * m
    delta_fracs = [Fraction(0, 1)] * m
    for i in range(m):
        t = float(t_fracs[i])
        if i == 0:
            tau2s[i] = 1.0
        else:
            t0_sq = tau_fn(c, t)
            omt = 1.0 - t0_sq
            if mode == "minkowski_jensen" and i <= n_bonus_atoms:
                ef = quantize_weight(eta_mult * omt, 10**12)
                eta = float(ef)
                tt2 = 1.0 / (1.0 / t0_sq - eta)
                C_val = rigorous_C_v3(c, math.sqrt(t), eta=eta, n_R=28, n_th=96, n_sub=6)
                # Certified lower bound with 1.5% safety margin so Arb & MPFR pass comfortably!
                df = quantize_floor(tt2 * C_val * 0.985, 10**12)
                eta_fracs[i] = ef
                delta_fracs[i] = df
                deltas[i] = float(df)
                tau2s[i] = tt2
            else:
                tau2s[i] = t0_sq

    # Compute K_2 from tail bound
    R1 = float(R1_frac)
    R2 = float(R2_frac)
    rhs_k2 = K_tail * (R2 - R1) * (1.0 - R2)
    K2 = int(math.ceil(math.log(rhs_k2 / R) / math.log(R / R1))) + 10

    ks_cur = list(ks_init)
    w = None
    for it in range(6):
        res = solve_lp(ts_clean, deltas, tau2s, ks_cur, equal_mass=(mode != "minkowski_jensen"))
        assert res.success, f"{name}: LP failed at iter {it}"
        w = res.x[:m]
        K1 = int(math.ceil(R / w[-1]))
        K_scan = max(K1, K2) + 5
        worst1 = (1e9, -1)
        worst2 = (1e9, -1)
        new_ks = []
        for k in range(1, K_scan):
            tk = ts_clean ** k
            rhs1 = (R ** (k + 1)) / (k + 1)
            rel1 = (float(np.dot(w, tk)) - rhs1) / rhs1
            if rel1 < worst1[0]:
                worst1 = (rel1, k)
            tail_k = K_tail * ((1.0 / (k + 1) - 1.0 / (k + 2)) - (R ** (k + 1) / (k + 1) - R ** (k + 2) / (k + 2)))
            rel2 = ((rhs1 + tail_k) - float(np.dot(w * tau2s, tk))) / rhs1
            if rel2 < worst2[0]:
                worst2 = (rel2, k)
            if (rel1 < 0 or rel2 < 0) and len(new_ks) < 40:
                new_ks.append(k)
        if worst1[0] > 0 and worst2[0] > 0:
            break
        ks_cur = sorted(list(set(ks_cur + new_ks + [worst1[1], worst2[1]])))

    # Quantize weights to exact rationals (den = 10^15), dropping zero-weight atoms
    w_fracs_raw = [quantize_weight(float(x), 10**15) for x in w]
    keep = [i for i in range(m) if w_fracs_raw[i] > 0]
    t_fracs = [t_fracs[i] for i in keep]
    w_fracs = [w_fracs_raw[i] for i in keep]
    eta_fracs = [eta_fracs[i] for i in keep]
    delta_fracs = [delta_fracs[i] for i in keep]
    tau2s = np.array([tau2s[i] for i in keep])
    ts_clean = np.array([float(tf) for tf in t_fracs])
    m = len(t_fracs)
    if mode != "minkowski_jensen":
        # Make sum w_j == R EXACTLY by adjusting w_0!
        diff_w = R_frac - sum(w_fracs)
        w_fracs[0] += diff_w
        assert sum(w_fracs) == R_frac
    w_arr = np.array([float(wf) for wf in w_fracs])
    K1 = int(math.ceil(R / float(w_fracs[-1])))
    # Final check on quantized rational weights
    worst1 = (1e9, -1)
    worst2 = (1e9, -1)
    for k in range(1, max(K1, K2) + 5):
        tk = ts_clean ** k
        rhs1 = (R ** (k + 1)) / (k + 1)
        rel1 = (float(np.dot(w_arr, tk)) - rhs1) / rhs1
        if rel1 < worst1[0]: worst1 = (rel1, k)
        tail_k = K_tail * ((1.0 / (k + 1) - 1.0 / (k + 2)) - (R ** (k + 1) / (k + 1) - R ** (k + 2) / (k + 2)))
        rel2 = ((rhs1 + tail_k) - float(np.dot(w_arr * tau2s, tk))) / rhs1
        if rel2 < worst2[0]: worst2 = (rel2, k)
    m0_val = float(sum(w_fracs[i] * (1 + delta_fracs[i]) for i in range(m)) + (1 - R_frac))
    mass_val = float(sum(w_fracs) + (1 - R_frac))
    print(f"[{name}] c={c_frac} ({c:.6f}), mode={mode}, atoms={m}, K1={K1}, K2={K2}, "
          f"mass={mass_val:.8f}, M0={m0_val:.8f}, worst_rel1={worst1[0]:+.3e} (k={worst1[1]}), worst_rel2={worst2[0]:+.3e} (k={worst2[1]})")
    assert worst1[0] > 0 and worst2[0] > 0 and m0_val >= 1.0 and mass_val <= 1.0 + 1e-15

    return {
        "name": name,
        "mode": mode,
        "c": frac_str(c_frac),
        "R": frac_str(R_frac),
        "R1": frac_str(R1_frac),
        "R2": frac_str(R2_frac),
        "K_tail": frac_str(K_tail_frac),
        "K1": K1,
        "K2": K2,
        "N_green": 3,
        "mj_grid": {"n_R": 28, "n_th": 96, "n_sub": 6, "dR_max": "7/5"} if mode == "minkowski_jensen" else None,
        "atoms": [
            {
                "t": frac_str(t_fracs[i]),
                "w": frac_str(w_fracs[i]),
                "eta": frac_str(eta_fracs[i]),
                "delta": frac_str(delta_fracs[i]),
            }
            for i in range(m)
        ],
    }


def build_pinho_exact_cert():
    """Exact 12-atom certificate from Pinho (2026) as recorded in 68a.md."""
    c_frac = Fraction(54, 125)
    R_frac = Fraction(999, 1000)
    pts_str = [
        ("0.186624", "0.401004850339305473"),
        ("0.587760864611916678", "0.334589004564615711"),
        ("0.8229718555012977", "0.152356299682819746"),
        ("0.924010443899645262", "0.062924486526793319"),
        ("0.965990583618882126", "0.026544759438047238"),
        ("0.984044289625064295", "0.011714716766935399"),
        ("0.992173624211215355", "0.00540693721877966"),
        ("0.995987383331351062", "0.002581897617100729"),
        ("0.997819789755709063", "0.001239794794409609"),
        ("0.998676970469441039", "0.000541241719003444"),
        ("0.998976894402894056", "0.000064073011221399"),
        ("0.999", "0.000031938320968273"),
    ]
    atoms = []
    wsum = Fraction(0, 1)
    for ts, ws in pts_str:
        tf = Fraction(ts)
        wf = Fraction(ws)
        wsum += wf
        atoms.append({"t": frac_str(tf), "w": frac_str(wf), "eta": "0/1", "delta": "0/1"})
    assert wsum == R_frac, f"Pinho weight sum mismatch: {wsum} != {R_frac}"
    K_tail_frac = Fraction(2563746486913, 10**14)
    print(f"[cal_pinho_0.432] exact Pinho 2026 12 atoms loaded, sum_w = {wsum} == {R_frac}, K_tail = {float(K_tail_frac):.14f}")
    return {
        "name": "cal_pinho_0.432",
        "mode": "strip_jung",
        "c": frac_str(c_frac),
        "R": frac_str(R_frac),
        "R1": frac_str(Fraction(9998, 10000)),
        "R2": frac_str(Fraction(9999, 10000)),
        "K_tail": frac_str(K_tail_frac),
        "K1": 31279,
        "K2": 24000,
        "N_green": 1,
        "mj_grid": None,
        "atoms": atoms,
    }


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    cert_dir = os.path.join(base_dir, "certificates")
    os.makedirs(cert_dir, exist_ok=True)

    certs = [
        build_cert_json("record_0.4505", Fraction(901, 2000), Fraction(999, 1000), "minkowski_jensen", n_bonus_atoms=5, eta_mult=1e-4, w_last_min=5e-5),
        build_cert_json("cal_kirszbraun_0.446", Fraction(223, 500), Fraction(999, 1000), "exact_kirszbraun", w_last_min=2e-5, merge_gap=0.05),
        build_pinho_exact_cert(),
        build_cert_json("cal_wikstrom_0.4263", Fraction(4263, 10000), Fraction(999, 1000), "strip_jung", w_last_min=5e-5),
    ]
    for cert in certs:
        path = os.path.join(cert_dir, f"{cert['name']}.json")
        with open(path, "w", encoding="utf-8") as f:
            json.dump(cert, f, indent=2)
            f.write("\n")
        print(f"Wrote {os.path.relpath(path, base_dir)}")


if __name__ == "__main__":
    main()
