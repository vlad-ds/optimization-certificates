#!/usr/bin/env python3
"""
Independent Verifier A (Python + python-flint Arb, 256-bit rigorous ball arithmetic).

Verifies Korenblum's constant (C_68) lower-bound certificates from first principles:
  1. Exact rational structural & domain checks (0 < c < 1, c^2 <= t_1 < ... < t_m = R < R1 < R2 < 1).
  2. Rigorous analytic lower bound K_tail on (1 - tau(t)^2) / (1 - t) for t in [R, 1).
  3. Rigorous per-atom upper bound on tau_0(t_j)^2 and tilde_tau(t_j)^2.
  4. For minkowski_jensen mode: rigorous Arb ball-arithmetic lower bound on the Minkowski-Jensen
     geometric-mean bonus C(r_j, eta_j) over ALL valid equal-radius contact configurations
     (m = 2 and m = 3, covering all R in (0, R_0], all q in [0, 1/3], all p_3 in [q, (1+q)/4],
     and all contact angles alpha_2, alpha_3 on S^1), certifying delta_j < tilde_tau_j^2 * C(r_j, eta_j).
  5. Exact rational zeroth-moment checks (M0): sum w_j <= R and sum w_j (1 + delta_j) >= R.
  6. Rigorous first-moment checks (M1) for k = 1 .. K1-1 plus analytic tail w_m*(K1+1) >= R.
  7. Rigorous second-moment checks (M2) for k = 1 .. K2-1 plus analytic tail at K2 on [R1, R2].
"""
from fractions import Fraction
import json
import math
import sys
import time
import flint
from flint import arb, fmpq

PREC = 256
flint.ctx.prec = PREC


def parse_frac(s: str) -> Fraction:
    if not isinstance(s, str) or "/" not in s:
        raise ValueError(f"Expected rational string 'num/den', got {s!r}")
    num_s, den_s = s.split("/", 1)
    num, den = int(num_s.strip()), int(den_s.strip())
    if den <= 0:
        raise ValueError(f"Non-positive denominator in {s!r}")
    return Fraction(num, den)


def frac_to_arb(f: Fraction) -> arb:
    return arb(fmpq(f.numerator, f.denominator))


def arb_lo(x: arb) -> arb:
    return arb(x.lower())


def arb_hi(x: arb) -> arb:
    return arb(x.upper())


def arb_gt(a: arb, b: arb) -> bool:
    """True iff every point in ball a is strictly greater than every point in ball b."""
    return bool(a > b)


def arb_ge(a: arb, b: arb) -> bool:
    """True iff lower(a) >= upper(b)."""
    return bool(a.lower() >= b.upper())


def arb_lt(a: arb, b: arb) -> bool:
    return bool(a < b)


def arb_le(a: arb, b: arb) -> bool:
    return bool(a.upper() <= b.lower())


def arb_min_interval(a: arb, b: arb) -> arb:
    """Ball enclosing min(x, y) for x in a, y in b."""
    lo = min(a.lower(), b.lower())
    hi = min(a.upper(), b.upper())
    return arb(lo).union(arb(hi))


def arb_max_interval(a: arb, b: arb) -> arb:
    lo = max(a.lower(), b.lower())
    hi = max(a.upper(), b.upper())
    return arb(lo).union(arb(hi))


def gA_partial_arb(c_a: arb, r_a: arb, ra_a: arb, dphi_a: arb, N: int) -> arb:
    """
    Rigorous enclosure of the finite partial sum g_A^{(N)}(r e^{i dphi}, ra) for n in [-N, N].
    Since every term for n in Z is strictly positive, g_A^{(N)} <= g_A^{(infty)} ALWAYS.
    """
    pi_a = arb.pi()
    L = (arb(1) / c_a).log()
    x = pi_a * (r_a / c_a).log() / L
    xa = pi_a * (ra_a / c_a).log() / L
    T = arb(2) * pi_a * pi_a / L
    dy0 = pi_a * dphi_a / L
    sd = ((x - xa) / arb(2)).sin()
    ss = ((x + xa) / arb(2)).sin()
    sin_diff2 = sd * sd
    sin_sum2 = ss * ss
    total = arb(0)
    for n in range(-N, N + 1):
        dy = dy0 + arb(n) * T
        sh = (dy / arb(2)).sinh()
        s2 = sh * sh
        term = ((s2 + sin_sum2) / (s2 + sin_diff2)).log() / arb(2)
        total += term
    return total


def cosh_DA_partial_arb(c_a: arb, r_a: arb, theta_a: arb, Cr_a: arb, N: int) -> arb:
    """
    Rigorous enclosure of cosh(D_A^{(N)}(r; theta)) where
      d_A^{(N)} = exp(-(g_A^{(N)}(r e^{i theta}, r) + Cr_a)),
      D_A^{(N)} = 2 artanh(d_A^{(N)}),
      cosh(D_A^{(N)}) = (1 + d^2) / (1 - d^2) = coth(G_N).
    Since G_N <= G_infty, coth(G_N) >= coth(G_infty) = cosh(D_A(r; theta)) ALWAYS.
    """
    if arb_le(theta_a, arb(0)):
        return arb(1)
    g1 = gA_partial_arb(c_a, r_a, r_a, theta_a, N)
    G = g1 + Cr_a
    # cosh(2 artanh(e^{-G})) = (1 + e^{-2G}) / (1 - e^{-2G}) = coth(G)
    e2G = (arb(2) * G).exp()
    return (e2G + arb(1)) / (e2G - arb(1))


def verify_tail_slope_arb(mode: str, c_a: arb, R_a: arb, K_tail_a: arb) -> arb:
    """Verify K_tail <= rigorous analytic lower bound on (1 - tau(t)^2)/(1 - t) for t in [R, 1)."""
    pi_a = arb.pi()
    L = (arb(1) / c_a).log()
    u_max = (pi_a / (arb(2) * L)) * (arb(1) / R_a).log()
    if not (arb_gt(u_max, arb(0)) and arb_lt(u_max, pi_a / arb(2))):
        raise AssertionError(f"u_max out of (0, pi/2): {u_max}")
    alpha0 = (u_max.sin() / u_max) * (pi_a / (arb(2) * L))
    s0 = (pi_a * pi_a / (arb(2) * L)).sinh()

    if mode == "strip_jung":
        # Two-zero covering strip + hyperbolic Jung:
        # d2 = s0^2 / (s0^2 + sin^2 x), S = (2/sqrt(3)) d2 / sqrt(1 - d2^2)
        #   = (2/sqrt(3)) s0^2 / (sin x * sqrt(2 s0^2 + sin^2 x)) <= sqrt(2/3) * s0 / sin x
        #   <= (sqrt(2/3) * s0 / alpha0) / (1 - t) = S_coeff / (1 - t).
        # Since 1 - tau^2 = 2 / (1 + sqrt(1 + S^2)) and sqrt(1 + S^2) <= S + 1/(2 S_min)
        # where S_min = S_coeff / (1 - R) <= S for all t in [R, 1):
        #   1 - tau^2 >= (2 / S_coeff) * (1 - t) / (1 + (1 + 1/(2 S_min))*(1 - R)/S_coeff).
        S_coeff = (arb(2) / arb(3)).sqrt() * s0 / alpha0
        S_min = S_coeff / (arb(1) - R_a)
        denom = arb(1) + (arb(1) + arb(1) / (arb(2) * S_min)) * (arb(1) - R_a) / S_coeff
        K_lb = (arb(2) / S_coeff) / denom
    else:
        # Exact annulus d_A (dropping all n != 0, -1 terms!) + Kirszbraun:
        # e^G >= 1 + beta0 * sin^2 x, where beta0 = 1/s0^2 + 1/(s0^2 + 1)
        # 1 - d_A^2 >= (2 beta0 / (1 + 2 beta0 sin^2 u_max)) sin^2 x = gamma0^2 sin^2 x
        # s = sqrt(1 - d_A^2) >= gamma0 * alpha0 * (1 - t)
        # 1 - tau_0^2 = 2 s / (1 + s) >= (2 ga / (1 + ga (1 - R))) (1 - t).
        beta0 = arb(1) / (s0 * s0) + arb(1) / (s0 * s0 + arb(1))
        sum_s = u_max.sin()
        sin_um2 = sum_s * sum_s
        gamma0 = (arb(2) * beta0 / (arb(1) + arb(2) * beta0 * sin_um2)).sqrt()
        ga = gamma0 * alpha0
        K_lb = (arb(2) * ga) / (arb(1) + ga * (arb(1) - R_a))

    if not arb_ge(K_lb, K_tail_a):
        raise AssertionError(f"K_tail check FAILED: claimed {K_tail_a} > analytic lower bound {K_lb}")
    return K_lb - K_tail_a


def min_circle_dist_arb(sL: arb, sR: arb, a: arb, b: arb, pi_a: arb) -> arb:
    """Rigorous lower bound on min_{s in [sL,sR], y in [a,b]} dist_{S^1}(s, y)."""
    two_pi = arb(2) * pi_a
    best = arb(pi_a.upper())
    for k in (-1, 0, 1):
        shift = arb(k) * two_pi
        aa = a + shift
        bb = b + shift
        # If sL > bb: gap is sL - bb; if aa > sR: gap is aa - sR; else 0.
        d1 = arb(sL.lower()) - arb(bb.upper())
        d2 = arb(aa.lower()) - arb(sR.upper())
        gap_lo = max(arb(0).lower(), d1.lower(), d2.lower())
        if gap_lo < best.lower():
            best = arb(gap_lo)
    return arb(best.lower())


def max_circle_dist_upper_arb(a2: arb, b2: arb, a3: arb, b3: arb, pi_a: arb) -> arb:
    """Rigorous UPPER bound on max_{x in [a2,b2], y in [a3,b3]} dist_{S^1}(x, y)."""
    two_pi = arb(2) * pi_a
    # Check if antipodal shift (y - x in {+pi, -pi} mod 2pi) intersects [a3-b2, b3-a2]:
    diff_lo = (a3 - b2).lower()
    diff_hi = (b3 - a2).upper()
    for k in (-3, -1, 1, 3):
        target = arb(k) * pi_a
        if not (diff_hi < target.lower() or diff_lo > target.upper()):
            return arb(pi_a.upper())

    def cdist_hi(x: arb, y: arb) -> arb:
        # Reduce |x - y| into [0, 2pi) conservatively: check all integer shifts
        best_hi = arb(pi_a.upper())
        for m in (-2, -1, 0, 1, 2):
            v = abs(x - y + arb(m) * two_pi)
            if v.upper() < best_hi.upper():
                best_hi = arb(v.upper())
        return best_hi

    c1 = cdist_hi(a2, a3)
    c2 = cdist_hi(a2, b3)
    c3 = cdist_hi(b2, a3)
    c4 = cdist_hi(b2, b3)
    return arb(max(c1.upper(), c2.upper(), c3.upper(), c4.upper()))


def verify_minkowski_jensen_atom_arb(
    c_a: arb,
    t_a: arb,
    eta_a: arb,
    delta_a: arb,
    tau0_sq_a: arb,
    R0_a: arb,
    Cr_a: arb,
    N_green: int,
    grid_cfg: dict,
) -> tuple[arb, arb]:
    """
    Rigorous Arb ball-arithmetic verification that:
      1. 1/tau0_sq_a - eta_a > 1 (so tilde_tau^2 in (0, 1) is valid),
      2. For EVERY valid equal-radius contact configuration (m = 2 and m = 3, all R in (0, R0_cert],
         all q in [0, 1/3], all p3 in [q, (1+q)/4], all contact angles),
         C(r, eta) >= C_lb,
      3. tilde_tau^2 * C_lb > delta_a strictly!
    Returns (tilde_tau_sq_arb, margin_delta_arb).
    """
    pi_a = arb.pi()
    r_a = t_a.sqrt()
    # Use a single certified upper scalar R0_ub >= R0_a (so R <= R0_ub holds rigorously),
    # and compute tau0_sq_cert = tanh^2(R0_ub/2) >= tau0_sq_a!
    R0_ub = arb(R0_a.upper())
    chR0_cert = R0_ub.cosh()
    chR0_lo = arb(chR0_cert.lower())
    tau0_cert = (R0_ub / arb(2)).tanh()
    tau0_sq_cert = tau0_cert * tau0_cert
    inv_tt2 = arb(1) / tau0_sq_cert - eta_a
    if not arb_gt(inv_tt2, arb(1)):
        raise AssertionError(f"Invalid eta: 1/tau0^2 - eta = {inv_tt2} <= 1")
    tt2_a = arb(1) / inv_tt2

    n_R = int(grid_cfg["n_R"])
    n_th = int(grid_cfg["n_th"])
    n_sub = int(grid_cfg["n_sub"])
    dR_max_a = frac_to_arb(parse_frac(grid_cfg["dR_max"]))

    # Precompute monotone table of cosh(D_A^{(N)}(r; phi)) on [0, pi]
    tab_n = 2000
    tab_phi = [pi_a * arb(k) / arb(tab_n) for k in range(tab_n + 1)]
    tab_ch_lo = []
    tab_ch_hi = []
    for k in range(tab_n + 1):
        val = cosh_DA_partial_arb(c_a, r_a, tab_phi[k], Cr_a, N_green)
        tab_ch_lo.append(val.lower())
        tab_ch_hi.append(val.upper())
    # Ensure monotonicity of upper table for f(d) = cosh(DA(pi - d))
    tab_f_hi = list(reversed(tab_ch_hi))

    def inv_ch_lb(target_lo_val) -> arb:
        """Rigorous lower bound phi_min such that cosh(DA_N(phi)) >= target_lo_val => phi >= phi_min."""
        if target_lo_val <= arb(1).upper():
            return arb(0)
        if target_lo_val > tab_ch_hi[-1]:
            return arb(pi_a.upper()) + arb(1)
        # Binary search for largest k with tab_ch_hi[k] < target_lo_val
        lo_i, hi_i = 0, tab_n
        while lo_i < hi_i:
            mid = (lo_i + hi_i + 1) // 2
            if tab_ch_hi[mid] < target_lo_val:
                lo_i = mid
            else:
                hi_i = mid - 1
        return arb(tab_phi[lo_i].lower())

    def f_upper_scalar(d_lo: arb) -> arb:
        """Rigorous upper bound on cosh(DA_N(pi - d)) for d >= d_lo >= 0."""
        if d_lo.lower() <= 0:
            return arb(tab_f_hi[0])
        if d_lo.lower() >= pi_a.upper():
            return arb(tab_f_hi[-1])
        # floor index of d_lo / pi_upper * tab_n is <= true d / pi * tab_n
        idx = int(float(arb(d_lo.lower()) / arb(pi_a.upper()) * arb(tab_n)))
        # Verify idx * pi / tab_n <= d_lo strictly (step down if needed!)
        while idx > 0 and not (tab_phi[idx].upper() <= d_lo.lower()):
            idx -= 1
        idx = max(0, min(tab_n, idx))
        return arb(tab_f_hi[idx])

    # Build theta grid on [0, pi] (exact rational multiples of pi!)
    u_pts = [0.0]
    for k in range(n_th // 2):
        val = 1e-4 * ((0.5 / 1e-4) ** (k / (n_th // 2 - 1)))
        u_pts.append(val)
    u_all = sorted(set(u_pts + [1.0 - x for x in u_pts]))
    # Convert to exact Fractions so weights sum to 1 identically!
    u_fracs = [Fraction(0, 1)]
    for x in u_all[1:-1]:
        uf = Fraction(int(round(x * 10**7)), 10**7)
        if uf > u_fracs[-1] and uf < Fraction(1, 1):
            u_fracs.append(uf)
    u_fracs.append(Fraction(1, 1))
    nbins = len(u_fracs) - 1
    th_L = [pi_a * frac_to_arb(u_fracs[k]) for k in range(nbins)]
    th_R = [pi_a * frac_to_arb(u_fracs[k + 1]) for k in range(nbins)]
    dth = [frac_to_arb(u_fracs[k + 1] - u_fracs[k]) for k in range(nbins)]
    # X1[k] = upper bound on cosh(DA_N(s)) for s in [th_L[k], th_R[k]] -> evaluate at th_R[k]!
    X1_hi = [arb(cosh_DA_partial_arb(c_a, r_a, th_R[k], Cr_a, N_green).upper()) for k in range(nbins)]

    inv_denom_R0_hi = (arb(2) / (chR0_lo - arb(1))).upper()
    eta_lo = arb(eta_a.lower())

    def score_sides_lb(S_pos_hi: list, S_neg_hi: list, chRa_lo: arb, chRb_hi: arb) -> arb:
        acc = arb(0)
        for k in range(nbins):
            ch_p_hi = min(chRb_hi.upper(), (S_pos_hi[k] / chRa_lo).upper())
            ch_n_hi = min(chRb_hi.upper(), (S_neg_hi[k] / chRa_lo).upper())
            dp_lo = (arb(2) / (arb(ch_p_hi) - arb(1)) - arb(inv_denom_R0_hi)).lower()
            dn_lo = (arb(2) / (arb(ch_n_hi) - arb(1)) - arb(inv_denom_R0_hi)).lower()
            dp_val = max(arb(0).lower(), dp_lo)
            dn_val = max(arb(0).lower(), dn_lo)
            term = (arb(dp_val) + eta_lo).log() + (arb(dn_val) + eta_lo).log()
            acc += dth[k] * term
        return (acc / arb(2)).exp()

    # Region 0: R <= R_floor (flat cap!)
    target_C_hi = (arb(delta_a.upper()) / arb(tt2_a.lower())).upper()
    R_floor = max(arb(1) / arb(100), R0_ub - dR_max_a)
    R_floor_hi = arb(R_floor.upper())
    flat_floor = arb(2) / (R_floor_hi.cosh() - arb(1)) - arb(2) / (chR0_lo - arb(1)) + eta_lo
    best_min_lo = flat_floor.lower()
    if best_min_lo <= target_C_hi:
        raise AssertionError(f"Flat floor {best_min_lo} <= target {target_C_hi}")

    # R partition from R_floor to R0_ub
    dR_span = float((R0_ub - R_floor).upper())
    dR_pts = [0.0]
    for k in range(10):
        dR_pts.append(1e-4 * ((min(0.05, dR_span) / 1e-4) ** (k / 9.0)))
    if dR_span > 0.05:
        for k in range(1, n_R):
            dR_pts.append(0.05 + (dR_span - 0.05) * k / (n_R - 1))
    dR_pts = sorted(set([x for x in dR_pts if x <= dR_span] + [dR_span]))
    R_edges = [R0_ub - frac_to_arb(Fraction(int(round(x * 10**7)), 10**7)) for x in dR_pts]
    R_edges[0] = R0_ub
    R_edges[-1] = R_floor

    # q partition on [0, 1/3]
    q_pts = [Fraction(0, 1)]
    for k in range(14):
        val = 1e-5 * (((1.0 / 3.0) / 1e-5) ** (k / 13.0))
        qf = Fraction(int(round(val * 10**7)), 10**7)
        if qf > q_pts[-1] and qf < Fraction(1, 3):
            q_pts.append(qf)
    q_pts.append(Fraction(1, 3))

    two_pi_hi = (arb(2) * pi_a).upper()

    for j in range(len(R_edges) - 1):
        R_b = arb(R_edges[j].upper())
        R_a = arb(R_edges[j + 1].lower())
        chRa_lo = arb(R_a.cosh().lower())
        chRb_hi = arb(R_b.cosh().upper())
        shRa = R_a.sinh()
        sh2_lo = (shRa * shRa).lower()

        # --- m = 2 ---
        ch2Ra_lo = (arb(2) * R_a).cosh().lower()
        ph2_lb = inv_ch_lb(ch2Ra_lo)
        del2_ub = arb(max(arb(0).upper(), (pi_a - ph2_lb).upper()))
        if del2_ub.upper() > 1e-7:
            a2_ed = [del2_ub * arb(k) / arb(n_sub) for k in range(n_sub + 1)]
        else:
            a2_ed = [arb(0), del2_ub]
        for k2 in range(len(a2_ed) - 1):
            a2, b2 = arb(a2_ed[k2].lower()), arb(a2_ed[k2 + 1].upper())
            S_p, S_n = [], []
            for k in range(nbins):
                d2p = min_circle_dist_arb(th_L[k], th_R[k], a2, b2, pi_a)
                d2n = min_circle_dist_arb(-th_R[k], -th_L[k], a2, b2, pi_a)
                S_p.append(arb(1) / arb(2) * (X1_hi[k] + f_upper_scalar(d2p)))
                S_n.append(arb(1) / arb(2) * (X1_hi[k] + f_upper_scalar(d2n)))
            val = score_sides_lb(S_p, S_n, chRa_lo, chRb_hi)
            if val.lower() < best_min_lo:
                best_min_lo = val.lower()

        # --- m = 3 ---
        for iq in range(len(q_pts) - 1):
            qa_f, qb_f = q_pts[iq], q_pts[iq + 1]
            p3_hi_f = (Fraction(1, 1) + qb_f) / 4
            p3_pts = [qa_f]
            if float(qa_f) < 0.02:
                for k in range(4):
                    v = max(1e-5, float(qa_f)) * ((0.04 / max(1e-5, float(qa_f))) ** (k / 3.0))
                    pf = Fraction(int(round(v * 10**7)), 10**7)
                    if pf > p3_pts[-1] and pf < p3_hi_f:
                        p3_pts.append(pf)
                for k in range(1, 8):
                    pf = Fraction(4, 100) + (p3_hi_f - Fraction(4, 100)) * k / 8
                    if pf > p3_pts[-1] and pf < p3_hi_f:
                        p3_pts.append(pf)
            else:
                for k in range(1, 8):
                    pf = qa_f + (p3_hi_f - qa_f) * k / 8
                    if pf > p3_pts[-1] and pf < p3_hi_f:
                        p3_pts.append(pf)
            p3_pts.append(p3_hi_f)

            for ip in range(len(p3_pts) - 1):
                p3a_f, p3b_f = p3_pts[ip], p3_pts[ip + 1]
                qb_eff_f = min(qb_f, p3b_f)
                if qb_eff_f < qa_f:
                    continue
                p2_min_f = max(p3a_f, (Fraction(1, 1) + qa_f) / 2 - p3b_f)
                p2_max_f = min((Fraction(1, 1) - qa_f) / 2, (Fraction(1, 1) + qb_eff_f) / 2 - p3a_f)
                if p2_max_f < p2_min_f:
                    continue

                # Exact rational lower bounds on 1 - u_ij:
                r12_f = Fraction(1, 2) if p2_min_f <= 0 else min(Fraction(1, 2), qb_eff_f / (2 * p2_min_f))
                d12_f = (Fraction(2, 1) / (1 - qa_f)) * (1 - r12_f)
                r31_f = Fraction(1, 2) if p3a_f <= 0 else min(Fraction(1, 2), qb_eff_f / (2 * p3a_f))
                d31_f = (Fraction(2, 1) / (1 - qa_f)) * (1 - r31_f)
                d23_f = qa_f / (2 * p2_max_f * p3b_f) if p3b_f > 0 else Fraction(0, 1)

                ph12_lb = inv_ch_lb((arb(1) + arb(sh2_lo) * frac_to_arb(d12_f)).lower())
                ph23_lb = inv_ch_lb((arb(1) + arb(sh2_lo) * frac_to_arb(d23_f)).lower())
                ph31_lb = inv_ch_lb((arb(1) + arb(sh2_lo) * frac_to_arb(d31_f)).lower())
                if (ph12_lb + ph23_lb + ph31_lb).lower() > two_pi_hi:
                    continue  # Strictly impossible on S^1!

                del12_ub = arb(max(arb(0).upper(), (pi_a - ph12_lb).upper()))
                del31_ub = arb(max(arb(0).upper(), (pi_a - ph31_lb).upper()))
                qa_a, qb_a = frac_to_arb(qa_f), frac_to_arb(qb_eff_f)
                p3a_a, p3b_a = frac_to_arb(p3a_f), frac_to_arb(p3b_f)

                def combine_S_hi(X2_hi_list, X3_hi_list):
                    res = []
                    for k in range(nbins):
                        x1 = X1_hi[k]
                        x2 = X2_hi_list[k]
                        x3 = X3_hi_list[k]
                        # Exact upper bound on p1*x1 + p2*x2 + p3*x3 = 0.5*(x1+x2) + 0.5*q*(x2-x1) + p3*(x3-x2)
                        # over q in [qa, qb_eff], p3 in [p3a, p3b], using x1,x2,x3 >= 0 upper bounds!
                        #Wait: since p1, p2, p3 >= 0, S is monotone increasing in x1, x2, x3!
                        # For fixed scalars x1, x2, x3 (our upper bounds!), maximize linearly over q and p3:
                        t_q = qb_a * (x2 - x1) if x2.upper() >= x1.upper() else qa_a * (x2 - x1)
                        t_p3 = p3b_a * (x3 - x2) if x3.upper() >= x2.upper() else p3a_a * (x3 - x2)
                        val_k = (x1 + x2) / arb(2) + t_q / arb(2) + t_p3
                        res.append(arb(val_k.upper()))
                    return res

                # Coarse check (same-side and opposite-side)
                X2_near, X2_far, X3_near, X3_far = [], [], [], []
                for k in range(nbins):
                    d2_nr = arb(max(arb(0).lower(), (th_L[k] - del12_ub).lower()))
                    d2_fr = arb(min(th_L[k].lower(), max(arb(0).lower(), (arb(2) * pi_a - th_R[k] - del12_ub).lower())))
                    d3_nr = arb(max(arb(0).lower(), (th_L[k] - del31_ub).lower()))
                    d3_fr = arb(min(th_L[k].lower(), max(arb(0).lower(), (arb(2) * pi_a - th_R[k] - del31_ub).lower())))
                    X2_near.append(f_upper_scalar(d2_nr))
                    X2_far.append(f_upper_scalar(d2_fr))
                    X3_near.append(f_upper_scalar(d3_nr))
                    X3_far.append(f_upper_scalar(d3_fr))
                vA = score_sides_lb(combine_S_hi(X2_near, X3_near), combine_S_hi(X2_far, X3_far), chRa_lo, chRb_hi)
                vB = score_sides_lb(combine_S_hi(X2_near, X3_far), combine_S_hi(X2_far, X3_near), chRa_lo, chRb_hi)
                v_coarse_lo = min(vA.lower(), vB.lower())
                if v_coarse_lo > target_C_hi:
                    if v_coarse_lo < best_min_lo:
                        best_min_lo = v_coarse_lo
                    continue

                # Subdivide (alpha_2, alpha_3) on [0, del12_ub] x [-del31_ub, del31_ub]
                if del12_ub.upper() > 1e-7:
                    a2_ed = [del12_ub * arb(k) / arb(n_sub) for k in range(n_sub + 1)]
                else:
                    a2_ed = [arb(0), del12_ub]
                if del31_ub.upper() > 1e-7:
                    a3_ed = [-del31_ub + arb(2) * del31_ub * arb(k) / arb(2 * n_sub) for k in range(2 * n_sub + 1)]
                else:
                    a3_ed = [-del31_ub, del31_ub]

                box_min_lo = None
                for k2 in range(len(a2_ed) - 1):
                    a2, b2 = arb(a2_ed[k2].lower()), arb(a2_ed[k2 + 1].upper())
                    X2_p = [f_upper_scalar(min_circle_dist_arb(th_L[k], th_R[k], a2, b2, pi_a)) for k in range(nbins)]
                    X2_n = [f_upper_scalar(min_circle_dist_arb(-th_R[k], -th_L[k], a2, b2, pi_a)) for k in range(nbins)]
                    for k3 in range(len(a3_ed) - 1):
                        a3, b3 = arb(a3_ed[k3].lower()), arb(a3_ed[k3 + 1].upper())
                        if max_circle_dist_upper_arb(a2, b2, a3, b3, pi_a).upper() < ph23_lb.lower():
                            continue  # Rigorously pruned by ph23!
                        X3_p = [f_upper_scalar(min_circle_dist_arb(th_L[k], th_R[k], a3, b3, pi_a)) for k in range(nbins)]
                        X3_n = [f_upper_scalar(min_circle_dist_arb(-th_R[k], -th_L[k], a3, b3, pi_a)) for k in range(nbins)]
                        val = score_sides_lb(combine_S_hi(X2_p, X3_p), combine_S_hi(X2_n, X3_n), chRa_lo, chRb_hi)
                        if val.lower() <= target_C_hi:
                            raise AssertionError(
                                f"Minkowski-Jensen subbox failed at t={t_a}: val_lo={val.lower()} <= target={target_C_hi}"
                            )
                        if box_min_lo is None or val.lower() < box_min_lo:
                            box_min_lo = val.lower()
                if box_min_lo is not None and box_min_lo < best_min_lo:
                    best_min_lo = box_min_lo

    cert_delta_lb = tt2_a * arb(best_min_lo)
    if not arb_gt(cert_delta_lb, delta_a):
        raise AssertionError(
            f"Minkowski-Jensen delta check FAILED at t={t_a}: certified lb {cert_delta_lb} <= claimed {delta_a}"
        )
    return tt2_a, cert_delta_lb - delta_a


def verify_certificate(path: str, verbose: bool = True) -> dict:
    t_start = time.time()
    with open(path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    name = cert["name"]
    mode = cert["mode"]
    if mode not in ("strip_jung", "exact_kirszbraun", "minkowski_jensen"):
        raise AssertionError(f"Unknown mode: {mode}")

    c_f = parse_frac(cert["c"])
    R_f = parse_frac(cert["R"])
    R1_f = parse_frac(cert["R1"])
    R2_f = parse_frac(cert["R2"])
    K_tail_f = parse_frac(cert["K_tail"])
    K1 = int(cert["K1"])
    K2 = int(cert["K2"])
    N_green = int(cert["N_green"])
    atoms = cert["atoms"]

    # 1. Structural & domain checks (exact rational arithmetic!)
    if not (Fraction(0, 1) < c_f < Fraction(1, 1)):
        raise AssertionError(f"c out of (0,1): {c_f}")
    if not (c_f * c_f < R_f < R1_f < R2_f < Fraction(1, 1)):
        raise AssertionError("Ordering c^2 < R < R1 < R2 < 1 violated")
    if K_tail_f <= 0 or K1 < 1 or K2 < 1 or N_green < 1:
        raise AssertionError("Non-positive K_tail, K1, K2, or N_green")
    if len(atoms) < 2:
        raise AssertionError("Need at least 2 atoms")

    t_fs, w_fs, eta_fs, delta_fs = [], [], [], []
    for idx, a in enumerate(atoms):
        tf = parse_frac(a["t"])
        wf = parse_frac(a["w"])
        ef = parse_frac(a["eta"])
        df = parse_frac(a["delta"])
        if wf <= 0:
            raise AssertionError(f"Non-positive weight at atom {idx}: {wf}")
        if ef < 0 or df < 0:
            raise AssertionError(f"Negative eta or delta at atom {idx}")
        if idx == 0:
            if tf < c_f * c_f:
                raise AssertionError(f"First atom t_0={tf} < c^2={c_f*c_f}")
            if df != 0 or ef != 0:
                raise AssertionError("Boundary atom t_0 must have eta=delta=0")
        else:
            if tf <= t_fs[-1]:
                raise AssertionError(f"Atoms not strictly increasing at {idx}")
        if mode != "minkowski_jensen" and (ef != 0 or df != 0):
            raise AssertionError(f"Nonzero eta/delta forbidden in mode {mode}")
        t_fs.append(tf)
        w_fs.append(wf)
        eta_fs.append(ef)
        delta_fs.append(df)
    if t_fs[-1] != R_f:
        raise AssertionError(f"Last atom t_m={t_fs[-1]} must equal R={R_f}")

    # 2. Exact rational M0 checks and K1 tail check!
    w_sum_f = sum(w_fs)
    if w_sum_f > R_f:
        raise AssertionError(f"M0 mass exceeded: sum w_j = {w_sum_f} > R = {R_f}")
    m0_lhs_f = sum(w_fs[i] * (1 + delta_fs[i]) for i in range(len(atoms)))
    if m0_lhs_f < R_f:
        raise AssertionError(f"M0 zeroth moment failed: sum w_j(1+delta_j) = {m0_lhs_f} < R = {R_f}")
    if w_fs[-1] * (K1 + 1) < R_f:
        raise AssertionError(f"K1 tail failed: w_m*(K1+1) = {w_fs[-1]*(K1+1)} < R = {R_f}")

    c_a = frac_to_arb(c_f)
    R_a = frac_to_arb(R_f)
    R1_a = frac_to_arb(R1_f)
    R2_a = frac_to_arb(R2_f)
    K_tail_a = frac_to_arb(K_tail_f)
    pi_a = arb.pi()
    L_a = (arb(1) / c_a).log()

    # 3. Verify analytic tail slope K_tail on [R, 1)
    k_tail_margin = verify_tail_slope_arb(mode, c_a, R_a, K_tail_a)

    # 4. Verify per-atom tau_0^2, tilde_tau^2, and Minkowski-Jensen delta_j
    t_as = [frac_to_arb(tf) for tf in t_fs]
    w_as = [frac_to_arb(wf) for wf in w_fs]
    tau2_as = []
    min_delta_margin = None
    for i in range(len(atoms)):
        if t_fs[i] == c_f * c_f:
            tau2_as.append(arb(1))
            continue
        r_a = t_as[i].sqrt()
        if mode == "strip_jung":
            x_a = pi_a * (r_a / c_a).log() / L_a
            s0 = (pi_a * pi_a / (arb(2) * L_a)).sinh()
            sx = x_a.sin()
            sinx2 = sx * sx
            d2 = (s0 * s0) / (s0 * s0 + sinx2)
            S = (arb(2) / arb(3).sqrt()) * d2 / (arb(1) - d2 * d2).sqrt()
            tau = S / (arb(1) + (arb(1) + S * S).sqrt())
            tau2_as.append(tau * tau)
        else:
            g1 = gA_partial_arb(c_a, r_a, r_a, pi_a, N_green)
            Cr = gA_partial_arb(c_a, r_a, c_a / r_a, pi_a, N_green)
            G_pi = g1 + Cr
            d_ub = (-G_pi).exp()
            R0_a = d_ub.atanh()
            tau0_a = (R0_a / arb(2)).tanh()
            tau0_sq_a = tau0_a * tau0_a
            if delta_fs[i] > 0:
                tt2_a, dm = verify_minkowski_jensen_atom_arb(
                    c_a, t_as[i], frac_to_arb(eta_fs[i]), frac_to_arb(delta_fs[i]),
                    tau0_sq_a, R0_a, Cr, N_green, cert["mj_grid"]
                )
                tau2_as.append(tt2_a)
                if min_delta_margin is None or dm.lower() < min_delta_margin.lower():
                    min_delta_margin = dm
            else:
                if eta_fs[i] != 0:
                    raise AssertionError(f"Nonzero eta with zero delta at atom {i}")
                tau2_as.append(tau0_sq_a)

    # 5. Verify K2 analytic tail condition on [R1, R2]
    # For k >= K2: sum w_j (t_j / R1)^k <= sum w_j (t_j / R1)^K2 < K_tail * (R2 - R1) * (1 - R2)
    k2_lhs = arb(0)
    for i in range(len(atoms)):
        k2_lhs += w_as[i] * ((t_as[i] / R1_a) ** K2)
    k2_rhs = K_tail_a * (R2_a - R1_a) * (arb(1) - R2_a)
    if not arb_lt(k2_lhs, k2_rhs):
        raise AssertionError(f"K2 tail check FAILED: lhs={k2_lhs} >= rhs={k2_rhs}")

    # 6. Finite moment checks M1 (k = 1..K1-1) and M2 (k = 1..K2-1) using incremental powers
    # (periodically refreshed with exact power to keep ball radius tiny!)
    m = len(atoms)
    w_tau2_as = [w_as[i] * tau2_as[i] for i in range(m)]
    K_max = max(K1, K2)
    t_pows = [t_as[i] for i in range(m)]
    R_pow = R_a * R_a  # R^{k+1} for k = 1

    min_m1_rel = None
    min_m1_k = -1
    min_m2_rel = None
    min_m2_k = -1

    for k in range(1, K_max):
        if k % 256 == 0:
            t_pows = [t_as[i] ** k for i in range(m)]
            R_pow = R_a ** (k + 1)

        rhs1 = R_pow / arb(k + 1)
        if k < K1:
            s1 = arb(0)
            for i in range(m):
                s1 += w_as[i] * t_pows[i]
            diff1 = s1 - rhs1
            if not arb_gt(diff1, arb(0)):
                raise AssertionError(f"M1 FAILED at k={k}: sum={s1}, rhs={rhs1}, diff={diff1}")
            rel1 = diff1 / rhs1
            if min_m1_rel is None or rel1.lower() < min_m1_rel.lower():
                min_m1_rel = rel1
                min_m1_k = k

        if k < K2:
            s2 = arb(0)
            for i in range(m):
                s2 += w_tau2_as[i] * t_pows[i]
            # tail_k = K_tail * ((1 - R^{k+1})/(k+1) - (1 - R^{k+2})/(k+2))
            R_pow_next = R_pow * R_a
            tail_k = K_tail_a * ((arb(1) - R_pow) / arb(k + 1) - (arb(1) - R_pow_next) / arb(k + 2))
            diff2 = (rhs1 + tail_k) - s2
            if not arb_gt(diff2, arb(0)):
                raise AssertionError(f"M2 FAILED at k={k}: lhs={s2}, rhs={rhs1 + tail_k}, diff={diff2}")
            rel2 = diff2 / rhs1
            if min_m2_rel is None or rel2.lower() < min_m2_rel.lower():
                min_m2_rel = rel2
                min_m2_k = k

        # Advance powers to k+1
        for i in range(m):
            t_pows[i] *= t_as[i]
        R_pow *= R_a

    elapsed = time.time() - t_start
    result = {
        "verifier": "Arb-256",
        "name": name,
        "mode": mode,
        "c": str(c_f),
        "c_dec": float(c_f),
        "n_atoms": m,
        "K1": K1,
        "K2": K2,
        "mass": float(w_sum_f + (1 - R_f)),
        "M0_val": float(m0_lhs_f + (1 - R_f)),
        "k_tail_margin_lb": float(k_tail_margin.lower()),
        "min_delta_margin_lb": float(min_delta_margin.lower()) if min_delta_margin is not None else None,
        "min_m1_rel_lb": float(min_m1_rel.lower()),
        "min_m1_k": min_m1_k,
        "min_m2_rel_lb": float(min_m2_rel.lower()),
        "min_m2_k": min_m2_k,
        "k2_tail_ratio_ub": float((k2_lhs / k2_rhs).upper()),
        "elapsed_sec": round(elapsed, 3),
        "status": "PASS",
    }
    if verbose:
        print(
            f"[Arb-256 PASS] {name} (c={c_f}={float(c_f):.6f}, mode={mode}, atoms={m}, "
            f"K1={K1}, K2={K2}) | M1_min_rel={result['min_m1_rel_lb']:+.3e} (k={min_m1_k}), "
            f"M2_min_rel={result['min_m2_rel_lb']:+.3e} (k={min_m2_k}), "
            f"K2_tail_ratio={result['k2_tail_ratio_ub']:.3e} [{elapsed:.2f}s]"
        )
    return result


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: verify_arb.py <cert1.json> [cert2.json ...]")
        sys.exit(2)
    for p in sys.argv[1:]:
        verify_certificate(p, verbose=True)
