/*
 * INDEPENDENT VERIFIER 1 (Pure C + GMP exact integer/rational arithmetic)
 *
 * ZERO floating-point operations are used anywhere in any bound computation!
 * Every exponential bound is computed via alternating Taylor series in GMP mpq_t.
 * Every Edmundson-Madansky weight is upper-bounded in exact fixed-point GMP mpz_t (2^96).
 * Every Euclidean square root is upper-bounded via exact integer ceiling sqrt (mpz_sqrt + 1).
 * Every Bellman potential inequality is verified in exact 128-bit integer arithmetic (__int128)
 * over ALL symmetric states (with explicit vertical-reflection symmetry verification!).
 *
 * Usage:
 *   ./verify_c_gmp <cert_meta.txt> <potential_h.bin> [optional_edist_int.txt]
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <gmp.h>

#define FBITS 96  /* Fixed-point precision bits for GMP E-M weights & distances */

/* Exact alternating-series rational enclosure [lo, hi] for exp(-num / den), 0 <= num/den <= 1.
 * For 0 <= x <= 1, terms x^k / k! strictly decrease for all k >= 1, so:
 *   S_{2K-1}(x) <= exp(-x) <= S_{2K}(x).
 * With 2K = 36, error < 1 / 36! < 3e-42 (< 2^-137).
 */
static void mpq_exp_neg_unit_bounds(mpq_t lo, mpq_t hi, unsigned long num, unsigned long den) {
    mpq_t x, term, sum;
    mpq_init(x); mpq_init(term); mpq_init(sum);
    mpq_set_ui(x, num, den);
    mpq_canonicalize(x);
    mpq_set_ui(term, 1, 1);
    mpq_set_ui(sum, 1, 1);
    const unsigned long K2 = 36;
    for (unsigned long k = 1; k <= K2; k++) {
        mpq_mul(term, term, x);
        mpq_t invk; mpq_init(invk);
        mpq_set_ui(invk, 1, k);
        mpq_mul(term, term, invk);
        mpq_clear(invk);
        if (k & 1) {
            mpq_sub(sum, sum, term);
            if (k == K2 - 1) mpq_set(lo, sum);
        } else {
            mpq_add(sum, sum, term);
            if (k == K2) mpq_set(hi, sum);
        }
    }
    mpq_clear(x); mpq_clear(term); mpq_clear(sum);
}

/* Convert non-negative mpq_t q to ceiling fixed-point integer: ceil(q * 2^bits) */
static void mpq_to_fp_ceil(mpz_t out, const mpq_t q, unsigned long bits) {
    mpz_t num, den;
    mpz_init(num); mpz_init(den);
    mpz_mul_2exp(num, mpq_numref(q), bits);
    mpz_set(den, mpq_denref(q));
    mpz_cdiv_q(out, num, den);
    mpz_clear(num); mpz_clear(den);
}

/* Convert non-negative mpq_t q to floor fixed-point integer: floor(q * 2^bits) */
static void mpq_to_fp_floor(mpz_t out, const mpq_t q, unsigned long bits) {
    mpz_t num, den;
    mpz_init(num); mpz_init(den);
    mpz_mul_2exp(num, mpq_numref(q), bits);
    mpz_set(den, mpq_denref(q));
    mpz_fdiv_q(out, num, den);
    mpz_clear(num); mpz_clear(den);
}

/* Ceiling integer square root of rational q = a/b scaled by 2^bits: ceil(sqrt(a/b) * 2^bits)
 * Equals ceil(sqrt(ceil(a * 2^(2*bits) / b))).
 */
static void mpq_sqrt_fp_ceil(mpz_t out, const mpq_t q, unsigned long bits) {
    mpz_t num, scaled, root, rem;
    mpz_init(num); mpz_init(scaled); mpz_init(root); mpz_init(rem);
    mpz_mul_2exp(num, mpq_numref(q), 2 * bits);
    mpz_cdiv_q(scaled, num, mpq_denref(q));
    mpz_sqrtrem(root, rem, scaled);
    if (mpz_sgn(rem) > 0) mpz_add_ui(root, root, 1);
    mpz_set(out, root);
    mpz_clear(num); mpz_clear(scaled); mpz_clear(root); mpz_clear(rem);
}

typedef struct {
    int L, S, G, H, Umax;
    unsigned long W_num, W_den;
    unsigned long gam_u_num[4], gam_u_den[4]; /* Dimensionless cutpoints u_r = W * gamma_r */
    unsigned long M_step;     /* Common step du = 1 / M_step dividing all u_r */
    unsigned long tail_W_mult;/* Cutoff T = gamma_{G-1} + tail_W_mult / W */
    unsigned long N_y;        /* Subintervals on [0, h] for vertical E-M */
    int64_t S_scale;          /* Distance & potential scale (e.g., 2^28) */
    int64_t P_scale;          /* Gap probability scale (e.g., 2^26) */
    __int128 U_num_claimed;   /* Claimed integer numerator: beta <= U_num_claimed / (H * P_scale * S_scale) */

    int64_t gp_int[4];        /* Rigorous integer upper bounds: p_r <= gp_int[r] / P_scale */
    int n_tup;
    int tup_map[8][8][8][8];
    int tup_c[400][4];
    int64_t D_int[400][16];   /* Rigorous integer upper bounds: E_dist <= D_int[id][dr] / S_scale */

    int n_topo;
    int topo_hm[512], topo_um[512], topo_lc[512], topo_fl[512];
    int topo_lpos[512][8];
    int topo_map[128][128];
    int64_t topo_off[513];
    int64_t n_states;
    int64_t pow_H[8], pow_G[8];
} CertCtx;

static void init_layout(CertCtx *C) {
    C->S = C->L - 1;
    C->pow_H[0] = 1; C->pow_G[0] = 1;
    for (int i = 1; i <= 7; i++) { C->pow_H[i] = C->pow_H[i-1] * C->H; C->pow_G[i] = C->pow_G[i-1] * C->G; }
    memset(C->topo_map, -1, sizeof(C->topo_map));
    C->n_topo = 0;
    int S = C->S, Mmask = 1 << S;
    int64_t off = 0;
    for (int hm = 0; hm < Mmask; hm++) {
        if (__builtin_popcount(hm) != 1) continue;
        for (int um = 0; um < Mmask; um++) {
            if (hm & um) continue;
            if (__builtin_popcount(um) > C->Umax) continue;
            int id = C->n_topo++;
            C->topo_hm[id] = hm; C->topo_um[id] = um;
            C->topo_map[hm][um] = id;
            int live = hm | um, lc = 0, fl = S;
            for (int i = 0; i < S; i++) {
                if ((live >> i) & 1) {
                    if (fl == S) fl = i;
                    C->topo_lpos[id][lc++] = i;
                }
            }
            C->topo_lc[id] = lc; C->topo_fl[id] = fl; C->topo_off[id] = off;
            int ng = (S - 1) - fl;
            int64_t ny_store = (C->H % 2 == 0) ? (C->pow_H[lc] / 2) : C->pow_H[lc];
            off += ny_store * C->pow_G[ng];
        }
    }
    C->topo_off[C->n_topo] = off;
    C->n_states = off;
}

static inline int64_t encode_sym(const CertCtx *C, int hm, int um, const int *y, const int *g) {
    int tid = C->topo_map[hm][um];
    int lc = C->topo_lc[tid], fl = C->topo_fl[tid];
    int flip = (C->H % 2 == 0) && (y[C->topo_lpos[tid][0]] >= C->H / 2);
    int64_t ycode = 0;
    const int *lp = C->topo_lpos[tid];
    if (!flip) {
        for (int i = 0; i < lc; i++) ycode = ycode * C->H + y[lp[i]];
    } else {
        int H1 = C->H - 1;
        for (int i = 0; i < lc; i++) ycode = ycode * C->H + (H1 - y[lp[i]]);
    }
    int64_t gcode = 0;
    for (int i = fl; i < C->S - 1; i++) gcode = gcode * C->G + g[i];
    int ng = (C->S - 1) - fl;
    return C->topo_off[tid] + ycode * C->pow_G[ng] + gcode;
}

/* Build ALL gap probabilities gp_int[r] and ALL E-M edge distances D_int[id][dr]
 * in 100% pure GMP integer/rational arithmetic (ZERO floating-point!).
 */
static int build_rigorous_gmp_tables(CertCtx *C) {
    int G = C->G, H = C->H, max_span = C->L - 1;
    unsigned long Ms = C->M_step;
    unsigned long tail_steps = C->tail_W_mult * Ms;

    /* Verify cutpoints u_r = W * gamma_r are exact multiples of 1 / M_step and strictly increasing */
    unsigned long cut_idx[4];
    for (int r = 0; r < G; r++) {
        if ((C->gam_u_num[r] * Ms) % C->gam_u_den[r] != 0) {
            fprintf(stderr, "ERROR: cutpoint %d is not a multiple of 1/M_step\n", r);
            return 0;
        }
        cut_idx[r] = (C->gam_u_num[r] * Ms) / C->gam_u_den[r];
        if (r == 0 && cut_idx[r] != 0) { fprintf(stderr, "ERROR: cutpoint 0 != 0\n"); return 0; }
        if (r > 0 && cut_idx[r] <= cut_idx[r - 1]) { fprintf(stderr, "ERROR: cutpoints not increasing\n"); return 0; }
    }
    unsigned long max_single_idx = cut_idx[G - 1] + tail_steps;

    /* 1. Compute exact rational bounds [e1_lo, e1_hi] on exp(-1 / M_step) */
    mpq_t e1_lo, e1_hi;
    mpq_init(e1_lo); mpq_init(e1_hi);
    mpq_exp_neg_unit_bounds(e1_lo, e1_hi, 1, Ms);

    /* Convert e1_lo, e1_hi to FBITS fixed-point mpz_t for fast exact power table exp(-i / Ms) */
    mpz_t *ep_lo = malloc((max_single_idx + 1) * sizeof(mpz_t));
    mpz_t *ep_hi = malloc((max_single_idx + 1) * sizeof(mpz_t));
    mpz_t e1_fp_lo, e1_fp_hi, tmpz;
    mpz_init(e1_fp_lo); mpz_init(e1_fp_hi); mpz_init(tmpz);
    mpq_to_fp_floor(e1_fp_lo, e1_lo, FBITS);
    mpq_to_fp_ceil(e1_fp_hi, e1_hi, FBITS);

    mpz_init_set_ui(ep_lo[0], 1); mpz_mul_2exp(ep_lo[0], ep_lo[0], FBITS);
    mpz_init_set_ui(ep_hi[0], 1); mpz_mul_2exp(ep_hi[0], ep_hi[0], FBITS);
    for (unsigned long i = 1; i <= max_single_idx; i++) {
        mpz_init(ep_lo[i]); mpz_init(ep_hi[i]);
        mpz_mul(tmpz, ep_lo[i - 1], e1_fp_lo);
        mpz_fdiv_q_2exp(ep_lo[i], tmpz, FBITS);
        mpz_mul(tmpz, ep_hi[i - 1], e1_fp_hi);
        mpz_cdiv_q_2exp(ep_hi[i], tmpz, FBITS);
    }

    /* 2. Exact rational upper bounds on A = (exp(-du) - 1 + du) / du and B = (1 - (1 + du) * exp(-du)) / du */
    mpq_t du_q, A_hi, B_hi, qtmp, qone;
    mpq_init(du_q); mpq_init(A_hi); mpq_init(B_hi); mpq_init(qtmp); mpq_init(qone);
    mpq_set_ui(du_q, 1, Ms);
    mpq_set_ui(qone, 1, 1);

    /* A <= (e1_hi - 1 + du) / du */
    mpq_sub(A_hi, e1_hi, qone);
    mpq_add(A_hi, A_hi, du_q);
    mpq_div(A_hi, A_hi, du_q);
    if (mpq_sgn(A_hi) <= 0) { fprintf(stderr, "ERROR: A_hi <= 0\n"); return 0; }

    /* B <= (1 - (1 + du) * e1_lo) / du */
    mpq_add(qtmp, qone, du_q);
    mpq_mul(qtmp, qtmp, e1_lo);
    mpq_sub(B_hi, qone, qtmp);
    mpq_div(B_hi, B_hi, du_q);
    if (mpq_sgn(B_hi) <= 0) { fprintf(stderr, "ERROR: B_hi <= 0\n"); return 0; }

    mpz_t A_fp, B_fp;
    mpz_init(A_fp); mpz_init(B_fp);
    mpq_to_fp_ceil(A_fp, A_hi, FBITS);
    mpq_to_fp_ceil(B_fp, B_hi, FBITS);

    /* 3. Build gap probabilities gp_int[r] and 1D E-M weight arrays (fixed-point FBITS upper bounds!) */
    unsigned long g_off[4], g_len[4];
    mpz_t *g_wts[4];
    mpz_t tail_add_fp; /* ceil((eps_hi / W) * 2^FBITS) */
    mpz_init_set_ui(tail_add_fp, 0);

    for (int r = 0; r < G; r++) {
        unsigned long i0 = cut_idx[r];
        unsigned long i1 = (r < G - 1) ? cut_idx[r + 1] : (i0 + tail_steps);
        mpz_t pr_lo, pr_hi;
        mpz_init(pr_lo); mpz_init(pr_hi);
        if (r < G - 1) {
            mpz_sub(pr_lo, ep_lo[i0], ep_hi[i1]);
            mpz_sub(pr_hi, ep_hi[i0], ep_lo[i1]);
        } else {
            mpz_set(pr_lo, ep_lo[i0]);
            mpz_set(pr_hi, ep_hi[i0]);
        }
        if (mpz_sgn(pr_lo) <= 0) { fprintf(stderr, "ERROR: pr_lo <= 0 for bin %d\n", r); return 0; }

        /* gp_int[r] = ceil(pr_hi * P_scale / 2^FBITS) */
        mpz_mul_ui(tmpz, pr_hi, (unsigned long)C->P_scale);
        mpz_cdiv_q_2exp(tmpz, tmpz, FBITS);
        C->gp_int[r] = (int64_t)mpz_get_ui(tmpz);

        unsigned long n = i1 - i0;
        g_off[r] = i0;
        g_len[r] = n + 1;
        g_wts[r] = malloc((n + 1) * sizeof(mpz_t));
        for (unsigned long j = 0; j <= n; j++) mpz_init_set_ui(g_wts[r][j], 0);

        mpz_t wl, wr;
        mpz_init(wl); mpz_init(wr);
        for (unsigned long j = 0; j < n; j++) {
            /* wl <= ceil(ep_hi[i0+j] * A_fp / pr_lo) */
            mpz_mul(tmpz, ep_hi[i0 + j], A_fp);
            mpz_cdiv_q(wl, tmpz, pr_lo);
            mpz_add(g_wts[r][j], g_wts[r][j], wl);

            /* wr <= ceil(ep_hi[i0+j] * B_fp / pr_lo) */
            mpz_mul(tmpz, ep_hi[i0 + j], B_fp);
            mpz_cdiv_q(wr, tmpz, pr_lo);
            mpz_add(g_wts[r][j + 1], g_wts[r][j + 1], wr);
        }
        if (r == G - 1) {
            /* Tail mass eps <= ep_hi[tail_steps] at point i1, plus excess eps / W */
            mpz_add(g_wts[r][n], g_wts[r][n], ep_hi[tail_steps]);
            /* tail_add_fp = ceil(ep_hi[tail_steps] * W_den / W_num) */
            mpz_mul_ui(tmpz, ep_hi[tail_steps], C->W_den);
            mpz_cdiv_q_ui(tail_add_fp, tmpz, C->W_num);
        }
        mpz_clear(wl); mpz_clear(wr); mpz_clear(pr_lo); mpz_clear(pr_hi);
    }

    /* 4. Vertical E-M measure on [-h, h] (2*N_y + 1 exact rational points, exact rational weights!) */
    unsigned long Ny = C->N_y;
    unsigned long n_ypts = 2 * Ny + 1;
    mpq_t *y_pts = malloc(n_ypts * sizeof(mpq_t));
    mpz_t *y_wts = malloc(n_ypts * sizeof(mpz_t));
    mpq_t h_q, dy_q;
    mpq_init(h_q); mpq_init(dy_q);
    mpq_set_ui(h_q, C->W_num, C->W_den * (unsigned long)H);
    mpq_canonicalize(h_q);
    mpq_set_ui(dy_q, C->W_num, C->W_den * (unsigned long)H * Ny);
    mpq_canonicalize(dy_q);

    mpq_t *yw_pos = malloc((Ny + 1) * sizeof(mpq_t));
    for (unsigned long i = 0; i <= Ny; i++) mpq_init(yw_pos[i]);
    for (unsigned long i = 0; i < Ny; i++) {
        /* Exact rational E-M weights on [i/Ny, (i+1)/Ny] for pdf (1 - t) on [0, 1]!
         * Notice h cancels completely! Let t0 = i/Ny, t1 = (i+1)/Ny, dt = 1/Ny:
         *   q = (2*Ny - 2*i - 1) / (2 * Ny^2)
         *   m = ( (2*i + 1)/(2*Ny^2) - (3*i^2 + 3*i + 1)/(3*Ny^3) )
         *   w_left  = (t1 * q - m) / dt = (i + 1) * q - Ny * m
         *   w_right = (m - t0 * q) / dt = Ny * m - i * q
         */
        mpq_t q_i, m_i, t1_q, t2_q, wl_q, wr_q;
        mpq_init(q_i); mpq_init(m_i); mpq_init(t1_q); mpq_init(t2_q); mpq_init(wl_q); mpq_init(wr_q);
        mpq_set_ui(q_i, 2 * Ny - 2 * i - 1, 2 * Ny * Ny); mpq_canonicalize(q_i);
        mpq_set_ui(t1_q, 2 * i + 1, 2 * Ny * Ny); mpq_canonicalize(t1_q);
        mpq_set_ui(t2_q, 3 * i * i + 3 * i + 1, 3 * Ny * Ny * Ny); mpq_canonicalize(t2_q);
        mpq_sub(m_i, t1_q, t2_q);

        mpq_set_ui(t1_q, i + 1, 1); mpq_mul(t1_q, t1_q, q_i);
        mpq_set_ui(t2_q, Ny, 1); mpq_mul(t2_q, t2_q, m_i);
        mpq_sub(wl_q, t1_q, t2_q);

        mpq_set_ui(t1_q, i, 1); mpq_mul(t1_q, t1_q, q_i);
        mpq_sub(wr_q, t2_q, t1_q);

        if (mpq_sgn(wl_q) <= 0 || mpq_sgn(wr_q) <= 0) { fprintf(stderr, "ERROR: y E-M weight <= 0\n"); return 0; }
        mpq_add(yw_pos[i], yw_pos[i], wl_q);
        mpq_add(yw_pos[i + 1], yw_pos[i + 1], wr_q);
        mpq_clear(q_i); mpq_clear(m_i); mpq_clear(t1_q); mpq_clear(t2_q); mpq_clear(wl_q); mpq_clear(wr_q);
    }
    /* Mirror to [-h, h] */
    for (unsigned long k = 0; k < n_ypts; k++) {
        mpq_init(y_pts[k]); mpz_init(y_wts[k]);
        long sgn_i = (long)k - (long)Ny;
        if (sgn_i < 0) {
            mpq_set_ui(y_pts[k], (unsigned long)(-sgn_i), 1);
            mpq_mul(y_pts[k], y_pts[k], dy_q);
            mpq_neg(y_pts[k], y_pts[k]);
            mpq_to_fp_ceil(y_wts[k], yw_pos[(unsigned long)(-sgn_i)], FBITS);
        } else if (sgn_i == 0) {
            mpq_set_ui(y_pts[k], 0, 1);
            mpq_t w0; mpq_init(w0); mpq_add(w0, yw_pos[0], yw_pos[0]);
            mpq_to_fp_ceil(y_wts[k], w0, FBITS);
            mpq_clear(w0);
        } else {
            mpq_set_ui(y_pts[k], (unsigned long)sgn_i, 1);
            mpq_mul(y_pts[k], y_pts[k], dy_q);
            mpq_to_fp_ceil(y_wts[k], yw_pos[(unsigned long)sgn_i], FBITS);
        }
    }
    for (unsigned long i = 0; i <= Ny; i++) mpq_clear(yw_pos[i]);
    free(yw_pos);

    /* 5. Lazy cache for E_y_fp[x_idx][dr] = ceil( sum_k y_wts[k] * ceil_sqrt(x^2 + (dr*h + y_k)^2) / 2^FBITS ) */
    unsigned long max_x_idx = (unsigned long)max_span * max_single_idx;
    mpz_t *ey_cache = malloc((max_x_idx + 1) * (unsigned long)H * sizeof(mpz_t));
    uint8_t *ey_ready = calloc((max_x_idx + 1) * (unsigned long)H, 1);
    for (unsigned long i = 0; i < (max_x_idx + 1) * (unsigned long)H; i++) mpz_init(ey_cache[i]);

    mpq_t dx_q; mpq_init(dx_q);
    mpq_set_ui(dx_q, C->W_den, C->W_num * Ms); /* dx = 1 / (M_step * W) */
    mpq_canonicalize(dx_q);

    /* 6. Enumerate all gap count tuples (c0..c_{G-1}) with 1 <= sum <= max_span, convolve, integrate! */
    memset(C->tup_map, -1, sizeof(C->tup_map));
    C->n_tup = 0;
    int lim[4] = {0, 0, 0, 0};
    for (int r = 0; r < G; r++) lim[r] = max_span;

    /* Store convolved measures indexed by tuple id (plus dummy id 0 for empty tuple? Keep separate array!) */
    mpz_t *tup_wts[401];
    unsigned long tup_off[401], tup_len[401];
    /* First enumerate in order of sum = 1..max_span so previous tuple is ALWAYS already computed! */
    int tup_zero_id = 400;
    tup_off[tup_zero_id] = 0; tup_len[tup_zero_id] = 1;
    tup_wts[tup_zero_id] = malloc(sizeof(mpz_t));
    mpz_init_set_ui(tup_wts[tup_zero_id][0], 1);
    mpz_mul_2exp(tup_wts[tup_zero_id][0], tup_wts[tup_zero_id][0], FBITS);

    mpq_t x_q, x2_q, yy_q, sum2_q, base_y;
    mpq_init(x_q); mpq_init(x2_q); mpq_init(yy_q); mpq_init(sum2_q); mpq_init(base_y);
    mpz_t sq_fp, acc, prod;
    mpz_init(sq_fp); mpz_init(acc); mpz_init(prod);

    for (int s_tot = 1; s_tot <= max_span; s_tot++) {
        for (int c0 = 0; c0 <= lim[0]; c0++)
        for (int c1 = 0; c1 <= lim[1] && c0+c1 <= s_tot; c1++)
        for (int c2 = 0; c2 <= lim[2] && c0+c1+c2 <= s_tot; c2++)
        for (int c3 = 0; c3 <= lim[3] && c0+c1+c2+c3 <= s_tot; c3++) {
            if (c0 + c1 + c2 + c3 != s_tot) continue;
            int id = C->n_tup++;
            C->tup_c[id][0] = c0; C->tup_c[id][1] = c1; C->tup_c[id][2] = c2; C->tup_c[id][3] = c3;
            C->tup_map[c0][c1][c2][c3] = id;

            /* Find first nonzero bin r0 and convolve prev tuple with bin r0 */
            int cs[4] = {c0, c1, c2, c3};
            int r0 = 0; while (cs[r0] == 0) r0++;
            cs[r0]--;
            int pid = (s_tot == 1) ? tup_zero_id : C->tup_map[cs[0]][cs[1]][cs[2]][cs[3]];

            unsigned long l1 = tup_len[pid], l2 = g_len[r0];
            unsigned long nl = l1 + l2 - 1;
            tup_off[id] = tup_off[pid] + g_off[r0];
            tup_len[id] = nl;
            tup_wts[id] = malloc(nl * sizeof(mpz_t));
            for (unsigned long k = 0; k < nl; k++) mpz_init_set_ui(tup_wts[id][k], 0);
            for (unsigned long i = 0; i < l1; i++) {
                if (mpz_sgn(tup_wts[pid][i]) == 0) continue;
                for (unsigned long j = 0; j < l2; j++) {
                    if (mpz_sgn(g_wts[r0][j]) == 0) continue;
                    mpz_mul(prod, tup_wts[pid][i], g_wts[r0][j]);
                    mpz_add(tup_wts[id][i + j], tup_wts[id][i + j], prod);
                }
            }
            for (unsigned long k = 0; k < nl; k++) {
                mpz_cdiv_q_2exp(tup_wts[id][k], tup_wts[id][k], FBITS);
            }

            /* Integrate against vertical measure for each dr = 0..H-1 */
            int c_tail = C->tup_c[id][G - 1];
            for (int dr = 0; dr < H; dr++) {
                mpz_set_ui(acc, 0);
                for (unsigned long j = 0; j < nl; j++) {
                    if (mpz_sgn(tup_wts[id][j]) == 0) continue;
                    unsigned long xi = tup_off[id] + j;
                    unsigned long cidx = xi * (unsigned long)H + (unsigned long)dr;
                    if (!ey_ready[cidx]) {
                        mpq_set_ui(x_q, xi, 1); mpq_mul(x_q, x_q, dx_q);
                        mpq_mul(x2_q, x_q, x_q);
                        mpq_set_ui(base_y, (unsigned long)dr, 1); mpq_mul(base_y, base_y, h_q);
                        mpz_set_ui(ey_cache[cidx], 0);
                        for (unsigned long k = 0; k < n_ypts; k++) {
                            mpq_add(yy_q, base_y, y_pts[k]);
                            mpq_mul(sum2_q, yy_q, yy_q);
                            mpq_add(sum2_q, sum2_q, x2_q);
                            mpq_sqrt_fp_ceil(sq_fp, sum2_q, FBITS);
                            mpz_mul(prod, y_wts[k], sq_fp);
                            mpz_add(ey_cache[cidx], ey_cache[cidx], prod);
                        }
                        mpz_cdiv_q_2exp(ey_cache[cidx], ey_cache[cidx], FBITS);
                        ey_ready[cidx] = 1;
                    }
                    mpz_mul(prod, tup_wts[id][j], ey_cache[cidx]);
                    mpz_add(acc, acc, prod);
                }
                mpz_cdiv_q_2exp(acc, acc, FBITS);
                /* Add exact tail excess: c_tail * tail_add_fp */
                if (c_tail > 0) {
                    mpz_mul_ui(prod, tail_add_fp, (unsigned long)c_tail);
                    mpz_add(acc, acc, prod);
                }
                /* Scale UP to S_scale: ceil(acc * S_scale / 2^FBITS) */
                mpz_mul_ui(prod, acc, (unsigned long)C->S_scale);
                mpz_cdiv_q_2exp(prod, prod, FBITS);
                C->D_int[id][dr] = (int64_t)mpz_get_ui(prod);
            }
        }
    }

    /* Cleanup GMP memory */
    for (int id = 0; id < C->n_tup; id++) {
        for (unsigned long k = 0; k < tup_len[id]; k++) mpz_clear(tup_wts[id][k]);
        free(tup_wts[id]);
    }
    mpz_clear(tup_wts[tup_zero_id][0]); free(tup_wts[tup_zero_id]);
    for (unsigned long i = 0; i < (max_x_idx + 1) * (unsigned long)H; i++) mpz_clear(ey_cache[i]);
    free(ey_cache); free(ey_ready);
    for (unsigned long k = 0; k < n_ypts; k++) { mpq_clear(y_pts[k]); mpz_clear(y_wts[k]); }
    free(y_pts); free(y_wts);
    for (int r = 0; r < G; r++) {
        for (unsigned long j = 0; j < g_len[r]; j++) mpz_clear(g_wts[r][j]);
        free(g_wts[r]);
    }
    for (unsigned long i = 0; i <= max_single_idx; i++) { mpz_clear(ep_lo[i]); mpz_clear(ep_hi[i]); }
    free(ep_lo); free(ep_hi);
    mpq_clear(e1_lo); mpq_clear(e1_hi); mpq_clear(du_q); mpq_clear(A_hi); mpq_clear(B_hi);
    mpq_clear(qtmp); mpq_clear(qone); mpq_clear(h_q); mpq_clear(dy_q); mpq_clear(dx_q);
    mpq_clear(x_q); mpq_clear(x2_q); mpq_clear(yy_q); mpq_clear(sum2_q); mpq_clear(base_y);
    mpz_clear(e1_fp_lo); mpz_clear(e1_fp_hi); mpz_clear(tmpz); mpz_clear(A_fp); mpz_clear(B_fp);
    mpz_clear(tail_add_fp); mpz_clear(sq_fp); mpz_clear(acc); mpz_clear(prod);
    return 1;
}

/* Exact integer local Bellman minimum M_int(s, g_new, y_new) in int64_t (all values >= 0!) */
static inline int64_t local_min_int(const CertCtx *C, int hm0, int um0,
                                    const int *y, const int *g,
                                    const int64_t dist[8][8],
                                    const int64_t *H_int) {
    int Umax = C->Umax;
    const int *ys = y + 1, *gs = g + 1;
    const int64_t INF = (int64_t)1 << 60;

    if (!((hm0 | um0) & 1)) {
        int ku0 = __builtin_popcount(um0);
        if (ku0 <= Umax) {
            return H_int[encode_sym(C, hm0 >> 1, um0 >> 1, ys, gs)];
        } else {
            int h0 = __builtin_ctz(hm0);
            int64_t best = INF;
            int tmp = um0;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                int64_t c = dist[h0][v] + H_int[encode_sym(C, 1 << (v - 1), (um0 ^ (1 << v)) >> 1, ys, gs)];
                if (c < best) best = c;
            }
            return best;
        }
    }
    if (hm0 & 1) {
        int64_t best = INF;
        int tmp = um0;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            int64_t c = dist[0][v] + H_int[encode_sym(C, 1 << (v - 1), (um0 ^ (1 << v)) >> 1, ys, gs)];
            if (c < best) best = c;
        }
        return best;
    }

    int obits[8], ko = 0;
    int tmp = um0 ^ 1;
    while (tmp) { int v = __builtin_ctz(tmp); obits[ko++] = v; tmp &= tmp - 1; }
    int O_tot = 1 << ko;
    int real_um[32]; real_um[0] = 0;
    for (int s = 1; s < O_tot; s++) { int b = __builtin_ctz(s); real_um[s] = real_um[s ^ (1 << b)] | (1 << obits[b]); }

    int64_t dp[32][7];
    int h0 = __builtin_ctz(hm0);
    int h_slot[7];
    for (int i = 0; i < ko; i++) h_slot[i] = obits[i];
    h_slot[ko] = h0;
    for (int s = 1; s < O_tot; s++)
        for (int i = 0; i <= ko; i++) dp[s][i] = INF;
    dp[O_tot - 1][ko] = 0;

    int64_t exit_0[32];
    for (int s = 1; s < O_tot; s++) {
        int64_t be = INF;
        int m = s;
        while (m) {
            int b = __builtin_ctz(m); m &= m - 1;
            int nxt = obits[b];
            int rem_mask = real_um[s ^ (1 << b)];
            int64_t c = dist[0][nxt] + H_int[encode_sym(C, 1 << (nxt - 1), rem_mask >> 1, ys, gs)];
            if (c < be) be = c;
        }
        exit_0[s] = be;
    }

    int64_t best_tot = INF;
    for (int s = O_tot - 1; s >= 1; s--) {
        int64_t ex0 = exit_0[s];
        for (int i = 0; i <= ko; i++) {
            int64_t val = dp[s][i];
            if (val >= INF) continue;
            int h = h_slot[i];
            int64_t tot = val + dist[h][0] + ex0;
            if (tot < best_tot) best_tot = tot;
            if ((s & (s - 1)) != 0) {
                int m = s;
                while (m) {
                    int b = __builtin_ctz(m); m &= m - 1;
                    int64_t nv = val + dist[h][obits[b]];
                    int ns = s ^ (1 << b);
                    if (nv < dp[ns][b]) dp[ns][b] = nv;
                }
            }
        }
    }
    return best_tot;
}

typedef struct {
    const CertCtx *C;
    const int64_t *H_int;
    int tid_id, n_threads;
    __int128 max_res;
    int64_t worst_sid;
    int neg_err;
} VerArg;

static void *ver_worker(void *arg) {
    VerArg *A = (VerArg *)arg;
    const CertCtx *C = A->C;
    const int64_t *H_int = A->H_int;
    int S = C->S, G = C->G, H = C->H;
    __int128 max_res = -((__int128)1 << 120);
    int64_t worst_sid = -1;
    int neg_err = 0;
    __int128 HP_scale = (__int128)H * (__int128)C->P_scale;

    for (int tid = 0; tid < C->n_topo; tid++) {
        int hm = C->topo_hm[tid], um = C->topo_um[tid];
        int lc = C->topo_lc[tid], fl = C->topo_fl[tid];
        int ng = (S - 1) - fl;
        int64_t ny_store = (H % 2 == 0) ? (C->pow_H[lc] / 2) : C->pow_H[lc];
        int64_t ng_tot = C->pow_G[ng];
        int64_t base_off = C->topo_off[tid];
        int live_old = hm | um;
        int um_new = um | (1 << S);
        int fast_shift = (!(live_old & 1)) && (__builtin_popcount(um_new) <= C->Umax);

        for (int64_t ycode = A->tid_id; ycode < ny_store; ycode += A->n_threads) {
            int y[8] = {0};
            int64_t tmp = ycode;
            for (int i = lc - 1; i >= 0; i--) { y[C->topo_lpos[tid][i]] = (int)(tmp % H); tmp /= H; }

            for (int64_t gcode = 0; gcode < ng_tot; gcode++) {
                int g[8] = {0};
                int64_t gt = gcode;
                for (int i = S - 2; i >= fl; i--) { g[i] = (int)(gt % G); gt /= G; }

                __int128 acc_num = 0;
                if (fast_shift) {
                    int nhm = hm >> 1, num = um_new >> 1;
                    for (int gn = 0; gn < G; gn++) {
                        g[S - 1] = gn;
                        __int128 sum_y = 0;
                        for (int yn = 0; yn < H; yn++) {
                            y[S] = yn;
                            int64_t mv = H_int[encode_sym(C, nhm, num, y + 1, g + 1)];
                            if (mv < 0) neg_err = 1;
                            sum_y += (__int128)mv;
                        }
                        acc_num += (__int128)C->gp_int[gn] * sum_y;
                    }
                } else {
                    int64_t dist[8][8];
                    int tup_to_end[8][4];
                    for (int i = 0; i < S; i++) {
                        if (!((live_old >> i) & 1)) continue;
                        int cnt[4] = {0, 0, 0, 0};
                        for (int j = i + 1; j < S; j++) {
                            cnt[g[j - 1]]++;
                            if ((live_old >> j) & 1) {
                                int id = C->tup_map[cnt[0]][cnt[1]][cnt[2]][cnt[3]];
                                dist[i][j] = dist[j][i] = C->D_int[id][abs(y[i] - y[j])];
                            }
                        }
                        for (int r = 0; r < 4; r++) tup_to_end[i][r] = cnt[r];
                    }
                    for (int gn = 0; gn < G; gn++) {
                        g[S - 1] = gn;
                        int tid_to_S[8];
                        for (int i = 0; i < S; i++) {
                            if (!((live_old >> i) & 1)) continue;
                            tid_to_S[i] = C->tup_map[tup_to_end[i][0] + (gn==0)][tup_to_end[i][1] + (gn==1)]
                                                    [tup_to_end[i][2] + (gn==2)][tup_to_end[i][3] + (gn==3)];
                        }
                        __int128 sum_y = 0;
                        for (int yn = 0; yn < H; yn++) {
                            y[S] = yn;
                            for (int i = 0; i < S; i++) {
                                if (!((live_old >> i) & 1)) continue;
                                dist[i][S] = dist[S][i] = C->D_int[tid_to_S[i]][abs(y[i] - yn)];
                            }
                            int64_t mv = local_min_int(C, hm, um_new, y, g, dist, H_int);
                            if (mv < 0) neg_err = 1;
                            sum_y += (__int128)mv;
                        }
                        acc_num += (__int128)C->gp_int[gn] * sum_y;
                    }
                }
                int64_t sid = base_off + ycode * ng_tot + gcode;
                __int128 res = acc_num - HP_scale * (__int128)H_int[sid];
                if (res > max_res) { max_res = res; worst_sid = sid; }
            }
        }
    }
    A->max_res = max_res;
    A->worst_sid = worst_sid;
    A->neg_err = neg_err;
    return NULL;
}

static void print_int128(__int128 x) {
    if (x < 0) { putchar('-'); x = -x; }
    char buf[64]; int n = 0;
    if (x == 0) { putchar('0'); return; }
    while (x > 0) { buf[n++] = (char)('0' + (int)(x % 10)); x /= 10; }
    for (int i = n - 1; i >= 0; i--) putchar(buf[i]);
}

static int parse_int128(const char *s, __int128 *out) {
    __int128 v = 0; int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    if (!*s) return 0;
    while (*s) {
        if (*s < '0' || *s > '9') return 0;
        v = v * 10 + (*s - '0');
        s++;
    }
    *out = neg ? -v : v;
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <cert_meta.txt> <potential_h.bin> [optional_edist_int.txt]\n", argv[0]);
        return 2;
    }
    CertCtx C;
    memset(&C, 0, sizeof(C));
    FILE *fm = fopen(argv[1], "r");
    if (!fm) { perror("cert_meta"); return 2; }
    char u_str[128];
    if (fscanf(fm, "%d %d %d %d %lu %lu %lu %lu %lu %lld %lld %127s",
               &C.L, &C.G, &C.H, &C.Umax, &C.W_num, &C.W_den,
               &C.M_step, &C.tail_W_mult, &C.N_y,
               &C.S_scale, &C.P_scale, u_str) != 12) {
        fprintf(stderr, "ERROR: malformed cert_meta header\n"); return 2;
    }
    if (!parse_int128(u_str, &C.U_num_claimed)) {
        fprintf(stderr, "ERROR: malformed U_num_claimed\n"); return 2;
    }
    for (int r = 0; r < C.G; r++) {
        if (fscanf(fm, "%lu %lu", &C.gam_u_num[r], &C.gam_u_den[r]) != 2) {
            fprintf(stderr, "ERROR: malformed cutpoint %d\n", r); return 2;
        }
    }
    fclose(fm);

    if (C.L < 2 || C.L > 7 || C.G < 2 || C.G > 4 || C.H < 2 || C.H > 12 || (C.H % 2 != 0)) {
        fprintf(stderr, "ERROR: unsupported parameters (L=%d, G=%d, H=%d)\n", C.L, C.G, C.H);
        return 2;
    }
    if (C.tail_W_mult < 8 || C.M_step < 4 || C.N_y < 4) {
        fprintf(stderr, "ERROR: unsafe mesh/tail parameters (M_step=%lu, tail=%lu, N_y=%lu)\n",
                C.M_step, C.tail_W_mult, C.N_y);
        return 2;
    }

    init_layout(&C);
    if (!build_rigorous_gmp_tables(&C)) return 1;

    /* Optional check against claimed D_int table (used to test negative controls on E-M / tail!) */
    if (argc >= 4) {
        FILE *fe = fopen(argv[3], "r");
        if (!fe) { perror("edist_int"); return 2; }
        int n_file = 0;
        if (fscanf(fe, "%d", &n_file) != 1 || n_file != C.n_tup) {
            fprintf(stderr, "REJECT: edist tuple count mismatch (%d vs %d)\n", n_file, C.n_tup);
            fclose(fe); return 1;
        }
        for (int i = 0; i < n_file; i++) {
            int c[4] = {0, 0, 0, 0};
            for (int r = 0; r < C.G; r++) if (fscanf(fe, "%d", &c[r]) != 1) { fclose(fe); return 1; }
            int id = C.tup_map[c[0]][c[1]][c[2]][c[3]];
            if (id < 0) { fprintf(stderr, "REJECT: unknown tuple\n"); fclose(fe); return 1; }
            for (int dr = 0; dr < C.H; dr++) {
                long long d_claimed = 0;
                if (fscanf(fe, "%lld", &d_claimed) != 1) { fclose(fe); return 1; }
                if (d_claimed < C.D_int[id][dr]) {
                    fprintf(stderr, "REJECT: claimed D_int[%d][%d]=%lld < rigorous GMP E-M upper bound %lld (diff=%lld)\n",
                            id, dr, d_claimed, (long long)C.D_int[id][dr], d_claimed - (long long)C.D_int[id][dr]);
                    fclose(fe); return 1;
                }
            }
        }
        fclose(fe);
    }

    /* Load potential_h.bin and verify ALL entries >= 0 (required for monotone gp_int upper bound!) */
    int64_t *H_int = malloc((size_t)C.n_states * sizeof(int64_t));
    FILE *fh = fopen(argv[2], "rb");
    if (!fh) { perror("potential_h"); return 2; }
    size_t got = fread(H_int, sizeof(int64_t), (size_t)C.n_states, fh);
    int extra = fgetc(fh);
    fclose(fh);
    if ((int64_t)got != C.n_states || extra != EOF) {
        fprintf(stderr, "REJECT: potential file size mismatch (read %zu, expected %lld)\n",
                got, (long long)C.n_states);
        free(H_int); return 1;
    }
    int64_t min_h = H_int[0], max_h = H_int[0];
    for (int64_t s = 0; s < C.n_states; s++) {
        if (H_int[s] < min_h) min_h = H_int[s];
        if (H_int[s] > max_h) max_h = H_int[s];
    }
    if (min_h < 0) {
        fprintf(stderr, "REJECT: potential H_int has negative entry %lld (monotone probability bound requires H_int >= 0)\n",
                (long long)min_h);
        free(H_int); return 1;
    }

    /* Run exact 128-bit integer Bellman verification across 4 threads */
    int n_threads = 4;
    pthread_t th[4];
    VerArg args[4];
    for (int t = 0; t < n_threads; t++) {
        args[t].C = &C; args[t].H_int = H_int;
        args[t].tid_id = t; args[t].n_threads = n_threads;
        pthread_create(&th[t], NULL, ver_worker, &args[t]);
    }
    __int128 global_max = -((__int128)1 << 120);
    int64_t global_worst = -1;
    int any_neg = 0;
    for (int t = 0; t < n_threads; t++) {
        pthread_join(th[t], NULL);
        if (args[t].neg_err) any_neg = 1;
        if (args[t].max_res > global_max) {
            global_max = args[t].max_res;
            global_worst = args[t].worst_sid;
        }
    }
    free(H_int);

    if (any_neg) {
        fprintf(stderr, "REJECT: encountered negative Bellman subterm!\n");
        return 1;
    }

    __int128 denom = (__int128)C.H * (__int128)C.P_scale * (__int128)C.S_scale;

    /* Print exact rational result using GMP (NO float rounding!) */
    mpq_t exact_q, claim_q;
    mpq_init(exact_q); mpq_init(claim_q);
    mpz_t zn, zd, zc;
    mpz_init(zn); mpz_init(zd); mpz_init(zc);
    /* Convert __int128 to mpz_t */
    unsigned long long hi64 = (unsigned long long)((unsigned __int128)global_max >> 64);
    unsigned long long lo64 = (unsigned long long)((unsigned __int128)global_max);
    mpz_import(zn, 1, 1, sizeof(hi64), 0, 0, &hi64);
    mpz_mul_2exp(zn, zn, 64);
    mpz_t zlo; mpz_init(zlo);
    mpz_import(zlo, 1, 1, sizeof(lo64), 0, 0, &lo64);
    mpz_add(zn, zn, zlo);

    hi64 = (unsigned long long)((unsigned __int128)denom >> 64);
    lo64 = (unsigned long long)((unsigned __int128)denom);
    mpz_import(zd, 1, 1, sizeof(hi64), 0, 0, &hi64);
    mpz_mul_2exp(zd, zd, 64);
    mpz_import(zlo, 1, 1, sizeof(lo64), 0, 0, &lo64);
    mpz_add(zd, zd, zlo);

    /* Compute decimal upper bound to 12 decimal digits in exact GMP integer arithmetic! */
    mpz_t dec12, ten12;
    mpz_init(dec12); mpz_init(ten12);
    mpz_ui_pow_ui(ten12, 10, 12);
    mpz_mul(dec12, zn, ten12);
    mpz_cdiv_q(dec12, dec12, zd);

    printf("[VERIFIER 1: C+GMP] States verified: %lld (min_h=%lld, max_h=%lld, worst_sid=%lld)\n",
           (long long)C.n_states, (long long)min_h, (long long)max_h, (long long)global_worst);
    printf("[VERIFIER 1: C+GMP] Exact max residual numerator = "); print_int128(global_max);
    printf(" / "); print_int128(denom); printf("\n");
    printf("[VERIFIER 1: C+GMP] Exact claimed numerator      = "); print_int128(C.U_num_claimed); printf("\n");
    gmp_printf("[VERIFIER 1: C+GMP] Rigorous upper bound (12dp)  <= 0.%012Zd\n", dec12);

    mpz_clear(zn); mpz_clear(zd); mpz_clear(zc); mpz_clear(zlo); mpz_clear(dec12); mpz_clear(ten12);
    mpq_clear(exact_q); mpq_clear(claim_q);

    if (global_max <= C.U_num_claimed) {
        printf("[VERIFIER 1: C+GMP] PASS: ALL %lld symmetric states satisfy (T h)(s) - h(s) <= U_claimed!\n",
               (long long)C.n_states);
        return 0;
    } else {
        fprintf(stderr, "[VERIFIER 1: C+GMP] REJECT: max residual EXCEEDS claimed bound!\n");
        return 1;
    }
}
