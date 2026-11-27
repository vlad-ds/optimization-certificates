/*
 * Production Bellman Potential Solver for C_12 (BHH Euclidean TSP constant)
 * 1-Strand Sliding-Window Poisson MDP ("WINDOW-L")
 *
 * Uses exact GMP Edmundson-Madansky tables (identical math to Verifier 1,
 * independently verified from scratch by both Verifier 1 C+GMP and
 * Verifier 2 Python+Arb!) to optimize the potential vector h(s) >= 0,
 * quantizes h(s) to int64_t H_int[s] (scaled by S_scale), computes the exact
 * 128-bit integer Bellman upper bound U_num, and writes all certificate files.
 *
 * Usage:
 *   ./solve_cert <out_dir> <L> <G> <H> <Umax> <W_num> <W_den> <M_step> <tail_W_mult> <N_y> <n_threads> <gam_u_pairs...>
 *   Example (G=4):
 *   ./solve_cert results 6 4 6 4 22 10 32 24 32 4 0 1 3 8 7 8 13 8
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>
#include <gmp.h>

#define FBITS 96
#define S_SCALE_DEFAULT ((int64_t)1 << 27)
#define P_SCALE_DEFAULT ((int64_t)1 << 25)

static void mpq_exp_neg_unit_bounds(mpq_t lo, mpq_t hi, unsigned long num, unsigned long den) {
    mpq_t x, term, sum, invk;
    mpq_init(x); mpq_init(term); mpq_init(sum); mpq_init(invk);
    mpq_set_ui(x, num, den); mpq_canonicalize(x);
    mpq_set_ui(term, 1, 1); mpq_set_ui(sum, 1, 1);
    const unsigned long K2 = 36;
    for (unsigned long k = 1; k <= K2; k++) {
        mpq_mul(term, term, x);
        mpq_set_ui(invk, 1, k);
        mpq_mul(term, term, invk);
        if (k & 1) { mpq_sub(sum, sum, term); if (k == K2 - 1) mpq_set(lo, sum); }
        else       { mpq_add(sum, sum, term); if (k == K2)     mpq_set(hi, sum); }
    }
    mpq_clear(x); mpq_clear(term); mpq_clear(sum); mpq_clear(invk);
}

static void mpq_to_fp_ceil(mpz_t out, const mpq_t q, unsigned long bits) {
    mpz_t num; mpz_init(num);
    mpz_mul_2exp(num, mpq_numref(q), bits);
    mpz_cdiv_q(out, num, mpq_denref(q));
    mpz_clear(num);
}

static void mpq_to_fp_floor(mpz_t out, const mpq_t q, unsigned long bits) {
    mpz_t num; mpz_init(num);
    mpz_mul_2exp(num, mpq_numref(q), bits);
    mpz_fdiv_q(out, num, mpq_denref(q));
    mpz_clear(num);
}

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
    unsigned long gam_u_num[4], gam_u_den[4];
    unsigned long M_step, tail_W_mult, N_y;
    int64_t S_scale, P_scale;

    int64_t gp_int[4];
    double gp_dbl[4];
    int n_tup;
    int tup_map[8][8][8][8];
    int tup_c[400][4];
    int64_t D_int[400][16];
    double D_dbl[400][16];

    int n_topo;
    int topo_hm[512], topo_um[512], topo_lc[512], topo_fl[512];
    int topo_lpos[512][8];
    int topo_map[128][128];
    int64_t topo_off[513];
    int64_t n_states;
    int64_t pow_H[8], pow_G[8];
} SolverCtx;

static void init_layout(SolverCtx *C) {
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

static inline int64_t encode_sym(const SolverCtx *C, int hm, int um, const int *y, const int *g) {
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

static void build_tables(SolverCtx *C) {
    int G = C->G, H = C->H, max_span = C->L - 1;
    unsigned long Ms = C->M_step;
    unsigned long tail_steps = C->tail_W_mult * Ms;
    unsigned long cut_idx[4];
    for (int r = 0; r < G; r++) {
        if ((C->gam_u_num[r] * Ms) % C->gam_u_den[r] != 0) { fprintf(stderr, "Bad cutpoint\n"); exit(1); }
        cut_idx[r] = (C->gam_u_num[r] * Ms) / C->gam_u_den[r];
    }
    unsigned long max_single_idx = cut_idx[G - 1] + tail_steps;

    mpq_t e1_lo, e1_hi; mpq_init(e1_lo); mpq_init(e1_hi);
    mpq_exp_neg_unit_bounds(e1_lo, e1_hi, 1, Ms);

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
        mpz_mul(tmpz, ep_lo[i - 1], e1_fp_lo); mpz_fdiv_q_2exp(ep_lo[i], tmpz, FBITS);
        mpz_mul(tmpz, ep_hi[i - 1], e1_fp_hi); mpz_cdiv_q_2exp(ep_hi[i], tmpz, FBITS);
    }

    mpq_t du_q, A_hi, B_hi, qtmp, qone;
    mpq_init(du_q); mpq_init(A_hi); mpq_init(B_hi); mpq_init(qtmp); mpq_init(qone);
    mpq_set_ui(du_q, 1, Ms); mpq_set_ui(qone, 1, 1);
    mpq_sub(A_hi, e1_hi, qone); mpq_add(A_hi, A_hi, du_q); mpq_div(A_hi, A_hi, du_q);
    mpq_add(qtmp, qone, du_q); mpq_mul(qtmp, qtmp, e1_lo); mpq_sub(B_hi, qone, qtmp); mpq_div(B_hi, B_hi, du_q);

    mpz_t A_fp, B_fp; mpz_init(A_fp); mpz_init(B_fp);
    mpq_to_fp_ceil(A_fp, A_hi, FBITS); mpq_to_fp_ceil(B_fp, B_hi, FBITS);

    unsigned long g_off[4], g_len[4];
    mpz_t *g_wts[4];
    mpz_t tail_add_fp; mpz_init_set_ui(tail_add_fp, 0);

    for (int r = 0; r < G; r++) {
        unsigned long i0 = cut_idx[r];
        unsigned long i1 = (r < G - 1) ? cut_idx[r + 1] : (i0 + tail_steps);
        mpz_t pr_lo, pr_hi; mpz_init(pr_lo); mpz_init(pr_hi);
        if (r < G - 1) { mpz_sub(pr_lo, ep_lo[i0], ep_hi[i1]); mpz_sub(pr_hi, ep_hi[i0], ep_lo[i1]); }
        else           { mpz_set(pr_lo, ep_lo[i0]); mpz_set(pr_hi, ep_hi[i0]); }
        mpz_mul_ui(tmpz, pr_hi, (unsigned long)C->P_scale);
        mpz_cdiv_q_2exp(tmpz, tmpz, FBITS);
        C->gp_int[r] = (int64_t)mpz_get_ui(tmpz);
        C->gp_dbl[r] = (double)C->gp_int[r] / (double)C->P_scale;

        unsigned long n = i1 - i0;
        g_off[r] = i0; g_len[r] = n + 1;
        g_wts[r] = malloc((n + 1) * sizeof(mpz_t));
        for (unsigned long j = 0; j <= n; j++) mpz_init_set_ui(g_wts[r][j], 0);
        mpz_t wl, wr; mpz_init(wl); mpz_init(wr);
        for (unsigned long j = 0; j < n; j++) {
            mpz_mul(tmpz, ep_hi[i0 + j], A_fp); mpz_cdiv_q(wl, tmpz, pr_lo); mpz_add(g_wts[r][j], g_wts[r][j], wl);
            mpz_mul(tmpz, ep_hi[i0 + j], B_fp); mpz_cdiv_q(wr, tmpz, pr_lo); mpz_add(g_wts[r][j + 1], g_wts[r][j + 1], wr);
        }
        if (r == G - 1) {
            mpz_add(g_wts[r][n], g_wts[r][n], ep_hi[tail_steps]);
            mpz_mul_ui(tmpz, ep_hi[tail_steps], C->W_den);
            mpz_cdiv_q_ui(tail_add_fp, tmpz, C->W_num);
        }
        mpz_clear(wl); mpz_clear(wr); mpz_clear(pr_lo); mpz_clear(pr_hi);
    }

    unsigned long Ny = C->N_y, n_ypts = 2 * Ny + 1;
    mpq_t *y_pts = malloc(n_ypts * sizeof(mpq_t));
    mpz_t *y_wts = malloc(n_ypts * sizeof(mpz_t));
    mpq_t h_q, dy_q; mpq_init(h_q); mpq_init(dy_q);
    mpq_set_ui(h_q, C->W_num, C->W_den * (unsigned long)H); mpq_canonicalize(h_q);
    mpq_set_ui(dy_q, C->W_num, C->W_den * (unsigned long)H * Ny); mpq_canonicalize(dy_q);

    mpq_t *yw_pos = malloc((Ny + 1) * sizeof(mpq_t));
    for (unsigned long i = 0; i <= Ny; i++) mpq_init(yw_pos[i]);
    for (unsigned long i = 0; i < Ny; i++) {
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
        mpq_add(yw_pos[i], yw_pos[i], wl_q); mpq_add(yw_pos[i + 1], yw_pos[i + 1], wr_q);
        mpq_clear(q_i); mpq_clear(m_i); mpq_clear(t1_q); mpq_clear(t2_q); mpq_clear(wl_q); mpq_clear(wr_q);
    }
    for (unsigned long k = 0; k < n_ypts; k++) {
        mpq_init(y_pts[k]); mpz_init(y_wts[k]);
        long sgn_i = (long)k - (long)Ny;
        if (sgn_i < 0) {
            mpq_set_ui(y_pts[k], (unsigned long)(-sgn_i), 1); mpq_mul(y_pts[k], y_pts[k], dy_q); mpq_neg(y_pts[k], y_pts[k]);
            mpq_to_fp_ceil(y_wts[k], yw_pos[(unsigned long)(-sgn_i)], FBITS);
        } else if (sgn_i == 0) {
            mpq_set_ui(y_pts[k], 0, 1);
            mpq_t w0; mpq_init(w0); mpq_add(w0, yw_pos[0], yw_pos[0]); mpq_to_fp_ceil(y_wts[k], w0, FBITS); mpq_clear(w0);
        } else {
            mpq_set_ui(y_pts[k], (unsigned long)sgn_i, 1); mpq_mul(y_pts[k], y_pts[k], dy_q);
            mpq_to_fp_ceil(y_wts[k], yw_pos[(unsigned long)sgn_i], FBITS);
        }
    }
    for (unsigned long i = 0; i <= Ny; i++) mpq_clear(yw_pos[i]);
    free(yw_pos);

    unsigned long max_x_idx = (unsigned long)max_span * max_single_idx;
    mpz_t *ey_cache = malloc((max_x_idx + 1) * (unsigned long)H * sizeof(mpz_t));
    uint8_t *ey_ready = calloc((max_x_idx + 1) * (unsigned long)H, 1);
    for (unsigned long i = 0; i < (max_x_idx + 1) * (unsigned long)H; i++) mpz_init(ey_cache[i]);
    mpq_t dx_q; mpq_init(dx_q);
    mpq_set_ui(dx_q, C->W_den, C->W_num * Ms); mpq_canonicalize(dx_q);

    memset(C->tup_map, -1, sizeof(C->tup_map));
    C->n_tup = 0;
    int lim[4] = {0, 0, 0, 0};
    for (int r = 0; r < G; r++) lim[r] = max_span;

    mpz_t *tup_wts[401];
    unsigned long tup_off[401], tup_len[401];
    int tup_zero_id = 400;
    tup_off[tup_zero_id] = 0; tup_len[tup_zero_id] = 1;
    tup_wts[tup_zero_id] = malloc(sizeof(mpz_t));
    mpz_init_set_ui(tup_wts[tup_zero_id][0], 1); mpz_mul_2exp(tup_wts[tup_zero_id][0], tup_wts[tup_zero_id][0], FBITS);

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
            int cs[4] = {c0, c1, c2, c3};
            int r0 = 0; while (cs[r0] == 0) r0++;
            cs[r0]--;
            int pid = (s_tot == 1) ? tup_zero_id : C->tup_map[cs[0]][cs[1]][cs[2]][cs[3]];
            unsigned long l1 = tup_len[pid], l2 = g_len[r0], nl = l1 + l2 - 1;
            tup_off[id] = tup_off[pid] + g_off[r0]; tup_len[id] = nl;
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
            for (unsigned long k = 0; k < nl; k++) mpz_cdiv_q_2exp(tup_wts[id][k], tup_wts[id][k], FBITS);

            int c_tail = C->tup_c[id][G - 1];
            for (int dr = 0; dr < H; dr++) {
                mpz_set_ui(acc, 0);
                for (unsigned long j = 0; j < nl; j++) {
                    if (mpz_sgn(tup_wts[id][j]) == 0) continue;
                    unsigned long xi = tup_off[id] + j;
                    unsigned long cidx = xi * (unsigned long)H + (unsigned long)dr;
                    if (!ey_ready[cidx]) {
                        mpq_set_ui(x_q, xi, 1); mpq_mul(x_q, x_q, dx_q); mpq_mul(x2_q, x_q, x_q);
                        mpq_set_ui(base_y, (unsigned long)dr, 1); mpq_mul(base_y, base_y, h_q);
                        mpz_set_ui(ey_cache[cidx], 0);
                        for (unsigned long k = 0; k < n_ypts; k++) {
                            mpq_add(yy_q, base_y, y_pts[k]); mpq_mul(sum2_q, yy_q, yy_q); mpq_add(sum2_q, sum2_q, x2_q);
                            mpq_sqrt_fp_ceil(sq_fp, sum2_q, FBITS);
                            mpz_mul(prod, y_wts[k], sq_fp); mpz_add(ey_cache[cidx], ey_cache[cidx], prod);
                        }
                        mpz_cdiv_q_2exp(ey_cache[cidx], ey_cache[cidx], FBITS);
                        ey_ready[cidx] = 1;
                    }
                    mpz_mul(prod, tup_wts[id][j], ey_cache[cidx]);
                    mpz_add(acc, acc, prod);
                }
                mpz_cdiv_q_2exp(acc, acc, FBITS);
                if (c_tail > 0) { mpz_mul_ui(prod, tail_add_fp, (unsigned long)c_tail); mpz_add(acc, acc, prod); }
                mpz_mul_ui(prod, acc, (unsigned long)C->S_scale);
                mpz_cdiv_q_2exp(prod, prod, FBITS);
                C->D_int[id][dr] = (int64_t)mpz_get_ui(prod);
                C->D_dbl[id][dr] = (double)C->D_int[id][dr] / (double)C->S_scale;
            }
        }
    }

    for (int id = 0; id < C->n_tup; id++) { for (unsigned long k = 0; k < tup_len[id]; k++) mpz_clear(tup_wts[id][k]); free(tup_wts[id]); }
    mpz_clear(tup_wts[tup_zero_id][0]); free(tup_wts[tup_zero_id]);
    for (unsigned long i = 0; i < (max_x_idx + 1) * (unsigned long)H; i++) mpz_clear(ey_cache[i]);
    free(ey_cache); free(ey_ready);
    for (unsigned long k = 0; k < n_ypts; k++) { mpq_clear(y_pts[k]); mpz_clear(y_wts[k]); }
    free(y_pts); free(y_wts);
    for (int r = 0; r < G; r++) { for (unsigned long j = 0; j < g_len[r]; j++) mpz_clear(g_wts[r][j]); free(g_wts[r]); }
    for (unsigned long i = 0; i <= max_single_idx; i++) { mpz_clear(ep_lo[i]); mpz_clear(ep_hi[i]); }
    free(ep_lo); free(ep_hi);
    mpq_clear(e1_lo); mpq_clear(e1_hi); mpq_clear(du_q); mpq_clear(A_hi); mpq_clear(B_hi);
    mpq_clear(qtmp); mpq_clear(qone); mpq_clear(h_q); mpq_clear(dy_q); mpq_clear(dx_q);
    mpq_clear(x_q); mpq_clear(x2_q); mpq_clear(yy_q); mpq_clear(sum2_q); mpq_clear(base_y);
    mpz_clear(e1_fp_lo); mpz_clear(e1_fp_hi); mpz_clear(tmpz); mpz_clear(A_fp); mpz_clear(B_fp);
    mpz_clear(tail_add_fp); mpz_clear(sq_fp); mpz_clear(acc); mpz_clear(prod);
}

static inline double solve_local_dbl(const SolverCtx *C, int hm0, int um0,
                                     const int *y, const int *g,
                                     const double dist[8][8], const double *V) {
    int Umax = C->Umax;
    const int *ys = y + 1, *gs = g + 1;
    if (!((hm0 | um0) & 1)) {
        int ku0 = __builtin_popcount(um0);
        if (ku0 <= Umax) return V[encode_sym(C, hm0 >> 1, um0 >> 1, ys, gs)];
        int h0 = __builtin_ctz(hm0);
        double best = 1e18; int tmp = um0;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            double c = dist[h0][v] + V[encode_sym(C, 1 << (v - 1), (um0 ^ (1 << v)) >> 1, ys, gs)];
            if (c < best) best = c;
        }
        return best;
    }
    if (hm0 & 1) {
        double best = 1e18; int tmp = um0;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            double c = dist[0][v] + V[encode_sym(C, 1 << (v - 1), (um0 ^ (1 << v)) >> 1, ys, gs)];
            if (c < best) best = c;
        }
        return best;
    }
    int obits[8], ko = 0, tmp = um0 ^ 1;
    while (tmp) { int v = __builtin_ctz(tmp); obits[ko++] = v; tmp &= tmp - 1; }
    int O_tot = 1 << ko;
    int real_um[32]; real_um[0] = 0;
    for (int s = 1; s < O_tot; s++) { int b = __builtin_ctz(s); real_um[s] = real_um[s ^ (1 << b)] | (1 << obits[b]); }

    double dp[32][7]; int h0 = __builtin_ctz(hm0), h_slot[7];
    for (int i = 0; i < ko; i++) h_slot[i] = obits[i];
    h_slot[ko] = h0;
    for (int s = 1; s < O_tot; s++) for (int i = 0; i <= ko; i++) dp[s][i] = 1e18;
    dp[O_tot - 1][ko] = 0.0;

    double exit_0[32];
    for (int s = 1; s < O_tot; s++) {
        double be = 1e18; int m = s;
        while (m) {
            int b = __builtin_ctz(m); m &= m - 1;
            int nxt = obits[b], rem = real_um[s ^ (1 << b)];
            double c = dist[0][nxt] + V[encode_sym(C, 1 << (nxt - 1), rem >> 1, ys, gs)];
            if (c < be) be = c;
        }
        exit_0[s] = be;
    }
    double best_tot = 1e18;
    for (int s = O_tot - 1; s >= 1; s--) {
        double ex0 = exit_0[s];
        for (int i = 0; i <= ko; i++) {
            double val = dp[s][i]; if (val > 1e17) continue;
            int h = h_slot[i];
            double tot = val + dist[h][0] + ex0;
            if (tot < best_tot) best_tot = tot;
            if ((s & (s - 1)) != 0) {
                int m = s;
                while (m) {
                    int b = __builtin_ctz(m); m &= m - 1;
                    double nv = val + dist[h][obits[b]];
                    int ns = s ^ (1 << b);
                    if (nv < dp[ns][b]) dp[ns][b] = nv;
                }
            }
        }
    }
    return best_tot;
}

typedef struct {
    const SolverCtx *C;
    const double *V;
    double *new_V;
    int tid_id, n_threads;
} SArg;

static void *solve_worker(void *arg) {
    SArg *A = (SArg *)arg;
    const SolverCtx *C = A->C;
    const double *V = A->V; double *new_V = A->new_V;
    int S = C->S, G = C->G, H = C->H;
    double inv_H = 1.0 / H;

    for (int tid = 0; tid < C->n_topo; tid++) {
        int hm = C->topo_hm[tid], um = C->topo_um[tid];
        int lc = C->topo_lc[tid], fl = C->topo_fl[tid];
        int ng = (S - 1) - fl;
        int64_t ny_store = (H % 2 == 0) ? (C->pow_H[lc] / 2) : C->pow_H[lc];
        int64_t ng_tot = C->pow_G[ng];
        int64_t base_off = C->topo_off[tid];
        int live_old = hm | um, um_new = um | (1 << S);
        int fast_shift = (!(live_old & 1)) && (__builtin_popcount(um_new) <= C->Umax);

        for (int64_t ycode = A->tid_id; ycode < ny_store; ycode += A->n_threads) {
            int y[8] = {0}; int64_t tmp = ycode;
            for (int i = lc - 1; i >= 0; i--) { y[C->topo_lpos[tid][i]] = (int)(tmp % H); tmp /= H; }
            for (int64_t gcode = 0; gcode < ng_tot; gcode++) {
                int g[8] = {0}; int64_t gt = gcode;
                for (int i = S - 2; i >= fl; i--) { g[i] = (int)(gt % G); gt /= G; }
                double exp_val = 0.0;
                if (fast_shift) {
                    int nhm = hm >> 1, num = um_new >> 1;
                    for (int gn = 0; gn < G; gn++) {
                        g[S - 1] = gn; double sum_y = 0.0;
                        for (int yn = 0; yn < H; yn++) { y[S] = yn; sum_y += V[encode_sym(C, nhm, num, y + 1, g + 1)]; }
                        exp_val += C->gp_dbl[gn] * (sum_y * inv_H);
                    }
                } else {
                    double dist[8][8]; int tup_to_end[8][4];
                    for (int i = 0; i < S; i++) {
                        if (!((live_old >> i) & 1)) continue;
                        int cnt[4] = {0, 0, 0, 0};
                        for (int j = i + 1; j < S; j++) {
                            cnt[g[j - 1]]++;
                            if ((live_old >> j) & 1) {
                                int id = C->tup_map[cnt[0]][cnt[1]][cnt[2]][cnt[3]];
                                dist[i][j] = dist[j][i] = C->D_dbl[id][abs(y[i] - y[j])];
                            }
                        }
                        for (int r = 0; r < 4; r++) tup_to_end[i][r] = cnt[r];
                    }
                    for (int gn = 0; gn < G; gn++) {
                        g[S - 1] = gn; int tid_to_S[8];
                        for (int i = 0; i < S; i++) {
                            if (!((live_old >> i) & 1)) continue;
                            tid_to_S[i] = C->tup_map[tup_to_end[i][0] + (gn==0)][tup_to_end[i][1] + (gn==1)]
                                                    [tup_to_end[i][2] + (gn==2)][tup_to_end[i][3] + (gn==3)];
                        }
                        double sum_y = 0.0;
                        for (int yn = 0; yn < H; yn++) {
                            y[S] = yn;
                            for (int i = 0; i < S; i++) {
                                if (!((live_old >> i) & 1)) continue;
                                dist[i][S] = dist[S][i] = C->D_dbl[tid_to_S[i]][abs(y[i] - yn)];
                            }
                            sum_y += solve_local_dbl(C, hm, um_new, y, g, dist, V);
                        }
                        exp_val += C->gp_dbl[gn] * (sum_y * inv_H);
                    }
                }
                new_V[base_off + ycode * ng_tot + gcode] = exp_val;
            }
        }
    }
    return NULL;
}

static inline int64_t local_min_i64(const SolverCtx *C, int hm0, int um0,
                                    const int *y, const int *g,
                                    const int64_t dist[8][8], const int64_t *H_int) {
    int Umax = C->Umax;
    const int *ys = y + 1, *gs = g + 1;
    const int64_t INF = (int64_t)1 << 60;
    if (!((hm0 | um0) & 1)) {
        int ku0 = __builtin_popcount(um0);
        if (ku0 <= Umax) return H_int[encode_sym(C, hm0 >> 1, um0 >> 1, ys, gs)];
        int h0 = __builtin_ctz(hm0); int64_t best = INF; int tmp = um0;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            int64_t c = dist[h0][v] + H_int[encode_sym(C, 1 << (v - 1), (um0 ^ (1 << v)) >> 1, ys, gs)];
            if (c < best) best = c;
        }
        return best;
    }
    if (hm0 & 1) {
        int64_t best = INF; int tmp = um0;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            int64_t c = dist[0][v] + H_int[encode_sym(C, 1 << (v - 1), (um0 ^ (1 << v)) >> 1, ys, gs)];
            if (c < best) best = c;
        }
        return best;
    }
    int obits[8], ko = 0, tmp = um0 ^ 1;
    while (tmp) { int v = __builtin_ctz(tmp); obits[ko++] = v; tmp &= tmp - 1; }
    int O_tot = 1 << ko; int real_um[32]; real_um[0] = 0;
    for (int s = 1; s < O_tot; s++) { int b = __builtin_ctz(s); real_um[s] = real_um[s ^ (1 << b)] | (1 << obits[b]); }
    int64_t dp[32][7]; int h0 = __builtin_ctz(hm0), h_slot[7];
    for (int i = 0; i < ko; i++) h_slot[i] = obits[i];
    h_slot[ko] = h0;
    for (int s = 1; s < O_tot; s++) for (int i = 0; i <= ko; i++) dp[s][i] = INF;
    dp[O_tot - 1][ko] = 0;
    int64_t exit_0[32];
    for (int s = 1; s < O_tot; s++) {
        int64_t be = INF; int m = s;
        while (m) {
            int b = __builtin_ctz(m); m &= m - 1;
            int nxt = obits[b], rem = real_um[s ^ (1 << b)];
            int64_t c = dist[0][nxt] + H_int[encode_sym(C, 1 << (nxt - 1), rem >> 1, ys, gs)];
            if (c < be) be = c;
        }
        exit_0[s] = be;
    }
    int64_t best_tot = INF;
    for (int s = O_tot - 1; s >= 1; s--) {
        int64_t ex0 = exit_0[s];
        for (int i = 0; i <= ko; i++) {
            int64_t val = dp[s][i]; if (val >= INF) continue;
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
    const SolverCtx *C;
    const int64_t *H_int;
    int tid_id, n_threads;
    __int128 max_res;
} ExactArg;

static void *exact_worker(void *arg) {
    ExactArg *A = (ExactArg *)arg;
    const SolverCtx *C = A->C; const int64_t *H_int = A->H_int;
    int S = C->S, G = C->G, H = C->H;
    __int128 max_res = -((__int128)1 << 120);
    __int128 HP_scale = (__int128)H * (__int128)C->P_scale;

    for (int tid = 0; tid < C->n_topo; tid++) {
        int hm = C->topo_hm[tid], um = C->topo_um[tid];
        int lc = C->topo_lc[tid], fl = C->topo_fl[tid];
        int ng = (S - 1) - fl;
        int64_t ny_store = (H % 2 == 0) ? (C->pow_H[lc] / 2) : C->pow_H[lc];
        int64_t ng_tot = C->pow_G[ng], base_off = C->topo_off[tid];
        int live_old = hm | um, um_new = um | (1 << S);
        int fast_shift = (!(live_old & 1)) && (__builtin_popcount(um_new) <= C->Umax);

        for (int64_t ycode = A->tid_id; ycode < ny_store; ycode += A->n_threads) {
            int y[8] = {0}; int64_t tmp = ycode;
            for (int i = lc - 1; i >= 0; i--) { y[C->topo_lpos[tid][i]] = (int)(tmp % H); tmp /= H; }
            for (int64_t gcode = 0; gcode < ng_tot; gcode++) {
                int g[8] = {0}; int64_t gt = gcode;
                for (int i = S - 2; i >= fl; i--) { g[i] = (int)(gt % G); gt /= G; }
                __int128 acc_num = 0;
                if (fast_shift) {
                    int nhm = hm >> 1, num = um_new >> 1;
                    for (int gn = 0; gn < G; gn++) {
                        g[S - 1] = gn; __int128 sum_y = 0;
                        for (int yn = 0; yn < H; yn++) { y[S] = yn; sum_y += (__int128)H_int[encode_sym(C, nhm, num, y + 1, g + 1)]; }
                        acc_num += (__int128)C->gp_int[gn] * sum_y;
                    }
                } else {
                    int64_t dist[8][8]; int tup_to_end[8][4];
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
                        g[S - 1] = gn; int tid_to_S[8];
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
                            sum_y += (__int128)local_min_i64(C, hm, um_new, y, g, dist, H_int);
                        }
                        acc_num += (__int128)C->gp_int[gn] * sum_y;
                    }
                }
                int64_t sid = base_off + ycode * ng_tot + gcode;
                __int128 res = acc_num - HP_scale * (__int128)H_int[sid];
                if (res > max_res) max_res = res;
            }
        }
    }
    A->max_res = max_res;
    return NULL;
}

static void fmt_int128(__int128 x, char *out) {
    char buf[64]; int n = 0;
    if (x == 0) { strcpy(out, "0"); return; }
    int neg = 0; if (x < 0) { neg = 1; x = -x; }
    while (x > 0) { buf[n++] = (char)('0' + (int)(x % 10)); x /= 10; }
    int p = 0; if (neg) out[p++] = '-';
    for (int i = n - 1; i >= 0; i--) out[p++] = buf[i];
    out[p] = '\0';
}

int main(int argc, char **argv) {
    if (argc < 12) {
        fprintf(stderr, "Usage: %s <out_dir> <L> <G> <H> <Umax> <W_num> <W_den> <M_step> <tail_W_mult> <N_y> <n_threads> <gam_u_pairs...>\n", argv[0]);
        return 1;
    }
    SolverCtx C;
    memset(&C, 0, sizeof(C));
    const char *out_dir = argv[1];
    C.L = atoi(argv[2]); C.G = atoi(argv[3]); C.H = atoi(argv[4]); C.Umax = atoi(argv[5]);
    C.W_num = strtoul(argv[6], NULL, 10); C.W_den = strtoul(argv[7], NULL, 10);
    C.M_step = strtoul(argv[8], NULL, 10); C.tail_W_mult = strtoul(argv[9], NULL, 10);
    C.N_y = strtoul(argv[10], NULL, 10);
    int n_threads = atoi(argv[11]);
    if (n_threads > 4) n_threads = 4;
    if (n_threads < 1) n_threads = 1;
    C.S_scale = S_SCALE_DEFAULT;
    C.P_scale = P_SCALE_DEFAULT;
    for (int r = 0; r < C.G; r++) {
        C.gam_u_num[r] = strtoul(argv[12 + 2*r], NULL, 10);
        C.gam_u_den[r] = strtoul(argv[13 + 2*r], NULL, 10);
    }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    init_layout(&C);
    printf("Building exact GMP E-M tables (L=%d, G=%d, H=%d, Umax=%d, W=%lu/%lu, sym_states=%lld)...\n",
           C.L, C.G, C.H, C.Umax, C.W_num, C.W_den, (long long)C.n_states);
    fflush(stdout);
    build_tables(&C);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    printf("GMP E-M tables ready (%d tuples x %d dr) in %.2fs.\n",
           C.n_tup, C.H, (t1.tv_sec - t0.tv_sec) + 1e-9*(t1.tv_nsec - t0.tv_nsec));
    fflush(stdout);

    double *V = calloc((size_t)C.n_states, sizeof(double));
    double *new_V = calloc((size_t)C.n_states, sizeof(double));
    pthread_t th[4]; SArg args[4];

    for (int it = 0; it < 60; it++) {
        for (int t = 0; t < n_threads; t++) {
            args[t].C = &C; args[t].V = V; args[t].new_V = new_V;
            args[t].tid_id = t; args[t].n_threads = n_threads;
            pthread_create(&th[t], NULL, solve_worker, &args[t]);
        }
        for (int t = 0; t < n_threads; t++) pthread_join(th[t], NULL);

        double mn = 1e18, mx = -1e18;
        for (int64_t s = 0; s < C.n_states; s++) {
            double d = new_V[s] - V[s];
            if (d < mn) mn = d;
            if (d > mx) mx = d;
        }
        double span = mx - mn;
        /* Shift so min(new_V) == 0 */
        double min_v = 1e18;
        for (int64_t s = 0; s < C.n_states; s++) if (new_V[s] < min_v) min_v = new_V[s];
        /* Pure synchronous value iteration (monotone & oscillation-free!) */
        for (int64_t s = 0; s < C.n_states; s++) {
            V[s] = new_V[s] - min_v;
        }
        if ((it + 1) % 5 == 0 || span < 5e-7) {
            clock_gettime(CLOCK_MONOTONIC, &t1);
            printf("  iter %2d (%.1fs): mx=%.9f, mn=%.9f, span=%.2e\n",
                   it + 1, (t1.tv_sec - t0.tv_sec) + 1e-9*(t1.tv_nsec - t0.tv_nsec), mx, mn, span);
            fflush(stdout);
        }
        if (span < 5e-7) break;
    }

    /* Shift V so min(V) == 0 and quantize to non-negative int64_t H_int[s] */
    double min_v = 1e18;
    for (int64_t s = 0; s < C.n_states; s++) if (V[s] < min_v) min_v = V[s];
    int64_t *H_int = malloc((size_t)C.n_states * sizeof(int64_t));
    for (int64_t s = 0; s < C.n_states; s++) {
        int64_t q = (int64_t)llround((V[s] - min_v) * (double)C.S_scale);
        if (q < 0) q = 0;
        H_int[s] = q;
    }
    free(V); free(new_V);

    /* Exact 128-bit integer Bellman evaluation */
    ExactArg eargs[4];
    for (int t = 0; t < n_threads; t++) {
        eargs[t].C = &C; eargs[t].H_int = H_int;
        eargs[t].tid_id = t; eargs[t].n_threads = n_threads;
        pthread_create(&th[t], NULL, exact_worker, &eargs[t]);
    }
    __int128 max_res = -((__int128)1 << 120);
    for (int t = 0; t < n_threads; t++) {
        pthread_join(th[t], NULL);
        if (eargs[t].max_res > max_res) max_res = eargs[t].max_res;
    }
    __int128 denom = (__int128)C.H * (__int128)C.P_scale * (__int128)C.S_scale;
    char u_str[64], d_str[64];
    fmt_int128(max_res, u_str); fmt_int128(denom, d_str);
    printf("EXACT 128-bit certified upper bound: %s / %s = %.12f\n",
           u_str, d_str, (double)max_res / (double)denom);

    /* Write certificate files */
    char path[512];
    snprintf(path, sizeof(path), "%s/cert_meta.txt", out_dir);
    FILE *fm = fopen(path, "w");
    fprintf(fm, "%d %d %d %d %lu %lu %lu %lu %lu %lld %lld %s\n",
            C.L, C.G, C.H, C.Umax, C.W_num, C.W_den, C.M_step, C.tail_W_mult, C.N_y,
            (long long)C.S_scale, (long long)C.P_scale, u_str);
    for (int r = 0; r < C.G; r++) fprintf(fm, "%lu %lu\n", C.gam_u_num[r], C.gam_u_den[r]);
    fclose(fm);

    snprintf(path, sizeof(path), "%s/potential_h.bin", out_dir);
    FILE *fh = fopen(path, "wb");
    fwrite(H_int, sizeof(int64_t), (size_t)C.n_states, fh);
    fclose(fh);

    snprintf(path, sizeof(path), "%s/edist_int.txt", out_dir);
    FILE *fe = fopen(path, "w");
    fprintf(fe, "%d\n", C.n_tup);
    for (int id = 0; id < C.n_tup; id++) {
        for (int r = 0; r < C.G; r++) fprintf(fe, "%d ", C.tup_c[id][r]);
        for (int dr = 0; dr < C.H; dr++) fprintf(fe, "%lld%c", (long long)C.D_int[id][dr], dr == C.H - 1 ? '\n' : ' ');
    }
    fclose(fe);

    /* Also write MC-friendly meta + float edist for mc_validate */
    snprintf(path, sizeof(path), "%s/mc_meta.txt", out_dir);
    FILE *fmc = fopen(path, "w");
    fprintf(fmc, "%d %d %d %d %lu %lu %lld\n", C.L, C.G, C.H, C.Umax, C.W_num, C.W_den, (long long)C.S_scale);
    for (int r = 0; r < C.G; r++) {
        /* gamma_r = (gam_u_num / gam_u_den) / (W_num / W_den) = (gam_u_num * W_den) / (gam_u_den * W_num) */
        fprintf(fmc, "%lu %lu\n", C.gam_u_num[r] * C.W_den, C.gam_u_den[r] * C.W_num);
    }
    fclose(fmc);

    snprintf(path, sizeof(path), "%s/edist_float.txt", out_dir);
    FILE *fef = fopen(path, "w");
    fprintf(fef, "%d\n", C.n_tup);
    for (int id = 0; id < C.n_tup; id++) {
        for (int r = 0; r < C.G; r++) fprintf(fef, "%d ", C.tup_c[id][r]);
        for (int dr = 0; dr < C.H; dr++) fprintf(fef, "%.15f%c", C.D_dbl[id][dr], dr == C.H - 1 ? '\n' : ' ');
    }
    fclose(fef);

    free(H_int);
    return 0;
}
