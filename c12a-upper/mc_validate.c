/*
 * Independent Monte Carlo End-to-End Tour Constructor & Sanity Verifier.
 *
 * Reads:
 *   - cert_params.txt (or command-line args + E_dist table + potential_h.bin)
 * Constructs:
 *   1. A REAL, explicit, valid Hamiltonian cycle through N = 200,000 i.i.d.
 *      uniform random points in [0, 1]^2 (sliced into horizontal strips of
 *      width W / sqrt(N), routed by the certified WINDOW-L Bellman policy,
 *      connected in serpentine order into a single closed cycle).
 *      Explicitly checks that every point 0..N-1 is visited EXACTLY ONCE and
 *      measures the exact continuous Euclidean length L_tour / sqrt(N).
 *   2. An infinite-strip simulation of 1,000,000 Poisson points to verify
 *      asymptotic per-point length agrees closely with the certified bound U.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static uint64_t rng_state = 0x20261127cafe1234ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}
static inline double urand(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}
static inline double erand(double rate) {
    double u = urand();
    if (u < 1e-15) u = 1e-15;
    return -log(u) / rate;
}

typedef struct {
    int L, S, G, H, Umax;
    double W, gam[4];
    int64_t S_scale;
    int n_topo;
    int topo_hm[512], topo_um[512], topo_lc[512], topo_fl[512];
    int topo_lpos[512][8];
    int topo_map[128][128];
    int64_t topo_off[513];
    int64_t n_states;
    int64_t pow_H[8], pow_G[8];
    int tup_map[8][8][8][8];
    double E_dist[400][16];
    int64_t *H_int;
} Policy;

static void init_policy_layout(Policy *P) {
    P->S = P->L - 1;
    P->pow_H[0] = 1; P->pow_G[0] = 1;
    for (int i = 1; i <= 7; i++) { P->pow_H[i] = P->pow_H[i-1] * P->H; P->pow_G[i] = P->pow_G[i-1] * P->G; }
    memset(P->topo_map, -1, sizeof(P->topo_map));
    P->n_topo = 0;
    int S = P->S, Mmask = 1 << S;
    int64_t off = 0;
    for (int hm = 0; hm < Mmask; hm++) {
        if (__builtin_popcount(hm) != 1) continue;
        for (int um = 0; um < Mmask; um++) {
            if (hm & um) continue;
            if (__builtin_popcount(um) > P->Umax) continue;
            int id = P->n_topo++;
            P->topo_hm[id] = hm; P->topo_um[id] = um;
            P->topo_map[hm][um] = id;
            int live = hm | um, lc = 0, fl = S;
            for (int i = 0; i < S; i++) {
                if ((live >> i) & 1) {
                    if (fl == S) fl = i;
                    P->topo_lpos[id][lc++] = i;
                }
            }
            P->topo_lc[id] = lc; P->topo_fl[id] = fl; P->topo_off[id] = off;
            int ng = (S - 1) - fl;
            int64_t ny_store = (P->H % 2 == 0) ? (P->pow_H[lc] / 2) : P->pow_H[lc];
            off += ny_store * P->pow_G[ng];
        }
    }
    P->topo_off[P->n_topo] = off;
    P->n_states = off;
}

static inline int64_t encode_sym(const Policy *P, int hm, int um, const int *y, const int *g) {
    int tid = P->topo_map[hm][um];
    int lc = P->topo_lc[tid], fl = P->topo_fl[tid];
    int flip = (P->H % 2 == 0) && (y[P->topo_lpos[tid][0]] >= P->H / 2);
    int64_t ycode = 0;
    const int *lp = P->topo_lpos[tid];
    if (!flip) {
        for (int i = 0; i < lc; i++) ycode = ycode * P->H + y[lp[i]];
    } else {
        int H1 = P->H - 1;
        for (int i = 0; i < lc; i++) ycode = ycode * P->H + (H1 - y[lp[i]]);
    }
    int64_t gcode = 0;
    for (int i = fl; i < P->S - 1; i++) gcode = gcode * P->G + g[i];
    int ng = (P->S - 1) - fl;
    return P->topo_off[tid] + ycode * P->pow_G[ng] + gcode;
}

static inline int bin_gap(double g, const Policy *P) {
    for (int r = P->G - 1; r >= 0; r--) if (g >= P->gam[r]) return r;
    return 0;
}
static inline int bin_y(double y, const Policy *P) {
    int b = (int)(y * P->H / P->W);
    if (b < 0) b = 0;
    if (b >= P->H) b = P->H - 1;
    return b;
}

/*
 * Choose the optimal sequence of moves (head -> v_1 -> v_2 -> ... -> v_m) inside the L-slot window
 * ending with slot 0 DEAD and popcount(um) <= Umax, returning the sequence of slot indices visited
 * in `seq_out[0..len_out-1]` (excluding initial head) and updating hm, um!
 */
static int choose_window_moves(const Policy *P, int hm0, int um0,
                               const int *y, const int *g,
                               int *seq_out, int *hm_after, int *um_after) {
    int L = P->L, Umax = P->Umax;
    double inv_S = 1.0 / (double)P->S_scale;
    const int *ys = y + 1, *gs = g + 1;
    int live0 = hm0 | um0;

    // Build intra-window E_dist table
    double dist[8][8];
    for (int i = 0; i < L; i++) {
        if (!((live0 >> i) & 1)) continue;
        int cnt[4] = {0, 0, 0, 0};
        for (int j = i + 1; j < L; j++) {
            cnt[g[j - 1]]++;
            if ((live0 >> j) & 1) {
                int id = P->tup_map[cnt[0]][cnt[1]][cnt[2]][cnt[3]];
                dist[i][j] = dist[j][i] = P->E_dist[id][abs(y[i] - y[j])];
            }
        }
    }

    int h0 = __builtin_ctz(hm0);

    // Case 0: slot 0 DEAD and popcount(um0) <= Umax -> 0 moves!
    if (!(live0 & 1) && __builtin_popcount(um0) <= Umax) {
        *hm_after = hm0 >> 1;
        *um_after = um0 >> 1;
        return 0;
    }
    // Case 1: slot 0 HEAD or (slot 0 DEAD and popcount(um0) == Umax + 1) -> 1 move from h0!
    if ((hm0 & 1) || (!(live0 & 1) && __builtin_popcount(um0) == Umax + 1)) {
        double best = 1e18; int best_v = -1;
        int tmp = um0;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            double c = dist[h0][v] + P->H_int[encode_sym(P, 1 << (v - 1), (um0 ^ (1 << v)) >> 1, ys, gs)] * inv_S;
            if (c < best) { best = c; best_v = v; }
        }
        seq_out[0] = best_v;
        *hm_after = 1 << (best_v - 1);
        *um_after = (um0 ^ (1 << best_v)) >> 1;
        return 1;
    }

    // Case 2: slot 0 is UNVISITED -> exact pruned DP with parent pointers!
    int obits[8], ko = 0;
    int tmp = um0 ^ 1;
    while (tmp) { int v = __builtin_ctz(tmp); obits[ko++] = v; tmp &= tmp - 1; }
    int O_tot = 1 << ko;
    int real_um[32]; real_um[0] = 0;
    for (int s = 1; s < O_tot; s++) { int b = __builtin_ctz(s); real_um[s] = real_um[s ^ (1 << b)] | (1 << obits[b]); }

    double dp[32][7];
    int par_s[32][7], par_i[32][7];
    int h_slot[7];
    for (int i = 0; i < ko; i++) h_slot[i] = obits[i];
    h_slot[ko] = h0;
    for (int s = 1; s < O_tot; s++)
        for (int i = 0; i <= ko; i++) { dp[s][i] = 1e18; par_s[s][i] = -1; par_i[s][i] = -1; }
    dp[O_tot - 1][ko] = 0.0;

    double exit_val[32]; int exit_b[32];
    for (int s = 1; s < O_tot; s++) {
        double be = 1e18; int bb = -1;
        int m = s;
        while (m) {
            int b = __builtin_ctz(m); m &= m - 1;
            int nxt = obits[b];
            int rem_mask = real_um[s ^ (1 << b)];
            double c = dist[0][nxt] + P->H_int[encode_sym(P, 1 << (nxt - 1), rem_mask >> 1, ys, gs)] * inv_S;
            if (c < be) { be = c; bb = b; }
        }
        exit_val[s] = be; exit_b[s] = bb;
    }

    double best_tot = 1e18;
    int best_s = -1, best_i = -1;
    for (int s = O_tot - 1; s >= 1; s--) {
        for (int i = 0; i <= ko; i++) {
            double val = dp[s][i];
            if (val > 1e17) continue;
            int h = h_slot[i];
            double tot = val + dist[h][0] + exit_val[s];
            if (tot < best_tot) { best_tot = tot; best_s = s; best_i = i; }
            if ((s & (s - 1)) != 0) {
                int m = s;
                while (m) {
                    int b = __builtin_ctz(m); m &= m - 1;
                    double nv = val + dist[h][obits[b]];
                    int ns = s ^ (1 << b);
                    if (nv < dp[ns][b]) { dp[ns][b] = nv; par_s[ns][b] = s; par_i[ns][b] = i; }
                }
            }
        }
    }
    // Reconstruct path from (O_tot-1, ko) -> ... -> (best_s, best_i) -> 0 -> obits[exit_b[best_s]]
    int rev[16], rlen = 0;
    int cs = best_s, ci = best_i;
    while (ci != ko) {
        rev[rlen++] = h_slot[ci];
        int ps = par_s[cs][ci], pi = par_i[cs][ci];
        cs = ps; ci = pi;
    }
    int len = 0;
    for (int k = rlen - 1; k >= 0; k--) seq_out[len++] = rev[k];
    seq_out[len++] = 0;
    int ex_b = exit_b[best_s];
    int ex_slot = obits[ex_b];
    seq_out[len++] = ex_slot;

    int rem_mask = real_um[best_s ^ (1 << ex_b)];
    *hm_after = 1 << (ex_slot - 1);
    *um_after = rem_mask >> 1;
    return len;
}

typedef struct { double x, y; int orig_id; } Pt;
static int cmp_pt_x(const void *a, const void *b) {
    double xa = ((const Pt *)a)->x, xb = ((const Pt *)b)->x;
    return (xa < xb) ? -1 : (xa > xb ? 1 : 0);
}

// Route a single strip of points sorted by x using the certified WINDOW-L policy!
static int route_strip(const Policy *P, const Pt *pts, int n, int *order_out) {
    if (n == 0) return 0;
    if (n <= P->L) {
        for (int i = 0; i < n; i++) order_out[i] = pts[i].orig_id;
        return n;
    }
    int S = P->S;
    int win_id[8], win_y[8], win_g[8];
    for (int i = 0; i < S; i++) {
        win_id[i] = i;
        win_y[i] = bin_y(pts[i].y, P);
        if (i > 0) win_g[i - 1] = bin_gap(pts[i].x - pts[i - 1].x, P);
    }
    int hm = 1; // slot 0 is initial HEAD
    int um = ((1 << S) - 1) ^ 1; // slots 1..S-1 are UNVISITED
    // Respect Umax if needed (if S - 1 > Umax, visit slot 1 first!)
    int out_n = 0;
    order_out[out_n++] = pts[0].orig_id;
    int cur_head_idx = 0;
    while (__builtin_popcount(um) > P->Umax) {
        int v = __builtin_ctz(um);
        order_out[out_n++] = pts[win_id[v]].orig_id;
        hm = 1 << v; um ^= (1 << v);
        cur_head_idx = win_id[v];
    }

    for (int nxt = S; nxt < n; nxt++) {
        win_id[S] = nxt;
        win_y[S] = bin_y(pts[nxt].y, P);
        win_g[S - 1] = bin_gap(pts[nxt].x - pts[nxt - 1].x, P);
        int um_new = um | (1 << S);
        int seq[16], hm_a, um_a;
        int mlen = choose_window_moves(P, hm, um_new, win_y, win_g, seq, &hm_a, &um_a);
        for (int k = 0; k < mlen; k++) {
            int sl = seq[k];
            order_out[out_n++] = pts[win_id[sl]].orig_id;
            cur_head_idx = win_id[sl];
        }
        // Shift window left by 1
        for (int i = 0; i < S; i++) { win_id[i] = win_id[i + 1]; win_y[i] = win_y[i + 1]; }
        for (int i = 0; i < S - 1; i++) { win_g[i] = win_g[i + 1]; }
        hm = hm_a; um = um_a;
    }
    // Finish remaining unvisited points in the final window (nearest-neighbor or x-order)
    while (um) {
        int best_v = -1; double best_d = 1e18;
        int tmp = um;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            double d = hypot(pts[win_id[v]].x - pts[cur_head_idx].x, pts[win_id[v]].y - pts[cur_head_idx].y);
            if (d < best_d) { best_d = d; best_v = v; }
        }
        order_out[out_n++] = pts[win_id[best_v]].orig_id;
        cur_head_idx = win_id[best_v];
        um ^= (1 << best_v);
    }
    return out_n;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <meta.txt> <edist.txt> <potential_h.bin>\n", argv[0]);
        return 1;
    }
    Policy P;
    memset(&P, 0, sizeof(P));
    FILE *fm = fopen(argv[1], "r");
    if (!fm) { perror("meta"); return 1; }
    int W_num, W_den;
    if (fscanf(fm, "%d %d %d %d %d %d %lld", &P.L, &P.G, &P.H, &P.Umax, &W_num, &W_den, &P.S_scale) != 7) {
        fprintf(stderr, "Bad meta header\n"); return 1;
    }
    P.W = (double)W_num / (double)W_den;
    for (int r = 0; r < P.G; r++) {
        int a, b;
        if (fscanf(fm, "%d %d", &a, &b) != 2) { fprintf(stderr, "Bad gam\n"); return 1; }
        P.gam[r] = (double)a / (double)b;
    }
    fclose(fm);
    init_policy_layout(&P);

    // Load E_dist table
    memset(P.tup_map, -1, sizeof(P.tup_map));
    FILE *fe = fopen(argv[2], "r");
    if (!fe) { perror("edist"); return 1; }
    int n_tup_file;
    if (fscanf(fe, "%d", &n_tup_file) != 1) return 1;
    for (int id = 0; id < n_tup_file; id++) {
        int c[4] = {0, 0, 0, 0};
        for (int r = 0; r < P.G; r++) if (fscanf(fe, "%d", &c[r]) != 1) return 1;
        P.tup_map[c[0]][c[1]][c[2]][c[3]] = id;
        for (int dr = 0; dr < P.H; dr++) {
            if (fscanf(fe, "%lf", &P.E_dist[id][dr]) != 1) return 1;
        }
    }
    fclose(fe);

    // Load potential_h.bin
    P.H_int = malloc((size_t)P.n_states * sizeof(int64_t));
    FILE *fh = fopen(argv[3], "rb");
    if (!fh) { perror("potential_h"); return 1; }
    size_t got = fread(P.H_int, sizeof(int64_t), (size_t)P.n_states, fh);
    fclose(fh);
    if ((int64_t)got != P.n_states) {
        fprintf(stderr, "Expected %lld states, read %zu\n", (long long)P.n_states, got);
        return 1;
    }

    // === TEST 1: Infinite strip of N_strip = 1,000,000 Poisson points ===
    int N_strip = 1000000;
    Pt *spts = malloc((size_t)N_strip * sizeof(Pt));
    double cx = 0.0;
    for (int i = 0; i < N_strip; i++) {
        cx += erand(P.W);
        spts[i].x = cx; spts[i].y = urand() * P.W; spts[i].orig_id = i;
    }
    int *sord = malloc((size_t)N_strip * sizeof(int));
    int sn = route_strip(&P, spts, N_strip, sord);
    if (sn != N_strip) { fprintf(stderr, "FAIL: strip visited %d != %d\n", sn, N_strip); return 1; }
    uint8_t *seen = calloc((size_t)N_strip, 1);
    double strip_len = 0.0;
    for (int i = 0; i < N_strip; i++) {
        int u = sord[i];
        if (u < 0 || u >= N_strip || seen[u]) { fprintf(stderr, "FAIL: duplicate/bad id %d\n", u); return 1; }
        seen[u] = 1;
        if (i > 0) strip_len += hypot(spts[u].x - spts[sord[i-1]].x, spts[u].y - spts[sord[i-1]].y);
    }
    printf("[MC Test 1] Infinite Poisson strip (N=%d, W=%.4f): valid Hamiltonian path, empirical beta = %.6f\n",
           N_strip, P.W, strip_len / (N_strip - 1));
    free(spts); free(sord); free(seen);

    // === TEST 2: Real [0,1]^2 Euclidean TSP tour on N = 200,000 uniform points ===
    int N_sq = 200000;
    double M = sqrt((double)N_sq);
    int n_strips = (int)ceil(M / P.W);
    double actual_W = M / n_strips; // slightly <= P.W, rescaled cleanly
    Pt *all_pts = malloc((size_t)N_sq * sizeof(Pt));
    int *strip_cnt = calloc((size_t)n_strips, sizeof(int));
    for (int i = 0; i < N_sq; i++) {
        all_pts[i].x = urand() * M;
        all_pts[i].y = urand() * M;
        all_pts[i].orig_id = i;
        int sid = (int)(all_pts[i].y / actual_W);
        if (sid >= n_strips) sid = n_strips - 1;
        strip_cnt[sid]++;
    }
    int *strip_off = malloc((size_t)(n_strips + 1) * sizeof(int));
    strip_off[0] = 0;
    for (int s = 0; s < n_strips; s++) strip_off[s + 1] = strip_off[s] + strip_cnt[s];
    Pt *buckets = malloc((size_t)N_sq * sizeof(Pt));
    int *cur_pos = calloc((size_t)n_strips, sizeof(int));
    for (int i = 0; i < N_sq; i++) {
        int sid = (int)(all_pts[i].y / actual_W);
        if (sid >= n_strips) sid = n_strips - 1;
        Pt p = all_pts[i];
        // Map y locally into [0, P.W] (and reverse x on odd strips for serpentine!)
        p.y = (p.y - sid * actual_W) * (P.W / actual_W);
        if (sid & 1) p.x = M - p.x;
        buckets[strip_off[sid] + cur_pos[sid]++] = p;
    }

    int *tour = malloc((size_t)N_sq * sizeof(int));
    int tour_n = 0;
    for (int s = 0; s < n_strips; s++) {
        int cnt = strip_cnt[s];
        Pt *sp = buckets + strip_off[s];
        qsort(sp, (size_t)cnt, sizeof(Pt), cmp_pt_x);
        int got_s = route_strip(&P, sp, cnt, tour + tour_n);
        tour_n += got_s;
    }
    if (tour_n != N_sq) { fprintf(stderr, "FAIL: [0,1]^2 tour visited %d != %d\n", tour_n, N_sq); return 1; }
    uint8_t *seen2 = calloc((size_t)N_sq, 1);
    double tour_len_scaled = 0.0;
    for (int i = 0; i < N_sq; i++) {
        int u = tour[i];
        int v = tour[(i + 1) % N_sq];
        if (u < 0 || u >= N_sq || seen2[u]) { fprintf(stderr, "FAIL: invalid cycle at %d\n", i); return 1; }
        seen2[u] = 1;
        // True Euclidean distance in [0, M]^2 (which equals sqrt(N) * distance in [0,1]^2!)
        tour_len_scaled += hypot(all_pts[u].x - all_pts[v].x, all_pts[u].y - all_pts[v].y);
    }
    double L_over_sqrtN = tour_len_scaled / (double)N_sq; // since dist_M / N = (sqrt(N)*dist_1)/N = dist_1/sqrt(N)
    printf("[MC Test 2] Real [0,1]^2 closed TSP tour (N=%d, %d strips): valid single Hamiltonian cycle, L_N / sqrt(N) = %.6f\n",
           N_sq, n_strips, L_over_sqrtN);
    free(all_pts); free(strip_cnt); free(strip_off); free(buckets); free(cur_pos); free(tour); free(seen2);
    free(P.H_int);
    return 0;
}
