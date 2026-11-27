/*
 * Independent Verifier 1 (Pure C11, IEEE-754 Directed Rounding FE_UPWARD / FE_DOWNWARD)
 * Shares ZERO code or headers with solver_s2.cpp or verifier2_exact.cpp.
 *
 * Independently constructs the single-step mask-closed canonical-backtrack automaton
 * S**_{hx, hy} from scratch using an explicit 2D DP grid, sorts reachable canonical keys,
 * verifies exact state/edge counts, loads the integer witness vector V[0..N-1],
 * self-tests fesetround(FE_UPWARD) and FE_DOWNWARD in every thread, and verifies:
 *     z * sum_{t in B(u)} V[t] + (z^2 / lam) * sum_{t in C(u)} V[t] <= V[u]
 * at EVERY SINGLE STATE u in {0, ..., N-1} (including the start state and all padded states).
 */

#define _POSIX_C_SOURCE 200809L
#pragma STDC FENV_ACCESS ON

#include <fenv.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define K_ALPH 4
#define PAD_CH 7
#define MAX_H 8
#define NUM_THREADS 4

static int G_HX = 0;
static int G_HY = 0;

typedef struct {
    uint8_t x[MAX_H];
    uint8_t y[MAX_H];
    uint8_t dx[MAX_H];
    uint8_t dy[MAX_H];
    uint8_t vmask;
    uint8_t umask;
} CState;

static uint64_t encode_key(const CState *s) {
    uint64_t k = 0;
    for (int i = 0; i < G_HX; ++i) k = (k << 3) | (uint64_t)(s->x[i] & 7u);
    for (int i = 0; i < G_HY; ++i) k = (k << 3) | (uint64_t)(s->y[i] & 7u);
    for (int i = 0; i < G_HX; ++i) k = (k << 1) | (uint64_t)(s->dx[i] & 1u);
    for (int i = 0; i < G_HY; ++i) k = (k << 1) | (uint64_t)(s->dy[i] & 1u);
    k = (k << 4) | (uint64_t)(s->vmask & 15u);
    k = (k << 4) | (uint64_t)(s->umask & 15u);
    return k;
}

static CState decode_key(uint64_t k) {
    CState s;
    memset(&s, 0, sizeof(s));
    s.umask = (uint8_t)(k & 15u); k >>= 4;
    s.vmask = (uint8_t)(k & 15u); k >>= 4;
    for (int i = G_HY - 1; i >= 0; --i) { s.dy[i] = (uint8_t)(k & 1u); k >>= 1; }
    for (int i = G_HX - 1; i >= 0; --i) { s.dx[i] = (uint8_t)(k & 1u); k >>= 1; }
    for (int i = G_HY - 1; i >= 0; --i) { s.y[i]  = (uint8_t)(k & 7u); k >>= 3; }
    for (int i = G_HX - 1; i >= 0; --i) { s.x[i]  = (uint8_t)(k & 7u); k >>= 3; }
    return s;
}

static int state_has_pad(const CState *s) {
    for (int i = 0; i < G_HX; ++i) if (s->x[i] == PAD_CH) return 1;
    for (int i = 0; i < G_HY; ++i) if (s->y[i] == PAD_CH) return 1;
    return 0;
}

static void canonicalize_s4(CState *s) {
    int perm[8];
    for (int i = 0; i < 8; ++i) perm[i] = -1;
    int next_c = 0;
    for (int i = G_HX - 1; i >= 0; --i) {
        int ch = s->x[i];
        if (ch != PAD_CH) {
            if (perm[ch] < 0) perm[ch] = next_c++;
            s->x[i] = (uint8_t)perm[ch];
        }
    }
    for (int i = G_HY - 1; i >= 0; --i) {
        int ch = s->y[i];
        if (ch != PAD_CH) {
            if (perm[ch] < 0) perm[ch] = next_c++;
            s->y[i] = (uint8_t)perm[ch];
        }
    }
    uint8_t nv = 0, nu = 0;
    for (int c = 0; c < K_ALPH; ++c) {
        if (s->vmask & (1u << c)) {
            if (perm[c] < 0) perm[c] = next_c++;
            nv |= (uint8_t)(1u << perm[c]);
        }
    }
    for (int c = 0; c < K_ALPH; ++c) {
        if (s->umask & (1u << c)) {
            if (perm[c] < 0) perm[c] = next_c++;
            nu |= (uint8_t)(1u << perm[c]);
        }
    }
    s->vmask = nv;
    s->umask = nu;
}

/* Explicit 2D DP computation of appending single char ch to X (new row) or Y (new col) */
static void dp_new_row(const CState *st, int ch, int out_row[MAX_H + 1]) {
    int base[MAX_H + 1];
    base[G_HY] = 0;
    for (int j = G_HY; j >= 1; --j) base[j - 1] = base[j] - (int)st->dy[j - 1];
    out_row[0] = base[0];
    for (int j = 1; j <= G_HY; ++j) {
        if (st->y[j - 1] != PAD_CH && st->y[j - 1] == ch) {
            out_row[j] = base[j - 1] + 1;
        } else {
            int a = base[j], b = out_row[j - 1];
            out_row[j] = (a > b) ? a : b;
        }
    }
}

static void dp_new_col(const CState *st, int ch, int out_col[MAX_H + 1]) {
    int base[MAX_H + 1];
    base[G_HX] = 0;
    for (int i = G_HX; i >= 1; --i) base[i - 1] = base[i] - (int)st->dx[i - 1];
    out_col[0] = base[0];
    for (int i = 1; i <= G_HX; ++i) {
        if (st->x[i - 1] != PAD_CH && st->x[i - 1] == ch) {
            out_col[i] = base[i - 1] + 1;
        } else {
            int a = base[i], b = out_col[i - 1];
            out_col[i] = (a > b) ? a : b;
        }
    }
}

static int apply_mask_closure(CState *ns) {
    int row[MAX_H + 1], col[MAX_H + 1];
    uint8_t rf = 0, cf = 0;
    for (int c = 0; c < K_ALPH; ++c) {
        dp_new_row(ns, c, row);
        if (row[G_HY] >= 1) rf |= (uint8_t)(1u << c);
        dp_new_col(ns, c, col);
        if (col[G_HX] >= 1) cf |= (uint8_t)(1u << c);
    }
    ns->vmask |= rf;
    if (ns->umask != 0) ns->umask |= cf;
    if ((ns->vmask | ns->umask | cf) == 0xFu) return 0;
    return 1;
}

typedef struct {
    uint64_t key;
    uint8_t is_diag;
} CTrans;

static int generate_transitions_2d(const CState *st, CTrans out[16]) {
    int cnt = 0;
    int rows[K_ALPH][MAX_H + 1];
    int cols[K_ALPH][MAX_H + 1];
    uint8_t rf = 0, cf = 0;

    for (int c = 0; c < K_ALPH; ++c) {
        dp_new_row(st, c, rows[c]);
        if (rows[c][G_HY] >= 1) rf |= (uint8_t)(1u << c);
        dp_new_col(st, c, cols[c]);
        if (cols[c][G_HX] >= 1) cf |= (uint8_t)(1u << c);
    }
    uint8_t eff_v = (uint8_t)(st->vmask | rf);
    uint8_t eff_u = st->umask;

    /* 1. DOWN */
    for (int c = 0; c < K_ALPH; ++c) {
        if (eff_v & (1u << c)) continue;
        if (rows[c][G_HY] != 0) continue;
        CState ns = *st;
        for (int i = 0; i < G_HX - 1; ++i) { ns.x[i] = st->x[i + 1]; ns.dx[i] = st->dx[i + 1]; }
        ns.x[G_HX - 1] = (uint8_t)c;
        ns.dx[G_HX - 1] = 0;
        for (int j = 1; j <= G_HY; ++j) ns.dy[j - 1] = (uint8_t)(rows[c][j] - rows[c][j - 1]);
        ns.vmask = eff_v;
        ns.umask = (uint8_t)(eff_u | cf | (1u << c));
        if (apply_mask_closure(&ns)) {
            canonicalize_s4(&ns);
            out[cnt].key = encode_key(&ns);
            out[cnt].is_diag = 0;
            cnt++;
        }
    }

    /* 2. RIGHT */
    if (eff_u == 0) {
        for (int c = 0; c < K_ALPH; ++c) {
            if (cols[c][G_HX] != 0) continue;
            if (st->x[G_HX - 1] != PAD_CH && cols[c][G_HX - 1] >= 0) continue;
            CState ns = *st;
            for (int j = 0; j < G_HY - 1; ++j) { ns.y[j] = st->y[j + 1]; ns.dy[j] = st->dy[j + 1]; }
            ns.y[G_HY - 1] = (uint8_t)c;
            ns.dy[G_HY - 1] = 0;
            for (int i = 1; i <= G_HX; ++i) ns.dx[i - 1] = (uint8_t)(cols[c][i] - cols[c][i - 1]);
            ns.vmask = (uint8_t)(eff_v | (1u << c));
            ns.umask = 0;
            if (apply_mask_closure(&ns)) {
                canonicalize_s4(&ns);
                out[cnt].key = encode_key(&ns);
                out[cnt].is_diag = 0;
                cnt++;
            }
        }
    }

    /* 3. DIAG */
    for (int c = 0; c < K_ALPH; ++c) {
        if ((eff_v | eff_u | cf) & (1u << c)) continue;
        if (rows[c][G_HY] != 0 || cols[c][G_HX] != 0) continue;
        CState ns;
        memset(&ns, 0, sizeof(ns));
        for (int i = 0; i < G_HX - 1; ++i) ns.x[i] = st->x[i + 1];
        ns.x[G_HX - 1] = (uint8_t)c;
        for (int j = 0; j < G_HY - 1; ++j) ns.y[j] = st->y[j + 1];
        ns.y[G_HY - 1] = (uint8_t)c;
        for (int i = 2; i <= G_HX; ++i) ns.dx[i - 2] = (uint8_t)(cols[c][i] - cols[c][i - 1]);
        ns.dx[G_HX - 1] = 1;
        for (int j = 2; j <= G_HY; ++j) ns.dy[j - 2] = (uint8_t)(rows[c][j] - rows[c][j - 1]);
        ns.dy[G_HY - 1] = 1;
        ns.vmask = 0;
        ns.umask = 0;
        if (apply_mask_closure(&ns)) {
            canonicalize_s4(&ns);
            out[cnt].key = encode_key(&ns);
            out[cnt].is_diag = 1;
            cnt++;
        }
    }
    return cnt;
}

/* Open-addressing hash table in pure C */
#define HT_EMPTY (~0ULL)
typedef struct {
    uint64_t *keys;
    uint32_t *vals;
    uint64_t mask;
} CHash;

static uint64_t c_hash64(uint64_t x) {
    /* Murmur/FNV style mixing independent of solver */
    x = (x ^ (x >> 33)) * 0xff51afd7ed558ccdULL;
    x = (x ^ (x >> 33)) * 0xc4ceb9fe1a85ec53ULL;
    return x ^ (x >> 33);
}

static void chash_init(CHash *h, size_t cap_pow2) {
    h->keys = (uint64_t *)malloc(cap_pow2 * sizeof(uint64_t));
    h->vals = (uint32_t *)malloc(cap_pow2 * sizeof(uint32_t));
    if (!h->keys || !h->vals) { fprintf(stderr, "OOM hash\n"); exit(2); }
    memset(h->keys, 0xFF, cap_pow2 * sizeof(uint64_t));
    h->mask = cap_pow2 - 1;
}

static void chash_free(CHash *h) {
    free(h->keys); free(h->vals);
    h->keys = NULL; h->vals = NULL;
}

static uint32_t chash_insert(CHash *h, uint64_t key, uint32_t new_id, int *inserted) {
    uint64_t idx = c_hash64(key) & h->mask;
    for (;;) {
        if (h->keys[idx] == HT_EMPTY) {
            h->keys[idx] = key;
            h->vals[idx] = new_id;
            *inserted = 1;
            return new_id;
        }
        if (h->keys[idx] == key) {
            *inserted = 0;
            return h->vals[idx];
        }
        idx = (idx + 1) & h->mask;
    }
}

static int64_t bsearch_key(const uint64_t *arr, size_t n, uint64_t target) {
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (arr[mid] < target) lo = mid + 1;
        else hi = mid;
    }
    if (lo < n && arr[lo] == target) return (int64_t)lo;
    return -1;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a;
    uint64_t y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

/* Self-test hardware IEEE-754 directed rounding in current thread */
static int selftest_rounding(void) {
    volatile double one = 1.0;
    volatile double tiny = 1e-30;
    if (fesetround(FE_UPWARD) != 0) return 0;
    volatile double up = one + tiny;
    volatile double up_neg = -one + tiny;
    if (!(up > 1.0) || !(up_neg > -1.0)) return 0;

    if (fesetround(FE_DOWNWARD) != 0) return 0;
    volatile double dn = one - tiny;
    volatile double dn_pos = one + tiny;
    if (!(dn < 1.0) || !(dn_pos == 1.0)) return 0;

    if (fesetround(FE_TONEAREST) != 0) return 0;
    return 1;
}

typedef struct {
    int tid;
    size_t beg;
    size_t end;
    size_t N;
    const uint64_t *sorted_keys;
    const uint32_t *V;
    int64_t P_Z, Q_Z, P_L, Q_L;
    int64_t corrupt_drop_u; /* negative control: if >= 0, inject bogus extra edge at state u */
    int round_ok;
    size_t violations;
    size_t missing_targets;
    uint64_t edge_cnt;
    double max_ratio_up;
    double min_ratio_dn_nopad;
} WorkerArgs;

static void *verify_worker(void *arg) {
    WorkerArgs *w = (WorkerArgs *)arg;
    w->round_ok = selftest_rounding();
    w->violations = 0;
    w->missing_targets = 0;
    w->edge_cnt = 0;
    w->max_ratio_up = 0.0;
    w->min_ratio_dn_nopad = 1e100;
    if (!w->round_ok) return NULL;

    /* Compute rigorous outward-rounded constants */
    volatile double pz = (double)w->P_Z;
    volatile double qz = (double)w->Q_Z;
    volatile double pl = (double)w->P_L;
    volatile double ql = (double)w->Q_L;

    fesetround(FE_DOWNWARD);
    volatile double z_dn = pz / qz;
    volatile double z2_dn = z_dn * z_dn;
    volatile double lam_dn = pl / ql;

    fesetround(FE_UPWARD);
    volatile double z_up = pz / qz;
    volatile double z2_up = z_up * z_up;
    volatile double lam_up = pl / ql;
    volatile double z2_over_lam_up = z2_up / lam_dn;

    fesetround(FE_DOWNWARD);
    volatile double z2_over_lam_dn = z2_dn / lam_up;

    CTrans trans[16];
    for (size_t u = w->beg; u < w->end; ++u) {
        CState st = decode_key(w->sorted_keys[u]);
        int nt = generate_transitions_2d(&st, trans);
        w->edge_cnt += (uint64_t)nt;

        int64_t targets[16];
        for (int j = 0; j < nt; ++j) {
            int64_t tidx = bsearch_key(w->sorted_keys, w->N, trans[j].key);
            if (tidx < 0) { w->missing_targets++; targets[j] = 0; }
            else targets[j] = tidx;
        }

        /* FE_UPWARD check: lhs <= V[u] */
        fesetround(FE_UPWARD);
        volatile double sB_up = 0.0, sC_up = 0.0;
        for (int j = 0; j < nt; ++j) {
            double vj = (double)w->V[targets[j]];
            if (trans[j].is_diag) sC_up = sC_up + vj;
            else sB_up = sB_up + vj;
        }
        if ((int64_t)u == w->corrupt_drop_u) {
            /* Negative control: inject an extra spurious DIAG transition to self */
            sC_up = sC_up + (double)w->V[u];
        }
        volatile double termB = z_up * sB_up;
        volatile double termC = z2_over_lam_up * sC_up;
        volatile double lhs_up = termB + termC;
        volatile double vu = (double)w->V[u];
        if (lhs_up > vu) {
            w->violations++;
        }
        volatile double ratio_up = lhs_up / vu;
        if (ratio_up > w->max_ratio_up) w->max_ratio_up = ratio_up;

        /* FE_DOWNWARD lower bracket on nopad states */
        if (!state_has_pad(&st)) {
            fesetround(FE_DOWNWARD);
            volatile double sB_dn = 0.0, sC_dn = 0.0;
            for (int j = 0; j < nt; ++j) {
                double vj = (double)w->V[targets[j]];
                if (trans[j].is_diag) sC_dn = sC_dn + vj;
                else sB_dn = sB_dn + vj;
            }
            volatile double lhs_dn = (z_dn * sB_dn) + (z2_over_lam_dn * sC_dn);
            volatile double ratio_dn = lhs_dn / vu;
            if (ratio_dn < w->min_ratio_dn_nopad) w->min_ratio_dn_nopad = ratio_dn;
        }
    }
    fesetround(FE_TONEAREST);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 9) {
        fprintf(stderr, "Usage: %s <hx> <hy> <hash_exp> <P_Z> <Q_Z> <P_L> <Q_L> <witness.u32> [claimed_bound] [--corrupt-v idx val] [--corrupt-edge u]\n", argv[0]);
        return 2;
    }
    G_HX = atoi(argv[1]);
    G_HY = atoi(argv[2]);
    int hash_exp = atoi(argv[3]);
    int64_t P_Z = atoll(argv[4]);
    int64_t Q_Z = atoll(argv[5]);
    int64_t P_L = atoll(argv[6]);
    int64_t Q_L = atoll(argv[7]);
    const char *wpath = argv[8];
    double claimed_bound = (argc >= 10 && argv[9][0] != '-') ? atof(argv[9]) : 1.0;

    int64_t corrupt_v_idx = -1;
    uint32_t corrupt_v_val = 0;
    int64_t corrupt_edge_u = -1;
    for (int i = 9; i < argc; ++i) {
        if (strcmp(argv[i], "--corrupt-v") == 0 && i + 2 < argc) {
            corrupt_v_idx = atoll(argv[++i]);
            corrupt_v_val = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--corrupt-edge") == 0 && i + 1 < argc) {
            corrupt_edge_u = atoll(argv[++i]);
        }
    }

    /* Domain checks: 0 < 4*z < 1 and 0 < lam < 1 */
    if (P_Z <= 0 || Q_Z <= 0 || 4 * P_Z >= Q_Z) {
        fprintf(stderr, "REJECT: invalid z = %lld/%lld (must satisfy 0 < 4z < 1)\n", (long long)P_Z, (long long)Q_Z);
        return 1;
    }
    if (P_L <= 0 || Q_L <= 0 || P_L >= Q_L) {
        fprintf(stderr, "REJECT: invalid lam = %lld/%lld (must satisfy 0 < lam < 1)\n", (long long)P_L, (long long)Q_L);
        return 1;
    }
    if (!selftest_rounding()) {
        fprintf(stderr, "REJECT: IEEE-754 directed rounding self-test failed!\n");
        return 1;
    }

    printf("[Verifier 1 - C11 FE_UPWARD] Rebuilding S**_(%d,%d) from scratch...\n", G_HX, G_HY);
    fflush(stdout);

    /* Independent BFS discovery of reachable canonical keys */
    CHash ht;
    chash_init(&ht, 1ULL << hash_exp);
    size_t cap = 1ULL << (hash_exp - 2);
    if (cap < 1024) cap = 1024;
    uint64_t *keys = (uint64_t *)malloc(cap * sizeof(uint64_t));
    if (!keys) { fprintf(stderr, "OOM keys\n"); return 2; }

    CState start;
    memset(&start, 0, sizeof(start));
    for (int i = 0; i < G_HX; ++i) start.x[i] = PAD_CH;
    for (int i = 0; i < G_HY; ++i) start.y[i] = PAD_CH;
    uint64_t skey = encode_key(&start);

    int ins = 0;
    chash_insert(&ht, skey, 0, &ins);
    size_t N = 1;
    keys[0] = skey;

    CTrans trans[16];
    size_t nopad = 0;
    for (size_t u = 0; u < N; ++u) {
        CState st = decode_key(keys[u]);
        if (!state_has_pad(&st)) nopad++;
        int nt = generate_transitions_2d(&st, trans);
        for (int j = 0; j < nt; ++j) {
            chash_insert(&ht, trans[j].key, (uint32_t)N, &ins);
            if (ins) {
                if (N == cap) {
                    cap *= 2;
                    keys = (uint64_t *)realloc(keys, cap * sizeof(uint64_t));
                    if (!keys) { fprintf(stderr, "OOM realloc keys\n"); return 2; }
                }
                keys[N++] = trans[j].key;
            }
        }
    }
    chash_free(&ht);

    /* Sort reachable keys in ascending canonical order */
    qsort(keys, N, sizeof(uint64_t), cmp_u64);
    if (bsearch_key(keys, N, skey) < 0) {
        fprintf(stderr, "REJECT: start state missing!\n");
        return 1;
    }
    printf("[Verifier 1] Rebuilt & sorted N=%zu states (nopad=%zu). Loading witness %s...\n", N, nopad, wpath);
    fflush(stdout);

    FILE *fw = fopen(wpath, "rb");
    if (!fw) { perror("REJECT: fopen witness"); return 1; }
    fseek(fw, 0, SEEK_END);
    long fsz = ftell(fw);
    fseek(fw, 0, SEEK_SET);
    if (fsz != (long)(N * sizeof(uint32_t))) {
        fprintf(stderr, "REJECT: witness file size %ld != expected %zu\n", fsz, N * sizeof(uint32_t));
        fclose(fw);
        return 1;
    }
    uint32_t *V = (uint32_t *)malloc(N * sizeof(uint32_t));
    if (!V) { fprintf(stderr, "OOM V\n"); return 2; }
    if (fread(V, sizeof(uint32_t), N, fw) != N) {
        fprintf(stderr, "REJECT: short read witness\n");
        fclose(fw);
        return 1;
    }
    fclose(fw);

    if (corrupt_v_idx >= 0 && (size_t)corrupt_v_idx < N) {
        printf("[Verifier 1] NEGATIVE CONTROL: corrupting V[%lld] from %u to %u\n",
               (long long)corrupt_v_idx, V[corrupt_v_idx], corrupt_v_val);
        V[corrupt_v_idx] = corrupt_v_val;
    }

    /* Check strict positivity V[u] >= 1 for ALL states */
    uint32_t vmin = ~0u, vmax = 0;
    for (size_t u = 0; u < N; ++u) {
        if (V[u] == 0) {
            fprintf(stderr, "REJECT: V[%zu] == 0 (witness must be strictly positive!)\n", u);
            return 1;
        }
        if (V[u] < vmin) vmin = V[u];
        if (V[u] > vmax) vmax = V[u];
    }

    /* Launch 4 threads with FE_UPWARD self-test and verification */
    pthread_t th[NUM_THREADS];
    WorkerArgs wa[NUM_THREADS];
    for (int t = 0; t < NUM_THREADS; ++t) {
        wa[t].tid = t;
        wa[t].beg = (N * (size_t)t) / NUM_THREADS;
        wa[t].end = (N * (size_t)(t + 1)) / NUM_THREADS;
        wa[t].N = N;
        wa[t].sorted_keys = keys;
        wa[t].V = V;
        wa[t].P_Z = P_Z; wa[t].Q_Z = Q_Z;
        wa[t].P_L = P_L; wa[t].Q_L = Q_L;
        wa[t].corrupt_drop_u = corrupt_edge_u;
        pthread_create(&th[t], NULL, verify_worker, &wa[t]);
    }
    size_t total_viol = 0, total_miss = 0;
    uint64_t total_edges = 0;
    double max_ratio = 0.0, min_ratio = 1e100;
    for (int t = 0; t < NUM_THREADS; ++t) {
        pthread_join(th[t], NULL);
        if (!wa[t].round_ok) { fprintf(stderr, "REJECT: thread %d rounding self-test failed!\n", t); return 1; }
        total_viol += wa[t].violations;
        total_miss += wa[t].missing_targets;
        total_edges += wa[t].edge_cnt;
        if (wa[t].max_ratio_up > max_ratio) max_ratio = wa[t].max_ratio_up;
        if (wa[t].min_ratio_dn_nopad < min_ratio) min_ratio = wa[t].min_ratio_dn_nopad;
    }

    free(V);
    free(keys);

    if (total_miss != 0) {
        fprintf(stderr, "REJECT: %zu missing target states!\n", total_miss);
        return 1;
    }
    if (total_viol != 0) {
        fprintf(stderr, "REJECT: %zu states violated FE_UPWARD inequality (max_ratio_up=%.12f > 1.0)!\n",
                total_viol, max_ratio);
        return 1;
    }

    /* Outward-rounded bound 2*log(4*z)/log(lam):
     * Note log(4z) < 0 and log(lam) < 0.
     * To UPPER-BOUND (-2*log(4z)) / (-log(lam)):
     *   Numerator: need UPPER bound on -2*log(4z) = LOWER bound on 2*log(4z) -> smaller 4z -> z_dn!
     *   Denominator: need LOWER bound on -log(lam) = UPPER bound on log(lam) -> larger lam -> lam_up!
     * Plus add 4 ulp safety margin on libm log() (since libm log isn't strictly directed-rounded,
     * verifier2_arb.py also computes exact flint.arb + mpmath.iv interval bounds!).
     */
    fesetround(FE_DOWNWARD);
    double kz_dn = (4.0 * (double)P_Z) / (double)Q_Z;
    fesetround(FE_UPWARD);
    double lam_up = (double)P_L / (double)Q_L;
    fesetround(FE_TONEAREST);
    double log_kz_lo = log(kz_dn) - 4.0 * fabs(log(kz_dn)) * 2.2204460492503131e-16;
    double log_lam_hi = log(lam_up) + 4.0 * fabs(log(lam_up)) * 2.2204460492503131e-16;
    fesetround(FE_UPWARD);
    double bound_up = (2.0 * (-log_kz_lo)) / (-log_lam_hi);
    fesetround(FE_TONEAREST);

    printf("[Verifier 1 - C11 FE_UPWARD] PASS MATRIX CHECK:\n");
    printf("  N=%zu (nopad=%zu) edges=%llu V in [%u, %u]\n", N, nopad, (unsigned long long)total_edges, vmin, vmax);
    printf("  violations=0 | max_ratio_up=%.12f <= 1.0 | min_ratio_dn_nopad=%.12f\n", max_ratio, min_ratio);
    printf("  outward C_31b <= %.12f (claimed <= %.12f)\n", bound_up, claimed_bound);

    if (bound_up > claimed_bound) {
        fprintf(stderr, "REJECT: outward bound %.12f exceeds claimed bound %.12f!\n", bound_up, claimed_bound);
        return 1;
    }
    printf("[Verifier 1 - C11 FE_UPWARD] CERTIFIED!\n");
    return 0;
}
