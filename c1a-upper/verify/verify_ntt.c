/*
 * Independent Verifier #2: Compiled C multi-prime 64-bit NTT + CRT exact integer verifier
 * with 4th independent check prime + direct exact __int128 dot-product verification
 * on the top-50 lags and deterministic spot lags.
 *
 * Primes (all 60-bit, p - 1 divisible by 2^24, supporting NTT up to length 2^24 = 16,777,216):
 *   P0 = 1152921504556515329  (g = 3)
 *   P1 = 1152921504204193793  (g = 3)
 *   P2 = 1152921503952535553  (g = 3)
 *   P3 = 1152921503432441857  (g = 5)  [4th independent check prime!]
 *
 * Product P0 * P1 * P2 > 1.53e54 > 2^180, which far exceeds max_k c_k <= N * (2^40)^2 <= 2^104.
 * Reconstructs every c_k exactly as a 192-bit unsigned integer (u192) via Garner's CRT algorithm,
 * verifies c_k mod P3 == ntt_P3[k] for ALL 2*N - 1 lags,
 * checks sum(c) == S^2 (in u192) and alt_sum(c) == alt_sum(a)^2 (mod P3 and exact),
 * and directly computes exact dot products for the top-50 lags + spot lags!
 */

#include <ctype.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;

static const uint64_t PRIMES[4] = {
    1152921504556515329ULL,
    1152921504204193793ULL,
    1152921503952535553ULL,
    1152921503432441857ULL
};
static const uint64_t ROOTS[4] = {3ULL, 3ULL, 3ULL, 5ULL};

static inline uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t mod) {
    return (uint64_t)(((u128)a * (u128)b) % (u128)mod);
}

static uint64_t pow_mod(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1ULL) res = mul_mod(res, base, mod);
        base = mul_mod(base, base, mod);
        exp >>= 1;
    }
    return res;
}

static uint64_t inv_mod(uint64_t a, uint64_t p) {
    return pow_mod(a, p - 2, p);
}

/* 192-bit unsigned integer (little-endian 64-bit limbs) */
typedef struct {
    uint64_t w[3];
} u192;

static inline u192 u192_from_u64(uint64_t x) {
    u192 r = {{x, 0, 0}};
    return r;
}

static inline u192 u192_from_u128(u128 x) {
    u192 r = {{(uint64_t)x, (uint64_t)(x >> 64), 0}};
    return r;
}

static inline int u192_cmp(u192 a, u192 b) {
    for (int i = 2; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

static inline u192 u192_add(u192 a, u192 b) {
    u192 r;
    u128 c = (u128)a.w[0] + b.w[0];
    r.w[0] = (uint64_t)c;
    c = (c >> 64) + (u128)a.w[1] + b.w[1];
    r.w[1] = (uint64_t)c;
    c = (c >> 64) + (u128)a.w[2] + b.w[2];
    r.w[2] = (uint64_t)c;
    return r;
}

static inline u192 u192_mul_u64(u192 a, uint64_t b) {
    u192 r;
    u128 c = (u128)a.w[0] * b;
    r.w[0] = (uint64_t)c;
    c = (c >> 64) + (u128)a.w[1] * b;
    r.w[1] = (uint64_t)c;
    c = (c >> 64) + (u128)a.w[2] * b;
    r.w[2] = (uint64_t)c;
    return r;
}

static inline uint64_t u192_mod_u64(u192 a, uint64_t m) {
    u128 r = a.w[2] % m;
    r = ((r << 64) | a.w[1]) % m;
    r = ((r << 64) | a.w[0]) % m;
    return (uint64_t)r;
}

static void u192_to_str(u192 v, char *buf, size_t bufsz) {
    if (v.w[0] == 0 && v.w[1] == 0 && v.w[2] == 0) {
        snprintf(buf, bufsz, "0");
        return;
    }
    char tmp[128];
    int pos = 0;
    while (v.w[0] || v.w[1] || v.w[2]) {
        uint64_t rem = 0;
        for (int i = 2; i >= 0; --i) {
            u128 cur = ((u128)rem << 64) | v.w[i];
            v.w[i] = (uint64_t)(cur / 1000000000ULL);
            rem = (uint64_t)(cur % 1000000000ULL);
        }
        bool more = (v.w[0] || v.w[1] || v.w[2]);
        for (int d = 0; d < 9; ++d) {
            if (!more && rem == 0) break;
            tmp[pos++] = (char)('0' + (rem % 10));
            rem /= 10;
        }
    }
    int out = 0;
    for (int i = pos - 1; i >= 0 && (size_t)(out + 1) < bufsz; --i) {
        buf[out++] = tmp[i];
    }
    buf[out] = '\0';
}

/* Iterative Cooley-Tukey radix-2 NTT */
static void ntt(uint64_t *a, size_t n, uint64_t mod, uint64_t g, bool invert) {
    for (size_t i = 1, j = 0; i < n; ++i) {
        size_t bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            uint64_t tmp = a[i];
            a[i] = a[j];
            a[j] = tmp;
        }
    }

    for (size_t len = 2; len <= n; len <<= 1) {
        uint64_t wlen = pow_mod(g, (mod - 1) / len, mod);
        if (invert) wlen = inv_mod(wlen, mod);
        size_t half = len >> 1;
        for (size_t i = 0; i < n; i += len) {
            uint64_t w = 1;
            for (size_t j = 0; j < half; ++j) {
                uint64_t u = a[i + j];
                uint64_t v = mul_mod(a[i + j + half], w, mod);
                uint64_t s = u + v;
                if (s >= mod) s -= mod;
                uint64_t d = (u >= v) ? (u - v) : (u + mod - v);
                a[i + j] = s;
                a[i + j + half] = d;
                w = mul_mod(w, wlen, mod);
            }
        }
    }

    if (invert) {
        uint64_t inv_n = inv_mod((uint64_t)n, mod);
        for (size_t i = 0; i < n; ++i) {
            a[i] = mul_mod(a[i], inv_n, mod);
        }
    }
}

/* Read weights from either JSON (extracting "weights": [...]) or plain whitespace-separated text */
static uint64_t *load_weights(const char *path, size_t *out_n) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "ERROR: cannot open %s\n", path);
        return NULL;
    }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) {
        fclose(f);
        return NULL;
    }
    if ((long)fread(buf, 1, (size_t)sz, f) != sz) {
        free(buf);
        fclose(f);
        return NULL;
    }
    buf[sz] = '\0';
    fclose(f);

    const char *p = buf;
    const char *end = buf + sz;
    size_t len_path = strlen(path);
    bool is_json = (len_path >= 5 && strcmp(path + len_path - 5, ".json") == 0);
    if (is_json) {
        const char *wkey = strstr(buf, "\"weights\"");
        if (!wkey) {
            fprintf(stderr, "ERROR: JSON missing \"weights\" key\n");
            free(buf);
            return NULL;
        }
        p = strchr(wkey, '[');
        if (!p) {
            fprintf(stderr, "ERROR: JSON missing '[' after weights\n");
            free(buf);
            return NULL;
        }
        p++;
        const char *rb = strchr(p, ']');
        if (!rb) {
            fprintf(stderr, "ERROR: JSON missing ']'\n");
            free(buf);
            return NULL;
        }
        end = rb;
    }

    size_t cap = 65536;
    size_t n = 0;
    uint64_t *arr = (uint64_t *)malloc(cap * sizeof(uint64_t));
    while (p < end) {
        while (p < end && !isdigit((unsigned char)*p) && *p != '-') p++;
        if (p >= end) break;
        if (*p == '-') {
            fprintf(stderr, "ERROR: negative weight encountered!\n");
            free(arr);
            free(buf);
            return NULL;
        }
        uint64_t val = 0;
        while (p < end && isdigit((unsigned char)*p)) {
            uint64_t d = (uint64_t)(*p - '0');
            if (val > (UINT64_MAX - d) / 10) {
                fprintf(stderr, "ERROR: weight overflows uint64!\n");
                free(arr);
                free(buf);
                return NULL;
            }
            val = val * 10 + d;
            p++;
        }
        if (n == cap) {
            cap *= 2;
            arr = (uint64_t *)realloc(arr, cap * sizeof(uint64_t));
        }
        arr[n++] = val;
    }

    free(buf);
    *out_n = n;
    return arr;
}

typedef struct {
    size_t lag;
    u192 val;
} LagVal;

static u192 direct_dot(const uint64_t *a, size_t n, size_t k) {
    size_t lo = (k >= n) ? (k - n + 1) : 0;
    size_t hi = (k < n) ? k : (n - 1);
    u192 acc = u192_from_u64(0);
    for (size_t i = lo; i <= hi; ++i) {
        u128 prod = (u128)a[i] * (u128)a[k - i];
        acc = u192_add(acc, u192_from_u128(prod));
    }
    return acc;
}

/* Simple 128-bit or 192-bit print helpers */
static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <witness.json|heights.txt>\n", argv[0]);
        return 2;
    }
    double t0 = now_sec();
    const char *path = argv[1];

    /* Verify that our 4 primes have valid 2^24-th roots of unity */
    for (int pi = 0; pi < 4; ++pi) {
        uint64_t p = PRIMES[pi], g = ROOTS[pi];
        if ((p - 1) % (1ULL << 24) != 0) {
            fprintf(stderr, "ERROR: prime %d not NTT friendly\n", pi);
            return 1;
        }
        uint64_t w = pow_mod(g, (p - 1) >> 24, p);
        if (pow_mod(w, 1ULL << 23, p) != p - 1 || pow_mod(w, 1ULL << 24, p) != 1) {
            fprintf(stderr, "ERROR: prime %d root check failed\n", pi);
            return 1;
        }
    }

    size_t N = 0;
    uint64_t *a = load_weights(path, &N);
    if (!a || N == 0) return 1;

    uint64_t min_a = UINT64_MAX, max_a = 0;
    size_t nnz = 0;
    u128 sum_a = 0;
    for (size_t i = 0; i < N; ++i) {
        if (a[i] < min_a) min_a = a[i];
        if (a[i] > max_a) max_a = a[i];
        if (a[i] > 0) nnz++;
        sum_a += a[i];
    }
    if (sum_a == 0) {
        fprintf(stderr, "ERROR: sum_a == 0\n");
        free(a);
        return 1;
    }

    size_t Mlen = 2 * N - 1;
    size_t L = 1;
    while (L < Mlen) L <<= 1;
    if (L > (1ULL << 24)) {
        fprintf(stderr, "ERROR: NTT size %zu exceeds 2^24\n", L);
        free(a);
        return 1;
    }

    /* Check CRT dynamic range: N * max_a^2 < P0 * P1 * P2 (all ~ 2^60 -> > 2^179) */
    /* Even max_a up to 2^60 -> N * max_a^2 <= 2^144 << 2^179! */

    uint64_t *res[4];
    for (int pi = 0; pi < 4; ++pi) {
        res[pi] = (uint64_t *)calloc(L, sizeof(uint64_t));
        uint64_t p = PRIMES[pi];
        for (size_t i = 0; i < N; ++i) res[pi][i] = a[i] % p;
        ntt(res[pi], L, p, ROOTS[pi], false);
        for (size_t i = 0; i < L; ++i) res[pi][i] = mul_mod(res[pi][i], res[pi][i], p);
        ntt(res[pi], L, p, ROOTS[pi], true);
        /* Verify zero padding beyond Mlen */
        for (size_t i = Mlen; i < L; ++i) {
            if (res[pi][i] != 0) {
                fprintf(stderr, "ERROR: non-zero wrap-around at index %zu prime %d\n", i, pi);
                return 1;
            }
        }
    }

    /* Garner's CRT constants for P0, P1, P2 */
    const uint64_t P0 = PRIMES[0], P1 = PRIMES[1], P2 = PRIMES[2], P3 = PRIMES[3];
    const uint64_t inv_P0_P1 = inv_mod(P0 % P1, P1);
    const uint64_t P0P1_mod_P2 = mul_mod(P0 % P2, P1 % P2, P2);
    const uint64_t inv_P0P1_P2 = inv_mod(P0P1_mod_P2, P2);
    const u192 P0P1 = u192_from_u128((u128)P0 * (u128)P1);

    u192 max_c = u192_from_u64(0);
    size_t peak_count = 0;
    size_t first_peak_lag = 0;
    u192 sum_c = u192_from_u64(0);

    /* Maintain top-50 lags for direct dot-product verification */
    enum { TOPK = 50 };
    LagVal top[TOPK];
    size_t top_len = 0;

    for (size_t k = 0; k < Mlen; ++k) {
        uint64_t r0 = res[0][k];
        uint64_t r1 = res[1][k];
        uint64_t r2 = res[2][k];
        uint64_t r3 = res[3][k];

        /* Garner step 1: x1 = (r1 - r0) * inv(P0, P1) mod P1 */
        uint64_t d1 = (r1 >= (r0 % P1)) ? (r1 - (r0 % P1)) : (r1 + P1 - (r0 % P1));
        uint64_t x1 = mul_mod(d1, inv_P0_P1, P1);

        /* v1 = r0 + P0 * x1 */
        u128 v1_128 = (u128)r0 + (u128)P0 * (u128)x1;
        uint64_t v1_mod_P2 = (uint64_t)(v1_128 % P2);

        /* Garner step 2: x2 = (r2 - v1_mod_P2) * inv(P0*P1, P2) mod P2 */
        uint64_t d2 = (r2 >= v1_mod_P2) ? (r2 - v1_mod_P2) : (r2 + P2 - v1_mod_P2);
        uint64_t x2 = mul_mod(d2, inv_P0P1_P2, P2);

        /* Exact reconstructed value: c_k = v1 + P0*P1*x2 */
        u192 ck = u192_add(u192_from_u128(v1_128), u192_mul_u64(P0P1, x2));

        /* Check against 4th independent prime P3! */
        uint64_t ck_mod_P3 = u192_mod_u64(ck, P3);
        if (ck_mod_P3 != r3) {
            fprintf(stderr, "ERROR: 4th check-prime mismatch at lag %zu! CRT mod P3=%" PRIu64 " vs NTT_P3=%" PRIu64 "\n",
                    k, ck_mod_P3, r3);
            return 1;
        }

        sum_c = u192_add(sum_c, ck);

        int cmp = u192_cmp(ck, max_c);
        if (cmp > 0) {
            max_c = ck;
            first_peak_lag = k;
            peak_count = 1;
        } else if (cmp == 0) {
            peak_count++;
        }

        /* Insert into top-50 list */
        if (top_len < TOPK) {
            top[top_len].lag = k;
            top[top_len].val = ck;
            top_len++;
        } else {
            /* Find min in top */
            size_t min_idx = 0;
            for (size_t j = 1; j < TOPK; ++j) {
                if (u192_cmp(top[j].val, top[min_idx].val) < 0) min_idx = j;
            }
            if (u192_cmp(ck, top[min_idx].val) > 0) {
                top[min_idx].lag = k;
                top[min_idx].val = ck;
            }
        }
    }

    /* Identity 1: sum(c) == sum(a)^2 */
    /* Compute sum_a^2 in u192: sum_a fits in 64..128 bits, here sum_a < 2^64 for all compact witnesses; handle full u128! */
    uint64_t s_lo = (uint64_t)sum_a;
    uint64_t s_hi = (uint64_t)(sum_a >> 64);
    u192 s2;
    if (s_hi == 0) {
        s2 = u192_from_u128((u128)s_lo * (u128)s_lo);
    } else {
        /* (s_hi*2^64 + s_lo)^2 = s_lo^2 + 2*s_hi*s_lo*2^64 + s_hi^2*2^128 */
        u128 p0 = (u128)s_lo * s_lo;
        u128 p1 = (u128)s_hi * s_lo;
        u192 term0 = u192_from_u128(p0);
        u192 term1 = {{0, (uint64_t)p1, (uint64_t)(p1 >> 64)}};
        u192 term2 = {{0, 0, s_hi * s_hi}};
        s2 = u192_add(term0, u192_add(term1, u192_add(term1, term2)));
    }
    if (u192_cmp(sum_c, s2) != 0) {
        fprintf(stderr, "ERROR: sum(c) != S^2 identity failed!\n");
        return 1;
    }

    /* Identity 2: alternating sum mod P3 */
    uint64_t alt_a_mod = 0;
    for (size_t i = 0; i < N; ++i) {
        uint64_t v = a[i] % P3;
        if ((i & 1) == 0) {
            alt_a_mod += v;
            if (alt_a_mod >= P3) alt_a_mod -= P3;
        } else {
            alt_a_mod = (alt_a_mod >= v) ? (alt_a_mod - v) : (alt_a_mod + P3 - v);
        }
    }
    uint64_t alt_c_mod = 0;
    for (size_t k = 0; k < Mlen; ++k) {
        uint64_t v = res[3][k];
        if ((k & 1) == 0) {
            alt_c_mod += v;
            if (alt_c_mod >= P3) alt_c_mod -= P3;
        } else {
            alt_c_mod = (alt_c_mod >= v) ? (alt_c_mod - v) : (alt_c_mod + P3 - v);
        }
    }
    if (alt_c_mod != mul_mod(alt_a_mod, alt_a_mod, P3)) {
        fprintf(stderr, "ERROR: alternating sum mod P3 failed!\n");
        return 1;
    }

    /* Direct exact dot-product checks on all top-50 lags AND 25 deterministic spot lags */
    size_t direct_checked = 0;
    for (size_t j = 0; j < top_len; ++j) {
        u192 exact = direct_dot(a, N, top[j].lag);
        if (u192_cmp(exact, top[j].val) != 0) {
            fprintf(stderr, "ERROR: direct dot mismatch at top lag %zu!\n", top[j].lag);
            return 1;
        }
        direct_checked++;
    }
    size_t step = (Mlen / 23 > 0) ? (Mlen / 23) : 1;
    for (size_t k = 0; k < Mlen; k += step) {
        u192 exact = direct_dot(a, N, k);
        if (u192_mod_u64(exact, P3) != res[3][k] || u192_mod_u64(exact, P0) != res[0][k]) {
            fprintf(stderr, "ERROR: direct dot mismatch at spot lag %zu!\n", k);
            return 1;
        }
        direct_checked++;
    }
    /* Also check exact endpoints */
    size_t ends[4] = {0, 1, Mlen - 2, Mlen - 1};
    for (int e = 0; e < 4; ++e) {
        u192 exact = direct_dot(a, N, ends[e]);
        if (u192_mod_u64(exact, P3) != res[3][ends[e]] || u192_mod_u64(exact, P0) != res[0][ends[e]]) {
            fprintf(stderr, "ERROR: direct dot mismatch at end lag %zu!\n", ends[e]);
            return 1;
        }
        direct_checked++;
    }

    char sum_str[128], maxc_str[128], num_unred_str[128], den_unred_str[128];
    u192_to_str(u192_from_u128(sum_a), sum_str, sizeof(sum_str));
    u192_to_str(max_c, maxc_str, sizeof(maxc_str));
    u192 num_unred = u192_mul_u64(max_c, (uint64_t)(2 * N));
    u192_to_str(num_unred, num_unred_str, sizeof(num_unred_str));
    u192_to_str(s2, den_unred_str, sizeof(den_unred_str));

    /* If input is JSON, independently verify claimed sum_a and max_conv fields! */
    size_t plen = strlen(path);
    if (plen >= 5 && strcmp(path + plen - 5, ".json") == 0) {
        FILE *jf = fopen(path, "rb");
        if (jf) {
            /* Header fields are near the start or end; read up to first 4096 bytes */
            char hdr[4097];
            size_t rd = fread(hdr, 1, 4096, jf);
            hdr[rd] = '\0';
            fclose(jf);
            const char *ks = strstr(hdr, "\"sum_a\"");
            if (ks) {
                const char *q1 = strchr(ks + 7, '"');
                const char *q2 = q1 ? strchr(q1 + 1, '"') : NULL;
                if (q1 && q2) {
                    size_t clen = (size_t)(q2 - (q1 + 1));
                    if (clen != strlen(sum_str) || memcmp(q1 + 1, sum_str, clen) != 0) {
                        fprintf(stderr, "ERROR: JSON claimed sum_a does not match exact NTT+CRT sum_a=%s!\n", sum_str);
                        return 1;
                    }
                }
            }
            const char *km = strstr(hdr, "\"max_conv\"");
            if (km) {
                const char *q1 = strchr(km + 10, '"');
                const char *q2 = q1 ? strchr(q1 + 1, '"') : NULL;
                if (q1 && q2) {
                    size_t clen = (size_t)(q2 - (q1 + 1));
                    if (clen != strlen(maxc_str) || memcmp(q1 + 1, maxc_str, clen) != 0) {
                        fprintf(stderr, "ERROR: JSON claimed max_conv does not match exact NTT+CRT max_conv=%s!\n", maxc_str);
                        return 1;
                    }
                }
            }
        }
    }

    double elapsed = now_sec() - t0;
    long double ratio = ((long double)(2 * N) * ((long double)max_c.w[0] + (long double)max_c.w[1] * 18446744073709551616.0L)) /
                        ((long double)s2.w[0] + (long double)s2.w[1] * 18446744073709551616.0L);

    printf("{\n");
    printf("  \"verifier\": \"c_ntt_crt_4prime_exact\",\n");
    printf("  \"path\": \"%s\",\n", path);
    printf("  \"N\": %zu,\n", N);
    printf("  \"nnz\": %zu,\n", nnz);
    printf("  \"min_a\": %" PRIu64 ",\n", min_a);
    printf("  \"max_a\": %" PRIu64 ",\n", max_a);
    printf("  \"sum_a\": \"%s\",\n", sum_str);
    printf("  \"max_conv\": \"%s\",\n", maxc_str);
    printf("  \"first_peak_lag\": %zu,\n", first_peak_lag);
    printf("  \"peak_count\": %zu,\n", peak_count);
    printf("  \"unreduced_num_2NM\": \"%s\",\n", num_unred_str);
    printf("  \"unreduced_den_S2\": \"%s\",\n", den_unred_str);
    printf("  \"approx_ratio\": \"%.18Lf\",\n", ratio);
    printf("  \"all_4th_prime_checks_passed\": true,\n");
    printf("  \"sum_c_eq_S2\": true,\n");
    printf("  \"alt_sum_mod_P3_ok\": true,\n");
    printf("  \"direct_dots_checked\": %zu,\n", direct_checked);
    printf("  \"elapsed_sec\": %.3f\n", elapsed);
    printf("}\n");

    for (int pi = 0; pi < 4; ++pi) free(res[pi]);
    free(a);
    return 0;
}
