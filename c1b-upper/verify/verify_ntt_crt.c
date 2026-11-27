/*
 * Independent Verifier #2: Compiled C Exact 3-Prime 61-bit NTT + 256-bit Garner CRT Verifier
 * for Erdos Minimum Overlap Constant C_1b (ZERO floating-point anywhere!).
 *
 * Primes (all c * 2^50 + 1, 61-bit):
 *   P0 = 1165306403582115841 (g = 11)
 *   P1 = 1246371196874784769 (g = 7)
 *   P2 = 1259881995756896257 (g = 5)
 * Product P0 * P1 * P2 = 1.82985...e54 > 2^180 (exact for all N*D^2 < 2^180).
 *
 * Reads witness JSON (supports {"n", "D"/"Q", "heights_int"} or {"denominator", "numerators"}).
 * Performs:
 *   - Exact integer bounds 0 <= k_i <= D and exact mass 2 * sum(k_i) == N * D
 *   - 3-prime exact NTT convolution over all 2N-1 shifts + exact 256-bit Garner CRT
 *   - Exact sum identity & alternating-sum identity in 256-bit integer arithmetic
 *   - Direct O(N) exact 256-bit integer dot-product verification at argmax_m
 *   - Exact 256-bit binary GCD reduction of (2 * max_T) / (N * D^2)
 *   - Exact integer cross-multiplication comparison vs PR #368 and PR #414
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <time.h>

typedef unsigned __int128 u128;

// Exact 256-bit unsigned integer (4 x 64-bit little-endian limbs)
typedef struct { uint64_t w[4]; } u256;

static inline u256 u256_zero(void) { u256 r = {{0,0,0,0}}; return r; }
static inline u256 u256_from_u64(uint64_t x) { u256 r = {{x,0,0,0}}; return r; }
static inline u256 u256_from_u128(u128 x) { u256 r = {{(uint64_t)x, (uint64_t)(x >> 64), 0, 0}}; return r; }

static inline int u256_is_zero(u256 a) { return (a.w[0]|a.w[1]|a.w[2]|a.w[3]) == 0; }

static inline int u256_cmp(u256 a, u256 b) {
    for (int i = 3; i >= 0; i--) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

static inline u256 u256_add(u256 a, u256 b) {
    u256 r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)a.w[i] + b.w[i] + carry;
        r.w[i] = (uint64_t)s;
        carry = s >> 64;
    }
    return r;
}

static inline u256 u256_sub(u256 a, u256 b) {
    u256 r;
    u128 borrow = 0;
    for (int i = 0; i < 4; i++) {
        u128 sub = (u128)b.w[i] + borrow;
        if ((u128)a.w[i] >= sub) {
            r.w[i] = (uint64_t)((u128)a.w[i] - sub);
            borrow = 0;
        } else {
            r.w[i] = (uint64_t)((((u128)1 << 64) + a.w[i]) - sub);
            borrow = 1;
        }
    }
    return r;
}

static inline u256 u256_mul_u64(u256 a, uint64_t b) {
    u256 r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 p = (u128)a.w[i] * b + carry;
        r.w[i] = (uint64_t)p;
        carry = p >> 64;
    }
    return r;
}

static inline u256 u256_mul(u256 a, u256 b) {
    u256 r = u256_zero();
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; i + j < 4; j++) {
            u128 cur = (u128)r.w[i + j] + (u128)a.w[i] * b.w[j] + carry;
            r.w[i + j] = (uint64_t)cur;
            carry = cur >> 64;
        }
    }
    return r;
}

static inline u256 u256_shr1(u256 a) {
    u256 r;
    r.w[0] = (a.w[0] >> 1) | (a.w[1] << 63);
    r.w[1] = (a.w[1] >> 1) | (a.w[2] << 63);
    r.w[2] = (a.w[2] >> 1) | (a.w[3] << 63);
    r.w[3] = (a.w[3] >> 1);
    return r;
}

static inline u256 u256_shl1(u256 a) {
    u256 r;
    r.w[3] = (a.w[3] << 1) | (a.w[2] >> 63);
    r.w[2] = (a.w[2] << 1) | (a.w[1] >> 63);
    r.w[1] = (a.w[1] << 1) | (a.w[0] >> 63);
    r.w[0] = (a.w[0] << 1);
    return r;
}

// Binary GCD for u256
static u256 u256_gcd(u256 a, u256 b) {
    if (u256_is_zero(a)) return b;
    if (u256_is_zero(b)) return a;
    int shift = 0;
    while (((a.w[0] | b.w[0]) & 1ULL) == 0) {
        a = u256_shr1(a);
        b = u256_shr1(b);
        shift++;
    }
    while ((a.w[0] & 1ULL) == 0) a = u256_shr1(a);
    while (!u256_is_zero(b)) {
        while ((b.w[0] & 1ULL) == 0) b = u256_shr1(b);
        if (u256_cmp(a, b) > 0) { u256 t = a; a = b; b = t; }
        b = u256_sub(b, a);
    }
    while (shift-- > 0) a = u256_shl1(a);
    return a;
}

// Exact u256 division by u256 (returns quotient, optional rem)
static u256 u256_divmod(u256 num, u256 den, u256 *rem_out) {
    u256 q = u256_zero();
    u256 r = u256_zero();
    for (int bit = 255; bit >= 0; bit--) {
        r = u256_shl1(r);
        r.w[0] |= (num.w[bit >> 6] >> (bit & 63)) & 1ULL;
        if (u256_cmp(r, den) >= 0) {
            r = u256_sub(r, den);
            q.w[bit >> 6] |= 1ULL << (bit & 63);
        }
    }
    if (rem_out) *rem_out = r;
    return q;
}

// Exact 512-bit product of two u256 numbers (for exact cross-multiplication!)
typedef struct { uint64_t w[8]; } u512;
static u512 u256_mul_wide(u256 a, u256 b) {
    u512 r = {{0,0,0,0,0,0,0,0}};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 4; j++) {
            u128 cur = (u128)r.w[i + j] + (u128)a.w[i] * b.w[j] + carry;
            r.w[i + j] = (uint64_t)cur;
            carry = cur >> 64;
        }
        r.w[i + 4] += (uint64_t)carry;
    }
    return r;
}
static int u512_cmp(u512 a, u512 b) {
    for (int i = 7; i >= 0; i--) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

static u256 u256_from_dec(const char *s) {
    u256 r = u256_zero();
    while (*s) {
        if (*s >= '0' && *s <= '9') {
            r = u256_add(u256_mul_u64(r, 10), u256_from_u64((uint64_t)(*s - '0')));
        }
        s++;
    }
    return r;
}

static void u256_to_dec(u256 v, char *buf) {
    if (u256_is_zero(v)) { buf[0] = '0'; buf[1] = '\0'; return; }
    char tmp[100];
    int len = 0;
    while (!u256_is_zero(v)) {
        // divide v by 10
        u128 rem = 0;
        for (int i = 3; i >= 0; i--) {
            u128 cur = (rem << 64) | v.w[i];
            v.w[i] = (uint64_t)(cur / 10);
            rem = cur % 10;
        }
        tmp[len++] = (char)('0' + (int)rem);
    }
    for (int i = 0; i < len; i++) buf[i] = tmp[len - 1 - i];
    buf[len] = '\0';
}

// Modular arithmetic for 61-bit primes
static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t mod) {
    return (uint64_t)(((u128)a * b) % mod);
}

static uint64_t powmod(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) res = mulmod(res, base, mod);
        base = mulmod(base, base, mod);
        exp >>= 1;
    }
    return res;
}

static void ntt(uint64_t *a, size_t L, uint64_t mod, uint64_t g, int invert) {
    for (size_t i = 1, j = 0; i < L; i++) {
        size_t bit = L >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) { uint64_t t = a[i]; a[i] = a[j]; a[j] = t; }
    }
    for (size_t len = 2; len <= L; len <<= 1) {
        uint64_t wlen = powmod(g, (mod - 1) / len, mod);
        if (invert) wlen = powmod(wlen, mod - 2, mod);
        for (size_t i = 0; i < L; i += len) {
            uint64_t w = 1;
            size_t half = len >> 1;
            for (size_t j = 0; j < half; j++) {
                uint64_t u = a[i + j];
                uint64_t v = mulmod(a[i + j + half], w, mod);
                uint64_t s = u + v;
                if (s >= mod) s -= mod;
                uint64_t d = (u >= v) ? (u - v) : (u + mod - v);
                a[i + j] = s;
                a[i + j + half] = d;
                w = mulmod(w, wlen, mod);
            }
        }
    }
    if (invert) {
        uint64_t invL = powmod((uint64_t)L, mod - 2, mod);
        for (size_t i = 0; i < L; i++) a[i] = mulmod(a[i], invL, mod);
    }
}

static void ntt_convolve_mod(const uint64_t *a, const uint64_t *b, size_t n, size_t L, uint64_t mod, uint64_t g, uint64_t *out) {
    uint64_t *fa = (uint64_t *)calloc(L, sizeof(uint64_t));
    uint64_t *fb = (uint64_t *)calloc(L, sizeof(uint64_t));
    for (size_t i = 0; i < n; i++) {
        fa[i] = a[i] % mod;
        fb[i] = b[i] % mod;
    }
    ntt(fa, L, mod, g, 0);
    ntt(fb, L, mod, g, 0);
    for (size_t i = 0; i < L; i++) fa[i] = mulmod(fa[i], fb[i], mod);
    ntt(fa, L, mod, g, 1);
    size_t M = 2 * n - 1;
    memcpy(out, fa, M * sizeof(uint64_t));
    free(fa); free(fb);
}

// Minimal exact JSON parser for our witness files (handles heights_int/Q/D or numerators/denominator)
static char *read_entire_file(const char *path, size_t *sz_out) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen"); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(2); }
    buf[sz] = '\0';
    fclose(f);
    *sz_out = (size_t)sz;
    return buf;
}

static const char *find_key(const char *buf, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(buf, pat);
    if (!p) return NULL;
    p += strlen(pat);
    while (*p && (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r' || *p == ':')) p++;
    return p;
}

static int parse_u64_strict(const char **pp, uint64_t *out) {
    const char *p = *pp;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p == '-') return -1; // negative value!
    if (!isdigit((unsigned char)*p)) return -2;
    u128 v = 0;
    while (isdigit((unsigned char)*p)) {
        v = v * 10 + (uint64_t)(*p - '0');
        if (v > UINT64_MAX) return -3;
        p++;
    }
    *out = (uint64_t)v;
    *pp = p;
    return 0;
}

static void verify_file(const char *path) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    size_t sz = 0;
    char *buf = read_entire_file(path, &sz);

    uint64_t D = 0;
    const char *pD = find_key(buf, "D");
    if (!pD) pD = find_key(buf, "Q");
    if (!pD) pD = find_key(buf, "denominator");
    if (!pD || parse_u64_strict(&pD, &D) != 0 || D == 0) {
        fprintf(stderr, "ERROR: failed to parse positive integer denominator D in %s\n", path);
        exit(3);
    }

    const char *pArr = find_key(buf, "heights_int");
    if (!pArr) pArr = find_key(buf, "numerators");
    if (!pArr || *pArr != '[') {
        fprintf(stderr, "ERROR: failed to find heights array in %s\n", path);
        exit(3);
    }
    pArr++;

    size_t cap = 16384, n = 0;
    uint64_t *k = (uint64_t *)malloc(cap * sizeof(uint64_t));
    while (*pArr) {
        while (*pArr && (isspace((unsigned char)*pArr) || *pArr == ',')) pArr++;
        if (*pArr == ']') break;
        uint64_t val = 0;
        int rc = parse_u64_strict(&pArr, &val);
        if (rc != 0) {
            fprintf(stderr, "ERROR: invalid/negative integer at index %zu (rc=%d)\n", n, rc);
            exit(4);
        }
        if (val > D) {
            fprintf(stderr, "ERROR: bound violation at index %zu: %llu > %llu\n", n, (unsigned long long)val, (unsigned long long)D);
            exit(4);
        }
        if (n == cap) { cap *= 2; k = (uint64_t *)realloc(k, cap * sizeof(uint64_t)); }
        k[n++] = val;
    }
    free(buf);

    if (n == 0) { fprintf(stderr, "ERROR: empty heights array\n"); exit(4); }

    // Exact mass check: 2 * sum(k) == n * D in u128
    u128 sum_k = 0;
    for (size_t i = 0; i < n; i++) sum_k += k[i];
    u128 expected_2sum = (u128)n * (u128)D;
    if (2 * sum_k != expected_2sum) {
        fprintf(stderr, "ERROR: mass violation! 2*sum(k) != n*D\n");
        exit(5);
    }

    // Build a[i] = k[i], b[j] = D - k[n-1-j]
    uint64_t *b = (uint64_t *)malloc(n * sizeof(uint64_t));
    for (size_t j = 0; j < n; j++) b[j] = D - k[n - 1 - j];

    // 3-prime 61-bit exact NTT
    const uint64_t P0 = 1165306403582115841ULL, G0 = 11;
    const uint64_t P1 = 1246371196874784769ULL, G1 = 7;
    const uint64_t P2 = 1259881995756896257ULL, G2 = 5;

    size_t M = 2 * n - 1;
    size_t L = 1;
    while (L < M) L <<= 1;

    uint64_t *r0 = (uint64_t *)malloc(M * sizeof(uint64_t));
    uint64_t *r1 = (uint64_t *)malloc(M * sizeof(uint64_t));
    uint64_t *r2 = (uint64_t *)malloc(M * sizeof(uint64_t));

    ntt_convolve_mod(k, b, n, L, P0, G0, r0);
    ntt_convolve_mod(k, b, n, L, P1, G1, r1);
    ntt_convolve_mod(k, b, n, L, P2, G2, r2);

    // Precompute Garner CRT inverses:
    // v0 = r0
    // v1 = ((r1 - v0) mod P1) * inv(P0, P1) mod P1
    // v2 = ((r2 - (v0 + v1*P0) mod P2) mod P2) * inv(P0*P1 mod P2, P2) mod P2
    // T  = v0 + v1 * P0 + v2 * (P0 * P1)
    uint64_t inv_P0_P1 = powmod(P0 % P1, P1 - 2, P1);
    uint64_t P0P1_mod_P2 = mulmod(P0 % P2, P1 % P2, P2);
    uint64_t inv_P0P1_P2 = powmod(P0P1_mod_P2, P2 - 2, P2);
    u256 P0_256 = u256_from_u64(P0);
    u256 P0P1_256 = u256_from_u128((u128)P0 * (u128)P1);

    u256 max_T = u256_zero();
    size_t argmax_m = 0;
    u256 sum_T = u256_zero();
    u256 even_T = u256_zero(), odd_T = u256_zero();

    for (size_t m = 0; m < M; m++) {
        uint64_t v0 = r0[m];
        uint64_t d1 = (r1[m] >= (v0 % P1)) ? (r1[m] - (v0 % P1)) : (r1[m] + P1 - (v0 % P1));
        uint64_t v1 = mulmod(d1, inv_P0_P1, P1);
        uint64_t t01_p2 = (v0 % P2 + mulmod(v1 % P2, P0 % P2, P2)) % P2;
        uint64_t d2 = (r2[m] >= t01_p2) ? (r2[m] - t01_p2) : (r2[m] + P2 - t01_p2);
        uint64_t v2 = mulmod(d2, inv_P0P1_P2, P2);

        u256 T = u256_from_u64(v0);
        T = u256_add(T, u256_mul_u64(P0_256, v1));
        T = u256_add(T, u256_mul_u64(P0P1_256, v2));

        sum_T = u256_add(sum_T, T);
        if ((m & 1) == 0) even_T = u256_add(even_T, T);
        else odd_T = u256_add(odd_T, T);

        if (u256_cmp(T, max_T) > 0) {
            max_T = T;
            argmax_m = m;
        }
    }

    // 1. Exact sum identity: sum_T == sum_k * sum_b
    u256 expected_sum_T = u256_mul(u256_from_u128(sum_k), u256_from_u128(sum_k));
    if (u256_cmp(sum_T, expected_sum_T) != 0) {
        fprintf(stderr, "ERROR: sum_T identity mismatch!\n");
        exit(6);
    }

    // 2. Exact alternating-sum identity: (even_T - odd_T) == (even_a - odd_a) * (even_b - odd_b)
    // Check signed via comparing positive and negative sides!
    u256 ea = u256_zero(), oa = u256_zero(), eb = u256_zero(), ob = u256_zero();
    for (size_t i = 0; i < n; i++) {
        if ((i & 1) == 0) { ea = u256_add(ea, u256_from_u64(k[i])); eb = u256_add(eb, u256_from_u64(b[i])); }
        else { oa = u256_add(oa, u256_from_u64(k[i])); ob = u256_add(ob, u256_from_u64(b[i])); }
    }
    // even_T - odd_T == (ea*eb + oa*ob) - (ea*ob + oa*eb)
    // <=> even_T + ea*ob + oa*eb == odd_T + ea*eb + oa*ob
    u256 lhs = u256_add(even_T, u256_add(u256_mul(ea, ob), u256_mul(oa, eb)));
    u256 rhs = u256_add(odd_T, u256_add(u256_mul(ea, eb), u256_mul(oa, ob)));
    if (u256_cmp(lhs, rhs) != 0) {
        fprintf(stderr, "ERROR: alternating-sum identity mismatch!\n");
        exit(6);
    }

    // 3. Direct O(N) exact 256-bit dot product at argmax_m!
    u256 direct = u256_zero();
    size_t lo = (argmax_m >= n - 1) ? (argmax_m - (n - 1)) : 0;
    size_t hi = (argmax_m < n - 1) ? argmax_m : (n - 1);
    for (size_t i = lo; i <= hi; i++) {
        u128 prod = (u128)k[i] * (u128)b[argmax_m - i];
        direct = u256_add(direct, u256_from_u128(prod));
    }
    if (u256_cmp(direct, max_T) != 0) {
        fprintf(stderr, "ERROR: direct O(N) dot mismatch at argmax_m=%zu!\n", argmax_m);
        exit(6);
    }

    // 4. Exact reduced fraction: (2 * max_T) / (n * D * D)
    u256 raw_num = u256_shl1(max_T);
    u256 raw_den = u256_mul(u256_from_u64((uint64_t)n), u256_from_u128((u128)D * (u128)D));
    u256 g = u256_gcd(raw_num, raw_den);
    u256 num = u256_divmod(raw_num, g, NULL);
    u256 den = u256_divmod(raw_den, g, NULL);

    // 5. Exact 512-bit cross-multiplication vs PR #368 and PR #414
    u256 p368_n = u256_from_dec("3707849734734953936493216938911489");
    u256 p368_d = u256_from_dec("9735556609752801803494680617287680");
    u256 p414_n = u256_from_dec("2462273619527794579322422405079");
    u256 p414_d = u256_from_dec("6465103708838880000000000000000");

    int beats_368 = u512_cmp(u256_mul_wide(num, p368_d), u256_mul_wide(p368_n, den)) < 0;
    int beats_414 = u512_cmp(u256_mul_wide(num, p414_d), u256_mul_wide(p414_n, den)) < 0;

    char s_maxT[100], s_num[100], s_den[100];
    u256_to_dec(max_T, s_maxT);
    u256_to_dec(num, s_num);
    u256_to_dec(den, s_den);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

    printf("=== VERIFY_NTT_CRT (C exact 256-bit, zero float): %s ===\n", path);
    printf("  N, D         : N=%zu, D=%llu\n", n, (unsigned long long)D);
    printf("  max_T        : %s at m=%zu (signed lag s=%lld)\n", s_maxT, argmax_m, (long long)(n - 1) - (long long)argmax_m);
    printf("  exact frac   : %s / %s\n", s_num, s_den);
    printf("  beats PR #368: %s\n", beats_368 ? "TRUE" : "FALSE");
    printf("  beats PR #414: %s\n", beats_414 ? "TRUE" : "FALSE");
    printf("  identities   : sum OK, alt-sum OK, direct O(N) dot OK\n");
    printf("  elapsed      : %.3fs\n", dt);

    free(k); free(b); free(r0); free(r1); free(r2);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <witness1.json> [witness2.json ...]\n", argv[0]);
        return 1;
    }
    for (int i = 1; i < argc; i++) {
        verify_file(argv[i]);
    }
    return 0;
}
