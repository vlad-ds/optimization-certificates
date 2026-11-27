/*
 * Independent Verifier B (Pure C99 + GMP + MPFR, 320-bit directed-rounding interval arithmetic).
 *
 * Zero code shared with Verifier A (Python/Arb).
 * Implements explicit [lo, hi] interval arithmetic with MPFR_RNDD / MPFR_RNDU directed rounding
 * for every elementary and transcendental operation, exact GMP mpq_t rational checks for structure,
 * M0, and K1 tail, rigorous analytic K_tail bound, exact Minkowski-Jensen 3-point/2-point interval
 * verification, and full M1 (1..K1-1) & M2 (1..K2-1 + K2 tail) verification.
 */
#include <ctype.h>
#include <gmp.h>
#include <math.h>
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define PREC 320
#define MAX_ATOMS 64

/* ---------- Directed-rounding interval type [lo, hi] ---------- */
typedef struct {
    mpfr_t lo;
    mpfr_t hi;
} iv_t;

static void iv_init(iv_t *x) {
    mpfr_init2(x->lo, PREC);
    mpfr_init2(x->hi, PREC);
}

static void iv_clear(iv_t *x) {
    mpfr_clear(x->lo);
    mpfr_clear(x->hi);
}

static void iv_set(iv_t *r, const iv_t *a) {
    mpfr_set(r->lo, a->lo, MPFR_RNDD);
    mpfr_set(r->hi, a->hi, MPFR_RNDU);
}

static void iv_set_si(iv_t *r, long v) {
    mpfr_set_si(r->lo, v, MPFR_RNDD);
    mpfr_set_si(r->hi, v, MPFR_RNDU);
}

static void iv_set_ui(iv_t *r, unsigned long v) {
    mpfr_set_ui(r->lo, v, MPFR_RNDD);
    mpfr_set_ui(r->hi, v, MPFR_RNDU);
}

static void iv_set_q(iv_t *r, const mpq_t q) {
    mpfr_set_q(r->lo, q, MPFR_RNDD);
    mpfr_set_q(r->hi, q, MPFR_RNDU);
}

static void iv_set_pi(iv_t *r) {
    mpfr_const_pi(r->lo, MPFR_RNDD);
    mpfr_const_pi(r->hi, MPFR_RNDU);
}

static void iv_neg(iv_t *r, const iv_t *a) {
    mpfr_t t;
    mpfr_init2(t, PREC);
    mpfr_neg(t, a->hi, MPFR_RNDD);
    mpfr_neg(r->hi, a->lo, MPFR_RNDU);
    mpfr_set(r->lo, t, MPFR_RNDD);
    mpfr_clear(t);
}

static void iv_add(iv_t *r, const iv_t *a, const iv_t *b) {
    mpfr_add(r->lo, a->lo, b->lo, MPFR_RNDD);
    mpfr_add(r->hi, a->hi, b->hi, MPFR_RNDU);
}

static void iv_sub(iv_t *r, const iv_t *a, const iv_t *b) {
    mpfr_t t;
    mpfr_init2(t, PREC);
    mpfr_sub(t, a->lo, b->hi, MPFR_RNDD);
    mpfr_sub(r->hi, a->hi, b->lo, MPFR_RNDU);
    mpfr_set(r->lo, t, MPFR_RNDD);
    mpfr_clear(t);
}

static void iv_mul(iv_t *r, const iv_t *a, const iv_t *b) {
    mpfr_t p[4], mn, mx;
    for (int i = 0; i < 4; i++) mpfr_init2(p[i], PREC);
    mpfr_init2(mn, PREC);
    mpfr_init2(mx, PREC);

    mpfr_mul(p[0], a->lo, b->lo, MPFR_RNDD);
    mpfr_mul(p[1], a->lo, b->hi, MPFR_RNDD);
    mpfr_mul(p[2], a->hi, b->lo, MPFR_RNDD);
    mpfr_mul(p[3], a->hi, b->hi, MPFR_RNDD);
    mpfr_set(mn, p[0], MPFR_RNDD);
    for (int i = 1; i < 4; i++) if (mpfr_cmp(p[i], mn) < 0) mpfr_set(mn, p[i], MPFR_RNDD);

    mpfr_mul(p[0], a->lo, b->lo, MPFR_RNDU);
    mpfr_mul(p[1], a->lo, b->hi, MPFR_RNDU);
    mpfr_mul(p[2], a->hi, b->lo, MPFR_RNDU);
    mpfr_mul(p[3], a->hi, b->hi, MPFR_RNDU);
    mpfr_set(mx, p[0], MPFR_RNDU);
    for (int i = 1; i < 4; i++) if (mpfr_cmp(p[i], mx) > 0) mpfr_set(mx, p[i], MPFR_RNDU);

    mpfr_set(r->lo, mn, MPFR_RNDD);
    mpfr_set(r->hi, mx, MPFR_RNDU);
    for (int i = 0; i < 4; i++) mpfr_clear(p[i]);
    mpfr_clear(mn);
    mpfr_clear(mx);
}

static void iv_mul_pos(iv_t *r, const iv_t *a, const iv_t *b) {
    /* Fast path when a >= 0 and b >= 0 */
    mpfr_mul(r->lo, a->lo, b->lo, MPFR_RNDD);
    mpfr_mul(r->hi, a->hi, b->hi, MPFR_RNDU);
}

static void iv_div(iv_t *r, const iv_t *a, const iv_t *b) {
    if (mpfr_cmp_ui(b->lo, 0) <= 0 && mpfr_cmp_ui(b->hi, 0) >= 0) {
        fprintf(stderr, "FATAL: division by interval containing 0\n");
        exit(2);
    }
    iv_t inv;
    iv_init(&inv);
    mpfr_ui_div(inv.lo, 1, b->hi, MPFR_RNDD);
    mpfr_ui_div(inv.hi, 1, b->lo, MPFR_RNDU);
    iv_mul(r, a, &inv);
    iv_clear(&inv);
}

static void iv_div_ui(iv_t *r, const iv_t *a, unsigned long d) {
    mpfr_div_ui(r->lo, a->lo, d, MPFR_RNDD);
    mpfr_div_ui(r->hi, a->hi, d, MPFR_RNDU);
}

static void iv_sqr(iv_t *r, const iv_t *a) {
    mpfr_t l2, h2;
    mpfr_init2(l2, PREC);
    mpfr_init2(h2, PREC);
    if (mpfr_cmp_ui(a->lo, 0) >= 0) {
        mpfr_sqr(l2, a->lo, MPFR_RNDD);
        mpfr_sqr(h2, a->hi, MPFR_RNDU);
    } else if (mpfr_cmp_ui(a->hi, 0) <= 0) {
        mpfr_sqr(l2, a->hi, MPFR_RNDD);
        mpfr_sqr(h2, a->lo, MPFR_RNDU);
    } else {
        mpfr_set_ui(l2, 0, MPFR_RNDD);
        mpfr_t a1, a2;
        mpfr_init2(a1, PREC);
        mpfr_init2(a2, PREC);
        mpfr_sqr(a1, a->lo, MPFR_RNDU);
        mpfr_sqr(a2, a->hi, MPFR_RNDU);
        mpfr_set(h2, mpfr_cmp(a1, a2) >= 0 ? a1 : a2, MPFR_RNDU);
        mpfr_clear(a1);
        mpfr_clear(a2);
    }
    mpfr_set(r->lo, l2, MPFR_RNDD);
    mpfr_set(r->hi, h2, MPFR_RNDU);
    mpfr_clear(l2);
    mpfr_clear(h2);
}

static void iv_sqrt(iv_t *r, const iv_t *a) {
    if (mpfr_cmp_ui(a->lo, 0) < 0) {
        fprintf(stderr, "FATAL: sqrt of negative interval\n");
        exit(2);
    }
    mpfr_sqrt(r->lo, a->lo, MPFR_RNDD);
    mpfr_sqrt(r->hi, a->hi, MPFR_RNDU);
}

static void iv_exp(iv_t *r, const iv_t *a) {
    mpfr_exp(r->lo, a->lo, MPFR_RNDD);
    mpfr_exp(r->hi, a->hi, MPFR_RNDU);
}

static void iv_log(iv_t *r, const iv_t *a) {
    if (mpfr_cmp_ui(a->lo, 0) <= 0) {
        fprintf(stderr, "FATAL: log of non-positive interval\n");
        exit(2);
    }
    mpfr_log(r->lo, a->lo, MPFR_RNDD);
    mpfr_log(r->hi, a->hi, MPFR_RNDU);
}

static void iv_sinh(iv_t *r, const iv_t *a) {
    mpfr_sinh(r->lo, a->lo, MPFR_RNDD);
    mpfr_sinh(r->hi, a->hi, MPFR_RNDU);
}

static void iv_cosh(iv_t *r, const iv_t *a) {
    mpfr_t l, h;
    mpfr_init2(l, PREC);
    mpfr_init2(h, PREC);
    if (mpfr_cmp_ui(a->lo, 0) >= 0) {
        mpfr_cosh(l, a->lo, MPFR_RNDD);
        mpfr_cosh(h, a->hi, MPFR_RNDU);
    } else if (mpfr_cmp_ui(a->hi, 0) <= 0) {
        mpfr_cosh(l, a->hi, MPFR_RNDD);
        mpfr_cosh(h, a->lo, MPFR_RNDU);
    } else {
        mpfr_set_ui(l, 1, MPFR_RNDD);
        mpfr_t c1, c2;
        mpfr_init2(c1, PREC);
        mpfr_init2(c2, PREC);
        mpfr_cosh(c1, a->lo, MPFR_RNDU);
        mpfr_cosh(c2, a->hi, MPFR_RNDU);
        mpfr_set(h, mpfr_cmp(c1, c2) >= 0 ? c1 : c2, MPFR_RNDU);
        mpfr_clear(c1);
        mpfr_clear(c2);
    }
    mpfr_set(r->lo, l, MPFR_RNDD);
    mpfr_set(r->hi, h, MPFR_RNDU);
    mpfr_clear(l);
    mpfr_clear(h);
}

static void iv_tanh(iv_t *r, const iv_t *a) {
    mpfr_tanh(r->lo, a->lo, MPFR_RNDD);
    mpfr_tanh(r->hi, a->hi, MPFR_RNDU);
}

static void iv_atanh(iv_t *r, const iv_t *a) {
    if (mpfr_cmp_si(a->lo, -1) <= 0 || mpfr_cmp_si(a->hi, 1) >= 0) {
        fprintf(stderr, "FATAL: atanh domain error\n");
        exit(2);
    }
    mpfr_atanh(r->lo, a->lo, MPFR_RNDD);
    mpfr_atanh(r->hi, a->hi, MPFR_RNDU);
}

static void iv_sin_0_pi(iv_t *r, const iv_t *a, const iv_t *pi_iv) {
    /* Rigorous enclosure of sin(x) for x in [-pi, pi] (covers our [0, pi] and [-pi/2, pi/2] calls). */
    mpfr_t half_pi_lo, half_pi_hi, neg_hp_lo, neg_hp_hi;
    mpfr_init2(half_pi_lo, PREC);
    mpfr_init2(half_pi_hi, PREC);
    mpfr_init2(neg_hp_lo, PREC);
    mpfr_init2(neg_hp_hi, PREC);
    mpfr_div_ui(half_pi_lo, pi_iv->lo, 2, MPFR_RNDD);
    mpfr_div_ui(half_pi_hi, pi_iv->hi, 2, MPFR_RNDU);
    mpfr_neg(neg_hp_lo, half_pi_hi, MPFR_RNDD);
    mpfr_neg(neg_hp_hi, half_pi_lo, MPFR_RNDU);

    mpfr_t s1_lo, s2_lo, s1_hi, s2_hi;
    mpfr_init2(s1_lo, PREC); mpfr_init2(s2_lo, PREC);
    mpfr_init2(s1_hi, PREC); mpfr_init2(s2_hi, PREC);
    mpfr_sin(s1_lo, a->lo, MPFR_RNDD);
    mpfr_sin(s2_lo, a->hi, MPFR_RNDD);
    mpfr_sin(s1_hi, a->lo, MPFR_RNDU);
    mpfr_sin(s2_hi, a->hi, MPFR_RNDU);

    mpfr_t lo, hi;
    mpfr_init2(lo, PREC);
    mpfr_init2(hi, PREC);
    mpfr_set(lo, mpfr_cmp(s1_lo, s2_lo) <= 0 ? s1_lo : s2_lo, MPFR_RNDD);
    mpfr_set(hi, mpfr_cmp(s1_hi, s2_hi) >= 0 ? s1_hi : s2_hi, MPFR_RNDU);

    /* If interval overlaps +pi/2, hi = 1; if it overlaps -pi/2, lo = -1. */
    if (mpfr_cmp(a->lo, half_pi_hi) <= 0 && mpfr_cmp(a->hi, half_pi_lo) >= 0) {
        mpfr_set_ui(hi, 1, MPFR_RNDU);
    }
    if (mpfr_cmp(a->lo, neg_hp_hi) <= 0 && mpfr_cmp(a->hi, neg_hp_lo) >= 0) {
        mpfr_set_si(lo, -1, MPFR_RNDD);
    }
    /* Guard against wide intervals outside [-pi, pi] */
    if (mpfr_cmp(a->lo, pi_iv->hi) > 0 || mpfr_cmp(a->hi, pi_iv->hi) > 0) {
        mpfr_t neg_pi; mpfr_init2(neg_pi, PREC); mpfr_neg(neg_pi, pi_iv->hi, MPFR_RNDD);
        mpfr_clear(neg_pi);
        /* General safe fallback [-1, 1] only if out of [-pi, pi] */
        mpfr_set_si(lo, -1, MPFR_RNDD);
        mpfr_set_si(hi, 1, MPFR_RNDU);
    }
    mpfr_set(r->lo, lo, MPFR_RNDD);
    mpfr_set(r->hi, hi, MPFR_RNDU);

    mpfr_clear(half_pi_lo); mpfr_clear(half_pi_hi);
    mpfr_clear(neg_hp_lo); mpfr_clear(neg_hp_hi);
    mpfr_clear(s1_lo); mpfr_clear(s2_lo);
    mpfr_clear(s1_hi); mpfr_clear(s2_hi);
    mpfr_clear(lo); mpfr_clear(hi);
}

static void iv_pow_ui_pos(iv_t *r, const iv_t *a, unsigned long n) {
    /* Exact directed power for a >= 0 */
    mpfr_pow_ui(r->lo, a->lo, n, MPFR_RNDD);
    mpfr_pow_ui(r->hi, a->hi, n, MPFR_RNDU);
}

/* ---------- Minimal self-contained JSON certificate parser ---------- */
typedef struct {
    mpq_t t, w, eta, delta;
} atom_q_t;

typedef struct {
    char name[128];
    char mode[64];
    mpq_t c, R, R1, R2, K_tail;
    unsigned long K1, K2;
    int N_green;
    int has_mj;
    int mj_n_R, mj_n_th, mj_n_sub;
    mpq_t mj_dR_max;
    int n_atoms;
    atom_q_t atoms[MAX_ATOMS];
} cert_t;

static void skip_ws(const char **p) {
    while (**p && isspace((unsigned char)**p)) (*p)++;
}

static int parse_json_string(const char **p, char *buf, size_t maxlen) {
    skip_ws(p);
    if (**p != '"') return 0;
    (*p)++;
    size_t i = 0;
    while (**p && **p != '"') {
        if (i + 1 < maxlen) buf[i++] = **p;
        (*p)++;
    }
    if (**p != '"') return 0;
    (*p)++;
    buf[i] = '\0';
    return 1;
}

static int parse_mpq_str(mpq_t out, const char *s) {
    const char *slash = strchr(s, '/');
    if (!slash) return 0;
    char *num_s = malloc((size_t)(slash - s) + 1);
    if (!num_s) return 0;
    memcpy(num_s, s, (size_t)(slash - s));
    num_s[slash - s] = '\0';
    mpz_t num, den;
    mpz_init(num);
    mpz_init(den);
    int ok = (mpz_set_str(num, num_s, 10) == 0 && mpz_set_str(den, slash + 1, 10) == 0 && mpz_sgn(den) > 0);
    if (ok) {
        mpq_set_num(out, num);
        mpq_set_den(out, den);
        mpq_canonicalize(out);
    }
    mpz_clear(num);
    mpz_clear(den);
    free(num_s);
    return ok;
}

static int parse_json_int(const char **p, long *out) {
    skip_ws(p);
    char *end = NULL;
    long v = strtol(*p, &end, 10);
    if (end == *p) return 0;
    *p = end;
    *out = v;
    return 1;
}

static int expect_char(const char **p, char ch) {
    skip_ws(p);
    if (**p != ch) return 0;
    (*p)++;
    return 1;
}

static int load_cert_json(const char *path, cert_t *cert) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "Cannot open %s\n", path);
        return 0;
    }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return 0; }
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) { free(buf); fclose(f); return 0; }
    buf[sz] = '\0';
    fclose(f);

    memset(cert, 0, sizeof(*cert));
    mpq_init(cert->c); mpq_init(cert->R); mpq_init(cert->R1);
    mpq_init(cert->R2); mpq_init(cert->K_tail); mpq_init(cert->mj_dR_max);

    const char *p = buf;
    if (!expect_char(&p, '{')) { free(buf); return 0; }

    char key[128], val[256];
    long ival;
    while (1) {
        skip_ws(&p);
        if (*p == '}') { p++; break; }
        if (!parse_json_string(&p, key, sizeof(key))) { free(buf); return 0; }
        if (!expect_char(&p, ':')) { free(buf); return 0; }
        skip_ws(&p);

        if (strcmp(key, "name") == 0) {
            if (!parse_json_string(&p, cert->name, sizeof(cert->name))) { free(buf); return 0; }
        } else if (strcmp(key, "mode") == 0) {
            if (!parse_json_string(&p, cert->mode, sizeof(cert->mode))) { free(buf); return 0; }
        } else if (strcmp(key, "c") == 0) {
            if (!parse_json_string(&p, val, sizeof(val)) || !parse_mpq_str(cert->c, val)) { free(buf); return 0; }
        } else if (strcmp(key, "R") == 0) {
            if (!parse_json_string(&p, val, sizeof(val)) || !parse_mpq_str(cert->R, val)) { free(buf); return 0; }
        } else if (strcmp(key, "R1") == 0) {
            if (!parse_json_string(&p, val, sizeof(val)) || !parse_mpq_str(cert->R1, val)) { free(buf); return 0; }
        } else if (strcmp(key, "R2") == 0) {
            if (!parse_json_string(&p, val, sizeof(val)) || !parse_mpq_str(cert->R2, val)) { free(buf); return 0; }
        } else if (strcmp(key, "K_tail") == 0) {
            if (!parse_json_string(&p, val, sizeof(val)) || !parse_mpq_str(cert->K_tail, val)) { free(buf); return 0; }
        } else if (strcmp(key, "K1") == 0) {
            if (!parse_json_int(&p, &ival) || ival < 1) { free(buf); return 0; }
            cert->K1 = (unsigned long)ival;
        } else if (strcmp(key, "K2") == 0) {
            if (!parse_json_int(&p, &ival) || ival < 1) { free(buf); return 0; }
            cert->K2 = (unsigned long)ival;
        } else if (strcmp(key, "N_green") == 0) {
            if (!parse_json_int(&p, &ival) || ival < 1) { free(buf); return 0; }
            cert->N_green = (int)ival;
        } else if (strcmp(key, "mj_grid") == 0) {
            if (strncmp(p, "null", 4) == 0) {
                p += 4;
                cert->has_mj = 0;
            } else {
                cert->has_mj = 1;
                if (!expect_char(&p, '{')) { free(buf); return 0; }
                while (1) {
                    skip_ws(&p);
                    if (*p == '}') { p++; break; }
                    char sk[64];
                    if (!parse_json_string(&p, sk, sizeof(sk)) || !expect_char(&p, ':')) { free(buf); return 0; }
                    if (strcmp(sk, "n_R") == 0) { if (!parse_json_int(&p, &ival)) { free(buf); return 0; } cert->mj_n_R = (int)ival; }
                    else if (strcmp(sk, "n_th") == 0) { if (!parse_json_int(&p, &ival)) { free(buf); return 0; } cert->mj_n_th = (int)ival; }
                    else if (strcmp(sk, "n_sub") == 0) { if (!parse_json_int(&p, &ival)) { free(buf); return 0; } cert->mj_n_sub = (int)ival; }
                    else if (strcmp(sk, "dR_max") == 0) {
                        if (!parse_json_string(&p, val, sizeof(val)) || !parse_mpq_str(cert->mj_dR_max, val)) { free(buf); return 0; }
                    } else { free(buf); return 0; }
                    skip_ws(&p);
                    if (*p == ',') p++;
                }
            }
        } else if (strcmp(key, "atoms") == 0) {
            if (!expect_char(&p, '[')) { free(buf); return 0; }
            while (1) {
                skip_ws(&p);
                if (*p == ']') { p++; break; }
                if (cert->n_atoms >= MAX_ATOMS) { free(buf); return 0; }
                atom_q_t *at = &cert->atoms[cert->n_atoms++];
                mpq_init(at->t); mpq_init(at->w); mpq_init(at->eta); mpq_init(at->delta);
                if (!expect_char(&p, '{')) { free(buf); return 0; }
                while (1) {
                    skip_ws(&p);
                    if (*p == '}') { p++; break; }
                    char ak[32];
                    if (!parse_json_string(&p, ak, sizeof(ak)) || !expect_char(&p, ':')) { free(buf); return 0; }
                    if (!parse_json_string(&p, val, sizeof(val))) { free(buf); return 0; }
                    if (strcmp(ak, "t") == 0) { if (!parse_mpq_str(at->t, val)) { free(buf); return 0; } }
                    else if (strcmp(ak, "w") == 0) { if (!parse_mpq_str(at->w, val)) { free(buf); return 0; } }
                    else if (strcmp(ak, "eta") == 0) { if (!parse_mpq_str(at->eta, val)) { free(buf); return 0; } }
                    else if (strcmp(ak, "delta") == 0) { if (!parse_mpq_str(at->delta, val)) { free(buf); return 0; } }
                    else { free(buf); return 0; }
                    skip_ws(&p);
                    if (*p == ',') p++;
                }
                skip_ws(&p);
                if (*p == ',') p++;
            }
        } else {
            fprintf(stderr, "Unexpected JSON key: %s\n", key);
            free(buf);
            return 0;
        }
        skip_ws(&p);
        if (*p == ',') p++;
    }
    free(buf);
    return 1;
}

static void clear_cert(cert_t *cert) {
    mpq_clear(cert->c); mpq_clear(cert->R); mpq_clear(cert->R1);
    mpq_clear(cert->R2); mpq_clear(cert->K_tail); mpq_clear(cert->mj_dR_max);
    for (int i = 0; i < cert->n_atoms; i++) {
        mpq_clear(cert->atoms[i].t);
        mpq_clear(cert->atoms[i].w);
        mpq_clear(cert->atoms[i].eta);
        mpq_clear(cert->atoms[i].delta);
    }
}

/* ---------- Mathematical kernels in 320-bit MPFR intervals ---------- */
static void gA_partial_iv(iv_t *out, const iv_t *c_iv, const iv_t *r_iv, const iv_t *ra_iv, const iv_t *dphi_iv, int N, const iv_t *pi_iv) {
    iv_t one, L, x, xa, T, dy0, half, sin_d, sin_s, sin_d2, sin_s2, tmp1, tmp2, dy, s2, num, den, frac, term, acc;
    iv_init(&one); iv_init(&L); iv_init(&x); iv_init(&xa); iv_init(&T); iv_init(&dy0);
    iv_init(&half); iv_init(&sin_d); iv_init(&sin_s); iv_init(&sin_d2); iv_init(&sin_s2);
    iv_init(&tmp1); iv_init(&tmp2); iv_init(&dy); iv_init(&s2);
    iv_init(&num); iv_init(&den); iv_init(&frac); iv_init(&term); iv_init(&acc);

    iv_set_ui(&one, 1);
    iv_div(&tmp1, &one, c_iv);
    iv_log(&L, &tmp1);

    iv_div(&tmp1, r_iv, c_iv);
    iv_log(&tmp2, &tmp1);
    iv_mul(&tmp1, pi_iv, &tmp2);
    iv_div(&x, &tmp1, &L);

    iv_div(&tmp1, ra_iv, c_iv);
    iv_log(&tmp2, &tmp1);
    iv_mul(&tmp1, pi_iv, &tmp2);
    iv_div(&xa, &tmp1, &L);

    iv_mul(&tmp1, pi_iv, pi_iv);
    iv_add(&tmp2, &tmp1, &tmp1);
    iv_div(&T, &tmp2, &L);

    iv_mul(&tmp1, pi_iv, dphi_iv);
    iv_div(&dy0, &tmp1, &L);

    iv_sub(&tmp1, &x, &xa);
    iv_div_ui(&tmp2, &tmp1, 2);
    iv_sin_0_pi(&sin_d, &tmp2, pi_iv);
    iv_sqr(&sin_d2, &sin_d);

    iv_add(&tmp1, &x, &xa);
    iv_div_ui(&tmp2, &tmp1, 2);
    iv_sin_0_pi(&sin_s, &tmp2, pi_iv);
    iv_sqr(&sin_s2, &sin_s);

    iv_set_ui(&acc, 0);
    for (int n = -N; n <= N; n++) {
        iv_set_si(&tmp1, n);
        iv_mul(&tmp2, &tmp1, &T);
        iv_add(&dy, &dy0, &tmp2);
        iv_div_ui(&tmp1, &dy, 2);
        iv_sinh(&tmp2, &tmp1);
        iv_sqr(&s2, &tmp2);

        iv_add(&num, &s2, &sin_s2);
        iv_add(&den, &s2, &sin_d2);
        iv_div(&frac, &num, &den);
        iv_log(&tmp1, &frac);
        iv_div_ui(&term, &tmp1, 2);
        iv_add(&acc, &acc, &term);
    }
    iv_set(out, &acc);

    iv_clear(&one); iv_clear(&L); iv_clear(&x); iv_clear(&xa); iv_clear(&T); iv_clear(&dy0);
    iv_clear(&half); iv_clear(&sin_d); iv_clear(&sin_s); iv_clear(&sin_d2); iv_clear(&sin_s2);
    iv_clear(&tmp1); iv_clear(&tmp2); iv_clear(&dy); iv_clear(&s2);
    iv_clear(&num); iv_clear(&den); iv_clear(&frac); iv_clear(&term); iv_clear(&acc);
}

static void cosh_DA_partial_iv(iv_t *out, const iv_t *c_iv, const iv_t *r_iv, const iv_t *theta_iv, const iv_t *Cr_iv, int N, const iv_t *pi_iv) {
    if (mpfr_cmp_ui(theta_iv->hi, 0) <= 0) {
        iv_set_ui(out, 1);
        return;
    }
    iv_t g1, G, twoG, e2G, one, num, den;
    iv_init(&g1); iv_init(&G); iv_init(&twoG); iv_init(&e2G);
    iv_init(&one); iv_init(&num); iv_init(&den);
    iv_set_ui(&one, 1);

    gA_partial_iv(&g1, c_iv, r_iv, r_iv, theta_iv, N, pi_iv);
    iv_add(&G, &g1, Cr_iv);
    iv_add(&twoG, &G, &G);
    iv_exp(&e2G, &twoG);
    iv_add(&num, &e2G, &one);
    iv_sub(&den, &e2G, &one);
    iv_div(out, &num, &den);

    iv_clear(&g1); iv_clear(&G); iv_clear(&twoG); iv_clear(&e2G);
    iv_clear(&one); iv_clear(&num); iv_clear(&den);
}

static int verify_tail_slope_iv(const char *mode, const iv_t *c_iv, const iv_t *R_iv, const iv_t *K_tail_iv, const iv_t *pi_iv, double *margin_out) {
    iv_t one, two, three, L, u_max, half_pi, alpha0, s0, tmp1, tmp2, tmp3, K_lb;
    iv_init(&one); iv_init(&two); iv_init(&three); iv_init(&L); iv_init(&u_max);
    iv_init(&half_pi); iv_init(&alpha0); iv_init(&s0);
    iv_init(&tmp1); iv_init(&tmp2); iv_init(&tmp3); iv_init(&K_lb);
    iv_set_ui(&one, 1); iv_set_ui(&two, 2); iv_set_ui(&three, 3);

    iv_div(&tmp1, &one, c_iv);
    iv_log(&L, &tmp1);

    iv_div(&tmp1, &one, R_iv);
    iv_log(&tmp2, &tmp1);
    iv_div_ui(&tmp1, pi_iv, 2);
    iv_div(&tmp3, &tmp1, &L); /* pi / (2 L) */
    iv_mul(&u_max, &tmp3, &tmp2);

    iv_div_ui(&half_pi, pi_iv, 2);
    if (mpfr_cmp_ui(u_max.lo, 0) <= 0 || mpfr_cmp(u_max.hi, half_pi.lo) >= 0) {
        fprintf(stderr, "FAIL: u_max out of (0, pi/2)\n");
        return 0;
    }

    iv_sin_0_pi(&tmp1, &u_max, pi_iv);
    iv_div(&tmp2, &tmp1, &u_max);
    iv_mul(&alpha0, &tmp2, &tmp3);

    iv_mul(&tmp1, pi_iv, pi_iv);
    iv_div_ui(&tmp2, &tmp1, 2);
    iv_div(&tmp1, &tmp2, &L);
    iv_sinh(&s0, &tmp1);

    if (strcmp(mode, "strip_jung") == 0) {
        iv_t s_coeff, s_min, one_m_R, denom, ratio;
        iv_init(&s_coeff); iv_init(&s_min); iv_init(&one_m_R); iv_init(&denom); iv_init(&ratio);

        iv_div(&tmp1, &two, &three);
        iv_sqrt(&tmp2, &tmp1);
        iv_mul(&tmp1, &tmp2, &s0);
        iv_div(&s_coeff, &tmp1, &alpha0);

        iv_sub(&one_m_R, &one, R_iv);
        iv_div(&s_min, &s_coeff, &one_m_R);

        iv_mul(&tmp1, &two, &s_min);
        iv_div(&tmp2, &one, &tmp1);
        iv_add(&tmp1, &one, &tmp2);
        iv_mul(&tmp2, &tmp1, &one_m_R);
        iv_div(&tmp1, &tmp2, &s_coeff);
        iv_add(&denom, &one, &tmp1);

        iv_div(&ratio, &two, &s_coeff);
        iv_div(&K_lb, &ratio, &denom);

        iv_clear(&s_coeff); iv_clear(&s_min); iv_clear(&one_m_R); iv_clear(&denom); iv_clear(&ratio);
    } else {
        iv_t s02, beta0, sin_um, sin_um2, gamma0, ga, one_m_R, denom;
        iv_init(&s02); iv_init(&beta0); iv_init(&sin_um); iv_init(&sin_um2);
        iv_init(&gamma0); iv_init(&ga); iv_init(&one_m_R); iv_init(&denom);

        iv_sqr(&s02, &s0);
        iv_div(&tmp1, &one, &s02);
        iv_add(&tmp2, &s02, &one);
        iv_div(&tmp3, &one, &tmp2);
        iv_add(&beta0, &tmp1, &tmp3);

        iv_sin_0_pi(&sin_um, &u_max, pi_iv);
        iv_sqr(&sin_um2, &sin_um);

        iv_mul(&tmp1, &two, &beta0);
        iv_mul(&tmp2, &tmp1, &sin_um2);
        iv_add(&tmp3, &one, &tmp2);
        iv_div(&tmp2, &tmp1, &tmp3);
        iv_sqrt(&gamma0, &tmp2);

        iv_mul(&ga, &gamma0, &alpha0);
        iv_sub(&one_m_R, &one, R_iv);
        iv_mul(&tmp1, &ga, &one_m_R);
        iv_add(&denom, &one, &tmp1);
        iv_mul(&tmp1, &two, &ga);
        iv_div(&K_lb, &tmp1, &denom);

        iv_clear(&s02); iv_clear(&beta0); iv_clear(&sin_um); iv_clear(&sin_um2);
        iv_clear(&gamma0); iv_clear(&ga); iv_clear(&one_m_R); iv_clear(&denom);
    }

    int ok = (mpfr_cmp(K_lb.lo, K_tail_iv->hi) >= 0);
    mpfr_t diff;
    mpfr_init2(diff, PREC);
    mpfr_sub(diff, K_lb.lo, K_tail_iv->hi, MPFR_RNDD);
    *margin_out = mpfr_get_d(diff, MPFR_RNDD);
    mpfr_clear(diff);

    iv_clear(&one); iv_clear(&two); iv_clear(&three); iv_clear(&L); iv_clear(&u_max);
    iv_clear(&half_pi); iv_clear(&alpha0); iv_clear(&s0);
    iv_clear(&tmp1); iv_clear(&tmp2); iv_clear(&tmp3); iv_clear(&K_lb);
    return ok;
}

/* ---------- Minkowski-Jensen rigorous verification in 320-bit MPFR ---------- */
static void min_circle_dist_lo(mpfr_t out_lo, const mpfr_t sL_lo, const mpfr_t sR_hi, const mpfr_t a_lo, const mpfr_t b_hi, const iv_t *pi_iv) {
    mpfr_t two_pi_lo, two_pi_hi, aa_lo, bb_hi, d1, d2, g;
    mpfr_init2(two_pi_lo, PREC); mpfr_init2(two_pi_hi, PREC);
    mpfr_init2(aa_lo, PREC); mpfr_init2(bb_hi, PREC);
    mpfr_init2(d1, PREC); mpfr_init2(d2, PREC); mpfr_init2(g, PREC);

    mpfr_mul_ui(two_pi_lo, pi_iv->lo, 2, MPFR_RNDD);
    mpfr_mul_ui(two_pi_hi, pi_iv->hi, 2, MPFR_RNDU);
    mpfr_set(out_lo, pi_iv->hi, MPFR_RNDU);

    for (int k = -1; k <= 1; k++) {
        if (k == 0) {
            mpfr_set(aa_lo, a_lo, MPFR_RNDD);
            mpfr_set(bb_hi, b_hi, MPFR_RNDU);
        } else if (k == 1) {
            mpfr_add(aa_lo, a_lo, two_pi_lo, MPFR_RNDD);
            mpfr_add(bb_hi, b_hi, two_pi_hi, MPFR_RNDU);
        } else {
            mpfr_sub(aa_lo, a_lo, two_pi_hi, MPFR_RNDD);
            mpfr_sub(bb_hi, b_hi, two_pi_lo, MPFR_RNDU);
        }
        mpfr_sub(d1, sL_lo, bb_hi, MPFR_RNDD);
        mpfr_sub(d2, aa_lo, sR_hi, MPFR_RNDD);
        mpfr_set_ui(g, 0, MPFR_RNDD);
        if (mpfr_cmp(d1, g) > 0) mpfr_set(g, d1, MPFR_RNDD);
        if (mpfr_cmp(d2, g) > 0) mpfr_set(g, d2, MPFR_RNDD);
        if (mpfr_cmp(g, out_lo) < 0) mpfr_set(out_lo, g, MPFR_RNDD);
    }

    mpfr_clear(two_pi_lo); mpfr_clear(two_pi_hi);
    mpfr_clear(aa_lo); mpfr_clear(bb_hi);
    mpfr_clear(d1); mpfr_clear(d2); mpfr_clear(g);
}

static void max_circle_dist_hi(mpfr_t out_hi, const mpfr_t a2_lo, const mpfr_t b2_hi, const mpfr_t a3_lo, const mpfr_t b3_hi, const iv_t *pi_iv) {
    mpfr_t diff_lo, diff_hi, targ_lo, targ_hi, two_pi_lo, two_pi_hi;
    mpfr_init2(diff_lo, PREC); mpfr_init2(diff_hi, PREC);
    mpfr_init2(targ_lo, PREC); mpfr_init2(targ_hi, PREC);
    mpfr_init2(two_pi_lo, PREC); mpfr_init2(two_pi_hi, PREC);

    mpfr_sub(diff_lo, a3_lo, b2_hi, MPFR_RNDD);
    mpfr_sub(diff_hi, b3_hi, a2_lo, MPFR_RNDU);
    int hit_pi = 0;
    int ks[4] = {-3, -1, 1, 3};
    for (int i = 0; i < 4; i++) {
        int k = ks[i];
        if (k > 0) {
            mpfr_mul_si(targ_lo, pi_iv->lo, k, MPFR_RNDD);
            mpfr_mul_si(targ_hi, pi_iv->hi, k, MPFR_RNDU);
        } else {
            mpfr_mul_si(targ_lo, pi_iv->hi, k, MPFR_RNDD);
            mpfr_mul_si(targ_hi, pi_iv->lo, k, MPFR_RNDU);
        }
        if (!(mpfr_cmp(diff_hi, targ_lo) < 0 || mpfr_cmp(diff_lo, targ_hi) > 0)) {
            hit_pi = 1;
            break;
        }
    }
    if (hit_pi) {
        mpfr_set(out_hi, pi_iv->hi, MPFR_RNDU);
        mpfr_clear(diff_lo); mpfr_clear(diff_hi);
        mpfr_clear(targ_lo); mpfr_clear(targ_hi);
        mpfr_clear(two_pi_lo); mpfr_clear(two_pi_hi);
        return;
    }

    mpfr_mul_ui(two_pi_lo, pi_iv->lo, 2, MPFR_RNDD);
    mpfr_mul_ui(two_pi_hi, pi_iv->hi, 2, MPFR_RNDU);
    mpfr_set_ui(out_hi, 0, MPFR_RNDU);

    mpfr_srcptr xs[2] = {a2_lo, b2_hi};
    mpfr_srcptr ys[2] = {a3_lo, b3_hi};
    mpfr_t d_lo, d_hi, cand_hi, best_c;
    mpfr_init2(d_lo, PREC); mpfr_init2(d_hi, PREC);
    mpfr_init2(cand_hi, PREC); mpfr_init2(best_c, PREC);

    for (int ix = 0; ix < 2; ix++) {
        for (int iy = 0; iy < 2; iy++) {
            mpfr_set(best_c, pi_iv->hi, MPFR_RNDU);
            for (int m = -2; m <= 2; m++) {
                mpfr_sub(d_lo, xs[ix], ys[iy], MPFR_RNDD);
                mpfr_sub(d_hi, xs[ix], ys[iy], MPFR_RNDU);
                if (m > 0) {
                    mpfr_t s1, s2; mpfr_init2(s1, PREC); mpfr_init2(s2, PREC);
                    mpfr_mul_si(s1, two_pi_lo, m, MPFR_RNDD);
                    mpfr_mul_si(s2, two_pi_hi, m, MPFR_RNDU);
                    mpfr_add(d_lo, d_lo, s1, MPFR_RNDD);
                    mpfr_add(d_hi, d_hi, s2, MPFR_RNDU);
                    mpfr_clear(s1); mpfr_clear(s2);
                } else if (m < 0) {
                    mpfr_t s1, s2; mpfr_init2(s1, PREC); mpfr_init2(s2, PREC);
                    mpfr_mul_si(s1, two_pi_hi, m, MPFR_RNDD);
                    mpfr_mul_si(s2, two_pi_lo, m, MPFR_RNDU);
                    mpfr_add(d_lo, d_lo, s1, MPFR_RNDD);
                    mpfr_add(d_hi, d_hi, s2, MPFR_RNDU);
                    mpfr_clear(s1); mpfr_clear(s2);
                }
                mpfr_abs(d_lo, d_lo, MPFR_RNDU);
                mpfr_abs(d_hi, d_hi, MPFR_RNDU);
                mpfr_set(cand_hi, mpfr_cmp(d_lo, d_hi) >= 0 ? d_lo : d_hi, MPFR_RNDU);
                if (mpfr_cmp(cand_hi, best_c) < 0) mpfr_set(best_c, cand_hi, MPFR_RNDU);
            }
            if (mpfr_cmp(best_c, out_hi) > 0) mpfr_set(out_hi, best_c, MPFR_RNDU);
        }
    }

    mpfr_clear(d_lo); mpfr_clear(d_hi); mpfr_clear(cand_hi); mpfr_clear(best_c);
    mpfr_clear(diff_lo); mpfr_clear(diff_hi);
    mpfr_clear(targ_lo); mpfr_clear(targ_hi);
    mpfr_clear(two_pi_lo); mpfr_clear(two_pi_hi);
}

static int inv_ch_lb_idx(const mpfr_t target_lo, mpfr_t *tab_ch_hi, int tab_n) {
    if (mpfr_cmp_ui(target_lo, 1) <= 0) return 0;
    if (mpfr_cmp(target_lo, tab_ch_hi[tab_n]) > 0) return -1; /* impossible (> pi) */
    int lo = 0, hi = tab_n;
    while (lo < hi) {
        int mid = (lo + hi + 1) / 2;
        if (mpfr_cmp(tab_ch_hi[mid], target_lo) < 0) lo = mid;
        else hi = mid - 1;
    }
    return lo;
}

static void f_upper_from_tab(mpfr_t out_hi, const mpfr_t d_lo, iv_t *tab_phi, mpfr_t *tab_f_hi, int tab_n, const iv_t *pi_iv) {
    if (mpfr_cmp_ui(d_lo, 0) <= 0) {
        mpfr_set(out_hi, tab_f_hi[0], MPFR_RNDU);
        return;
    }
    if (mpfr_cmp(d_lo, pi_iv->hi) >= 0) {
        mpfr_set(out_hi, tab_f_hi[tab_n], MPFR_RNDU);
        return;
    }
    mpfr_t frac;
    mpfr_init2(frac, PREC);
    mpfr_div(frac, d_lo, pi_iv->hi, MPFR_RNDD);
    mpfr_mul_ui(frac, frac, (unsigned long)tab_n, MPFR_RNDD);
    int idx = (int)mpfr_get_si(frac, MPFR_RNDD);
    if (idx < 0) idx = 0;
    if (idx > tab_n) idx = tab_n;
    while (idx > 0 && mpfr_cmp(tab_phi[idx].hi, d_lo) > 0) idx--;
    mpfr_set(out_hi, tab_f_hi[idx], MPFR_RNDU);
    mpfr_clear(frac);
}

/* Exact interval version of score_sides that handles negative log * dth with both dth.lo and dth.hi */
static void score_sides_iv(
    mpfr_t out_lo,
    mpfr_t *Sp_hi, mpfr_t *Sn_hi,
    int nbins, iv_t *dth_iv,
    const mpfr_t chRa_lo, const mpfr_t chRb_hi,
    const mpfr_t inv_denom_R0_hi, const mpfr_t eta_lo
) {
    mpfr_t acc, chp, chn, t1, t2, dp, dn, l1, l2, suml, term;
    mpfr_init2(acc, PREC); mpfr_init2(chp, PREC); mpfr_init2(chn, PREC);
    mpfr_init2(t1, PREC); mpfr_init2(t2, PREC);
    mpfr_init2(dp, PREC); mpfr_init2(dn, PREC);
    mpfr_init2(l1, PREC); mpfr_init2(l2, PREC);
    mpfr_init2(suml, PREC); mpfr_init2(term, PREC);

    mpfr_set_ui(acc, 0, MPFR_RNDD);
    for (int k = 0; k < nbins; k++) {
        mpfr_div(chp, Sp_hi[k], chRa_lo, MPFR_RNDU);
        if (mpfr_cmp(chp, chRb_hi) > 0) mpfr_set(chp, chRb_hi, MPFR_RNDU);
        mpfr_div(chn, Sn_hi[k], chRa_lo, MPFR_RNDU);
        if (mpfr_cmp(chn, chRb_hi) > 0) mpfr_set(chn, chRb_hi, MPFR_RNDU);

        mpfr_sub_ui(t1, chp, 1, MPFR_RNDU);
        mpfr_ui_div(t2, 2, t1, MPFR_RNDD);
        mpfr_sub(dp, t2, inv_denom_R0_hi, MPFR_RNDD);
        if (mpfr_cmp_ui(dp, 0) < 0) mpfr_set_ui(dp, 0, MPFR_RNDD);
        mpfr_add(dp, dp, eta_lo, MPFR_RNDD);

        mpfr_sub_ui(t1, chn, 1, MPFR_RNDU);
        mpfr_ui_div(t2, 2, t1, MPFR_RNDD);
        mpfr_sub(dn, t2, inv_denom_R0_hi, MPFR_RNDD);
        if (mpfr_cmp_ui(dn, 0) < 0) mpfr_set_ui(dn, 0, MPFR_RNDD);
        mpfr_add(dn, dn, eta_lo, MPFR_RNDD);

        mpfr_log(l1, dp, MPFR_RNDD);
        mpfr_log(l2, dn, MPFR_RNDD);
        mpfr_add(suml, l1, l2, MPFR_RNDD);
        if (mpfr_cmp_ui(suml, 0) >= 0) {
            mpfr_mul(term, dth_iv[k].lo, suml, MPFR_RNDD);
        } else {
            mpfr_mul(term, dth_iv[k].hi, suml, MPFR_RNDD);
        }
        mpfr_add(acc, acc, term, MPFR_RNDD);
    }
    mpfr_div_ui(acc, acc, 2, MPFR_RNDD);
    mpfr_exp(out_lo, acc, MPFR_RNDD);

    mpfr_clear(acc); mpfr_clear(chp); mpfr_clear(chn);
    mpfr_clear(t1); mpfr_clear(t2); mpfr_clear(dp); mpfr_clear(dn);
    mpfr_clear(l1); mpfr_clear(l2); mpfr_clear(suml); mpfr_clear(term);
}

static void combine_S_hi_mpfr(
    mpfr_t *out_hi, int nbins,
    mpfr_t *X1_hi, mpfr_t *X2_hi, mpfr_t *X3_hi,
    const iv_t *qa, const iv_t *qb, const iv_t *p3a, const iv_t *p3b
) {
    mpfr_t half_sum, diff1, diff2, tq, tp, v;
    mpfr_init2(half_sum, PREC); mpfr_init2(diff1, PREC); mpfr_init2(diff2, PREC);
    mpfr_init2(tq, PREC); mpfr_init2(tp, PREC); mpfr_init2(v, PREC);

    for (int k = 0; k < nbins; k++) {
        mpfr_add(half_sum, X1_hi[k], X2_hi[k], MPFR_RNDU);
        mpfr_div_ui(half_sum, half_sum, 2, MPFR_RNDU);

        if (mpfr_cmp(X2_hi[k], X1_hi[k]) >= 0) {
            mpfr_sub(diff1, X2_hi[k], X1_hi[k], MPFR_RNDU);
            mpfr_mul(tq, qb->hi, diff1, MPFR_RNDU);
        } else {
            mpfr_sub(diff1, X2_hi[k], X1_hi[k], MPFR_RNDU); /* <= 0, rounded toward +inf */
            mpfr_mul(tq, qa->lo, diff1, MPFR_RNDU);
        }
        mpfr_div_ui(tq, tq, 2, MPFR_RNDU);

        if (mpfr_cmp(X3_hi[k], X2_hi[k]) >= 0) {
            mpfr_sub(diff2, X3_hi[k], X2_hi[k], MPFR_RNDU);
            mpfr_mul(tp, p3b->hi, diff2, MPFR_RNDU);
        } else {
            mpfr_sub(diff2, X3_hi[k], X2_hi[k], MPFR_RNDU);
            mpfr_mul(tp, p3a->lo, diff2, MPFR_RNDU);
        }

        mpfr_add(v, half_sum, tq, MPFR_RNDU);
        mpfr_add(out_hi[k], v, tp, MPFR_RNDU);
    }

    mpfr_clear(half_sum); mpfr_clear(diff1); mpfr_clear(diff2);
    mpfr_clear(tq); mpfr_clear(tp); mpfr_clear(v);
}

static int cmp_long(const void *a, const void *b) {
    long x = *(const long *)a, y = *(const long *)b;
    return (x > y) - (x < y);
}

static int verify_minkowski_jensen_atom_mpfr(
    const iv_t *c_iv, const iv_t *t_iv, const iv_t *eta_iv, const iv_t *delta_iv,
    const iv_t *R0_iv, const iv_t *Cr_iv, int N_green,
    int n_R, int n_th, int n_sub, const mpq_t dR_max_q,
    const iv_t *pi_iv,
    iv_t *tt2_out, double *delta_margin_out
) {
    iv_t r_iv, R0_ub, half_R0, tau0_c, tau0_sq_c, one, inv_tt2, chR0_c, dR_max_iv;
    iv_init(&r_iv); iv_init(&R0_ub); iv_init(&half_R0); iv_init(&tau0_c); iv_init(&tau0_sq_c);
    iv_init(&one); iv_init(&inv_tt2); iv_init(&chR0_c); iv_init(&dR_max_iv);
    iv_set_ui(&one, 1);
    iv_sqrt(&r_iv, t_iv);
    iv_set_q(&dR_max_iv, dR_max_q);

    /* Certified point upper bound R0_ub = [R0_iv->hi, R0_iv->hi] */
    mpfr_set(R0_ub.lo, R0_iv->hi, MPFR_RNDD);
    mpfr_set(R0_ub.hi, R0_iv->hi, MPFR_RNDU);
    iv_cosh(&chR0_c, &R0_ub);
    iv_div_ui(&half_R0, &R0_ub, 2);
    iv_tanh(&tau0_c, &half_R0);
    iv_sqr(&tau0_sq_c, &tau0_c);

    iv_div(&inv_tt2, &one, &tau0_sq_c);
    iv_sub(&inv_tt2, &inv_tt2, eta_iv);
    if (mpfr_cmp_ui(inv_tt2.lo, 1) <= 0) {
        fprintf(stderr, "FAIL: 1/tau0^2 - eta <= 1\n");
        return 0;
    }
    iv_div(tt2_out, &one, &inv_tt2);

    /* Precompute monotone table on [0, pi] */
    const int tab_n = 2000;
    iv_t *tab_phi = malloc((size_t)(tab_n + 1) * sizeof(iv_t));
    mpfr_t *tab_ch_hi = malloc((size_t)(tab_n + 1) * sizeof(mpfr_t));
    mpfr_t *tab_f_hi = malloc((size_t)(tab_n + 1) * sizeof(mpfr_t));
    for (int k = 0; k <= tab_n; k++) {
        iv_init(&tab_phi[k]);
        mpfr_init2(tab_ch_hi[k], PREC);
        mpfr_init2(tab_f_hi[k], PREC);
        iv_t kf, tmp, val;
        iv_init(&kf); iv_init(&tmp); iv_init(&val);
        iv_set_ui(&kf, (unsigned long)k);
        iv_mul(&tmp, pi_iv, &kf);
        iv_div_ui(&tab_phi[k], &tmp, (unsigned long)tab_n);
        cosh_DA_partial_iv(&val, c_iv, &r_iv, &tab_phi[k], Cr_iv, N_green, pi_iv);
        mpfr_set(tab_ch_hi[k], val.hi, MPFR_RNDU);
        iv_clear(&kf); iv_clear(&tmp); iv_clear(&val);
    }
    for (int k = 0; k <= tab_n; k++) {
        mpfr_set(tab_f_hi[k], tab_ch_hi[tab_n - k], MPFR_RNDU);
    }

    /* Build theta grid on [0, pi] via exact rational multiples of 10^-7 */
    long u_raw[512];
    int nu_raw = 0;
    u_raw[nu_raw++] = 0;
    u_raw[nu_raw++] = 10000000L;
    int half_n = n_th / 2;
    for (int k = 0; k < half_n; k++) {
        double v = 1e-4 * pow(0.5 / 1e-4, (double)k / (double)(half_n - 1));
        long lv = (long)llround(v * 1e7);
        if (lv > 0 && lv < 10000000L) {
            u_raw[nu_raw++] = lv;
            u_raw[nu_raw++] = 10000000L - lv;
        }
    }
    qsort(u_raw, (size_t)nu_raw, sizeof(long), cmp_long);
    long u_uniq[512];
    int nu = 0;
    for (int i = 0; i < nu_raw; i++) {
        if (nu == 0 || u_raw[i] != u_uniq[nu - 1]) u_uniq[nu++] = u_raw[i];
    }
    int nbins = nu - 1;
    iv_t *th_L = malloc((size_t)nbins * sizeof(iv_t));
    iv_t *th_R = malloc((size_t)nbins * sizeof(iv_t));
    iv_t *dth_iv = malloc((size_t)nbins * sizeof(iv_t));
    mpfr_t *X1_hi = malloc((size_t)nbins * sizeof(mpfr_t));
    for (int k = 0; k < nbins; k++) {
        iv_init(&th_L[k]); iv_init(&th_R[k]); iv_init(&dth_iv[k]);
        mpfr_init2(X1_hi[k], PREC);
        mpq_t q1, q2, qd;
        mpq_init(q1); mpq_init(q2); mpq_init(qd);
        mpq_set_si(q1, u_uniq[k], 10000000L); mpq_canonicalize(q1);
        mpq_set_si(q2, u_uniq[k + 1], 10000000L); mpq_canonicalize(q2);
        mpq_sub(qd, q2, q1);
        iv_t iq1, iq2, cval;
        iv_init(&iq1); iv_init(&iq2); iv_init(&cval);
        iv_set_q(&iq1, q1); iv_set_q(&iq2, q2); iv_set_q(&dth_iv[k], qd);
        iv_mul(&th_L[k], pi_iv, &iq1);
        iv_mul(&th_R[k], pi_iv, &iq2);
        cosh_DA_partial_iv(&cval, c_iv, &r_iv, &th_R[k], Cr_iv, N_green, pi_iv);
        mpfr_set(X1_hi[k], cval.hi, MPFR_RNDU);
        iv_clear(&iq1); iv_clear(&iq2); iv_clear(&cval);
        mpq_clear(q1); mpq_clear(q2); mpq_clear(qd);
    }

    mpfr_t inv_denom_R0_hi, chR0_m1;
    mpfr_init2(inv_denom_R0_hi, PREC); mpfr_init2(chR0_m1, PREC);
    mpfr_sub_ui(chR0_m1, chR0_c.lo, 1, MPFR_RNDD);
    mpfr_ui_div(inv_denom_R0_hi, 2, chR0_m1, MPFR_RNDU);

    /* Region 0: R <= R_floor (flat cap) */
    mpfr_t target_C_hi;
    mpfr_init2(target_C_hi, PREC);
    mpfr_div(target_C_hi, delta_iv->hi, tt2_out->lo, MPFR_RNDU);

    iv_t R_floor, min_R_floor, ch_floor;
    iv_init(&R_floor); iv_init(&min_R_floor); iv_init(&ch_floor);
    iv_sub(&R_floor, &R0_ub, &dR_max_iv);
    mpfr_set_d(min_R_floor.lo, 0.01, MPFR_RNDD);
    mpfr_set_d(min_R_floor.hi, 0.01, MPFR_RNDU);
    if (mpfr_cmp(R_floor.lo, min_R_floor.hi) < 0) iv_set(&R_floor, &min_R_floor);
    mpfr_t R_fl_hi, ch_fl_hi, t_fl, best_min_lo;
    mpfr_init2(R_fl_hi, PREC); mpfr_init2(ch_fl_hi, PREC); mpfr_init2(t_fl, PREC); mpfr_init2(best_min_lo, PREC);
    mpfr_set(R_fl_hi, R_floor.hi, MPFR_RNDU);
    mpfr_cosh(ch_fl_hi, R_fl_hi, MPFR_RNDU);
    mpfr_sub_ui(t_fl, ch_fl_hi, 1, MPFR_RNDU);
    mpfr_ui_div(best_min_lo, 2, t_fl, MPFR_RNDD);
    mpfr_sub(best_min_lo, best_min_lo, inv_denom_R0_hi, MPFR_RNDD);
    mpfr_add(best_min_lo, best_min_lo, eta_iv->lo, MPFR_RNDD);
    int early_fail = (mpfr_cmp(best_min_lo, target_C_hi) <= 0);

    /* Build R_edges from R0_ub down to R_floor */
    mpfr_t span_fr; mpfr_init2(span_fr, PREC);
    mpfr_sub(span_fr, R0_ub.hi, R_floor.lo, MPFR_RNDU);
    double dR_span = mpfr_get_d(span_fr, MPFR_RNDU);
    mpfr_clear(span_fr);

    long dR_raw[256];
    int ndR_raw = 0;
    dR_raw[ndR_raw++] = 0;
    double cap5 = dR_span < 0.05 ? dR_span : 0.05;
    for (int k = 0; k < 10; k++) {
        double v = 1e-4 * pow(cap5 / 1e-4, (double)k / 9.0);
        dR_raw[ndR_raw++] = (long)llround(v * 1e7);
    }
    if (dR_span > 0.05) {
        for (int k = 1; k < n_R; k++) {
            double v = 0.05 + (dR_span - 0.05) * (double)k / (double)(n_R - 1);
            dR_raw[ndR_raw++] = (long)llround(v * 1e7);
        }
    }
    long dR_span_l = (long)ceil(dR_span * 1e7);
    qsort(dR_raw, (size_t)ndR_raw, sizeof(long), cmp_long);
    long dR_uniq[256];
    int ndR = 0;
    for (int i = 0; i < ndR_raw; i++) {
        if (dR_raw[i] < dR_span_l && (ndR == 0 || dR_raw[i] != dR_uniq[ndR - 1])) dR_uniq[ndR++] = dR_raw[i];
    }
    int n_R_edges = ndR + 1;
    iv_t *R_edges = malloc((size_t)n_R_edges * sizeof(iv_t));
    for (int i = 0; i < ndR; i++) {
        iv_init(&R_edges[i]);
        mpq_t qd; mpq_init(qd); mpq_set_si(qd, dR_uniq[i], 10000000L); mpq_canonicalize(qd);
        iv_t iqd; iv_init(&iqd); iv_set_q(&iqd, qd);
        iv_sub(&R_edges[i], &R0_ub, &iqd);
        iv_clear(&iqd); mpq_clear(qd);
    }
    iv_init(&R_edges[ndR]);
    iv_set(&R_edges[ndR], &R_floor);

    /* q grid on [0, 1/3] */
    mpq_t q_pts[32];
    int nq = 0;
    mpq_init(q_pts[nq]); mpq_set_ui(q_pts[nq], 0, 1); nq++;
    for (int k = 0; k < 14; k++) {
        double v = 1e-5 * pow((1.0 / 3.0) / 1e-5, (double)k / 13.0);
        long lv = (long)llround(v * 1e7);
        mpq_t qv; mpq_init(qv); mpq_set_si(qv, lv, 10000000L); mpq_canonicalize(qv);
        mpq_t third; mpq_init(third); mpq_set_ui(third, 1, 3);
        if (mpq_cmp(qv, q_pts[nq - 1]) > 0 && mpq_cmp(qv, third) < 0) {
            mpq_init(q_pts[nq]); mpq_set(q_pts[nq], qv); nq++;
        }
        mpq_clear(qv); mpq_clear(third);
    }
    mpq_init(q_pts[nq]); mpq_set_ui(q_pts[nq], 1, 3); nq++;

    /* Scratch arrays */
    mpfr_t *Sp = malloc((size_t)nbins * sizeof(mpfr_t));
    mpfr_t *Sn = malloc((size_t)nbins * sizeof(mpfr_t));
    mpfr_t *X2n = malloc((size_t)nbins * sizeof(mpfr_t));
    mpfr_t *X2f = malloc((size_t)nbins * sizeof(mpfr_t));
    mpfr_t *X3n = malloc((size_t)nbins * sizeof(mpfr_t));
    mpfr_t *X3f = malloc((size_t)nbins * sizeof(mpfr_t));
    mpfr_t *X2p = malloc((size_t)nbins * sizeof(mpfr_t));
    mpfr_t *X2m = malloc((size_t)nbins * sizeof(mpfr_t));
    mpfr_t *X3p = malloc((size_t)nbins * sizeof(mpfr_t));
    mpfr_t *X3m = malloc((size_t)nbins * sizeof(mpfr_t));
    for (int k = 0; k < nbins; k++) {
        mpfr_init2(Sp[k], PREC); mpfr_init2(Sn[k], PREC);
        mpfr_init2(X2n[k], PREC); mpfr_init2(X2f[k], PREC);
        mpfr_init2(X3n[k], PREC); mpfr_init2(X3f[k], PREC);
        mpfr_init2(X2p[k], PREC); mpfr_init2(X2m[k], PREC);
        mpfr_init2(X3p[k], PREC); mpfr_init2(X3m[k], PREC);
    }

    mpfr_t two_pi_hi, two_pi_lo;
    mpfr_init2(two_pi_hi, PREC); mpfr_init2(two_pi_lo, PREC);
    mpfr_mul_ui(two_pi_hi, pi_iv->hi, 2, MPFR_RNDU);
    mpfr_mul_ui(two_pi_lo, pi_iv->lo, 2, MPFR_RNDD);

    mpfr_t chRa_lo, chRb_hi, sh2_lo, ch2Ra_lo, del2_ub, val_lo, a2_lo, b2_hi, a3_lo, b3_hi, dtmp, nR_lo, nL_hi;
    mpfr_init2(chRa_lo, PREC); mpfr_init2(chRb_hi, PREC); mpfr_init2(sh2_lo, PREC);
    mpfr_init2(ch2Ra_lo, PREC); mpfr_init2(del2_ub, PREC); mpfr_init2(val_lo, PREC);
    mpfr_init2(a2_lo, PREC); mpfr_init2(b2_hi, PREC); mpfr_init2(a3_lo, PREC); mpfr_init2(b3_hi, PREC);
    mpfr_init2(dtmp, PREC); mpfr_init2(nR_lo, PREC); mpfr_init2(nL_hi, PREC);

    for (int j = 0; j < n_R_edges - 1 && !early_fail; j++) {
        mpfr_cosh(chRa_lo, R_edges[j + 1].lo, MPFR_RNDD);
        mpfr_cosh(chRb_hi, R_edges[j].hi, MPFR_RNDU);
        mpfr_sinh(dtmp, R_edges[j + 1].lo, MPFR_RNDD);
        mpfr_sqr(sh2_lo, dtmp, MPFR_RNDD);

        /* --- m = 2 --- */
        mpfr_mul_ui(dtmp, R_edges[j + 1].lo, 2, MPFR_RNDD);
        mpfr_cosh(ch2Ra_lo, dtmp, MPFR_RNDD);
        int idx2 = inv_ch_lb_idx(ch2Ra_lo, tab_ch_hi, tab_n);
        if (idx2 < 0) mpfr_set_ui(del2_ub, 0, MPFR_RNDU);
        else {
            mpfr_sub(del2_ub, pi_iv->hi, tab_phi[idx2].lo, MPFR_RNDU);
            if (mpfr_cmp_ui(del2_ub, 0) < 0) mpfr_set_ui(del2_ub, 0, MPFR_RNDU);
        }
        int n2 = (mpfr_cmp_d(del2_ub, 1e-7) > 0) ? n_sub : 1;
        for (int k2 = 0; k2 < n2; k2++) {
            mpfr_mul_ui(a2_lo, del2_ub, (unsigned long)k2, MPFR_RNDD);
            mpfr_div_ui(a2_lo, a2_lo, (unsigned long)n2, MPFR_RNDD);
            mpfr_mul_ui(b2_hi, del2_ub, (unsigned long)(k2 + 1), MPFR_RNDU);
            mpfr_div_ui(b2_hi, b2_hi, (unsigned long)n2, MPFR_RNDU);
            for (int k = 0; k < nbins; k++) {
                min_circle_dist_lo(dtmp, th_L[k].lo, th_R[k].hi, a2_lo, b2_hi, pi_iv);
                f_upper_from_tab(X2p[k], dtmp, tab_phi, tab_f_hi, tab_n, pi_iv);
                mpfr_neg(nR_lo, th_R[k].hi, MPFR_RNDD);
                mpfr_neg(nL_hi, th_L[k].lo, MPFR_RNDU);
                min_circle_dist_lo(dtmp, nR_lo, nL_hi, a2_lo, b2_hi, pi_iv);
                f_upper_from_tab(X2m[k], dtmp, tab_phi, tab_f_hi, tab_n, pi_iv);

                mpfr_add(Sp[k], X1_hi[k], X2p[k], MPFR_RNDU);
                mpfr_div_ui(Sp[k], Sp[k], 2, MPFR_RNDU);
                mpfr_add(Sn[k], X1_hi[k], X2m[k], MPFR_RNDU);
                mpfr_div_ui(Sn[k], Sn[k], 2, MPFR_RNDU);
            }
            score_sides_iv(val_lo, Sp, Sn, nbins, dth_iv, chRa_lo, chRb_hi, inv_denom_R0_hi, eta_iv->lo);
            if (mpfr_cmp(val_lo, best_min_lo) < 0) mpfr_set(best_min_lo, val_lo, MPFR_RNDD);
        }

        /* --- m = 3 --- */
        for (int iq = 0; iq < nq - 1; iq++) {
            mpq_t p3_hi, tmpq, p3_pts[32];
            mpq_init(p3_hi); mpq_init(tmpq);
            mpq_set_ui(tmpq, 1, 1);
            mpq_add(p3_hi, tmpq, q_pts[iq + 1]);
            mpq_div_2exp(p3_hi, p3_hi, 2);

            int np3 = 0;
            mpq_init(p3_pts[np3]); mpq_set(p3_pts[np3], q_pts[iq]); np3++;
            double qad = mpq_get_d(q_pts[iq]);
            if (qad < 0.02) {
                double base = qad > 1e-5 ? qad : 1e-5;
                for (int k = 0; k < 4; k++) {
                    double v = base * pow(0.04 / base, (double)k / 3.0);
                    mpq_t pf; mpq_init(pf); mpq_set_si(pf, (long)llround(v * 1e7), 10000000L); mpq_canonicalize(pf);
                    if (mpq_cmp(pf, p3_pts[np3 - 1]) > 0 && mpq_cmp(pf, p3_hi) < 0) {
                        mpq_init(p3_pts[np3]); mpq_set(p3_pts[np3], pf); np3++;
                    }
                    mpq_clear(pf);
                }
                mpq_t q04; mpq_init(q04); mpq_set_ui(q04, 4, 100);
                for (int k = 1; k < 8; k++) {
                    mpq_t pf, df, kf; mpq_init(pf); mpq_init(df); mpq_init(kf);
                    mpq_sub(df, p3_hi, q04);
                    mpq_set_ui(kf, (unsigned long)k, 8);
                    mpq_mul(pf, df, kf);
                    mpq_add(pf, pf, q04);
                    if (mpq_cmp(pf, p3_pts[np3 - 1]) > 0 && mpq_cmp(pf, p3_hi) < 0) {
                        mpq_init(p3_pts[np3]); mpq_set(p3_pts[np3], pf); np3++;
                    }
                    mpq_clear(pf); mpq_clear(df); mpq_clear(kf);
                }
                mpq_clear(q04);
            } else {
                for (int k = 1; k < 8; k++) {
                    mpq_t pf, df, kf; mpq_init(pf); mpq_init(df); mpq_init(kf);
                    mpq_sub(df, p3_hi, q_pts[iq]);
                    mpq_set_ui(kf, (unsigned long)k, 8);
                    mpq_mul(pf, df, kf);
                    mpq_add(pf, pf, q_pts[iq]);
                    if (mpq_cmp(pf, p3_pts[np3 - 1]) > 0 && mpq_cmp(pf, p3_hi) < 0) {
                        mpq_init(p3_pts[np3]); mpq_set(p3_pts[np3], pf); np3++;
                    }
                    mpq_clear(pf); mpq_clear(df); mpq_clear(kf);
                }
            }
            mpq_init(p3_pts[np3]); mpq_set(p3_pts[np3], p3_hi); np3++;

            for (int ip = 0; ip < np3 - 1; ip++) {
                mpq_t qb_eff, p2_min, p2_max, d12, d23, d31, halfq, oneq, twoq, r_tmp;
                mpq_init(qb_eff); mpq_init(p2_min); mpq_init(p2_max);
                mpq_init(d12); mpq_init(d23); mpq_init(d31);
                mpq_init(halfq); mpq_init(oneq); mpq_init(twoq); mpq_init(r_tmp);
                mpq_set_ui(halfq, 1, 2); mpq_set_ui(oneq, 1, 1); mpq_set_ui(twoq, 2, 1);

                mpq_set(qb_eff, mpq_cmp(q_pts[iq + 1], p3_pts[ip + 1]) <= 0 ? q_pts[iq + 1] : p3_pts[ip + 1]);
                if (mpq_cmp(qb_eff, q_pts[iq]) < 0) goto cleanup_box;

                /* p2_min = max(p3a, (1+qa)/2 - p3b) */
                mpq_add(r_tmp, oneq, q_pts[iq]); mpq_div_2exp(r_tmp, r_tmp, 1); mpq_sub(r_tmp, r_tmp, p3_pts[ip + 1]);
                mpq_set(p2_min, mpq_cmp(p3_pts[ip], r_tmp) >= 0 ? p3_pts[ip] : r_tmp);

                /* p2_max = min((1-qa)/2, (1+qb_eff)/2 - p3a) */
                mpq_sub(p2_max, oneq, q_pts[iq]); mpq_div_2exp(p2_max, p2_max, 1);
                mpq_add(r_tmp, oneq, qb_eff); mpq_div_2exp(r_tmp, r_tmp, 1); mpq_sub(r_tmp, r_tmp, p3_pts[ip]);
                if (mpq_cmp(r_tmp, p2_max) < 0) mpq_set(p2_max, r_tmp);
                if (mpq_cmp(p2_max, p2_min) < 0) goto cleanup_box;

                /* d12 = (2/(1-qa)) * (1 - min(1/2, qb_eff/(2*p2_min))) */
                if (mpq_sgn(p2_min) <= 0) mpq_set(r_tmp, halfq);
                else {
                    mpq_mul_2exp(d12, p2_min, 1);
                    mpq_div(r_tmp, qb_eff, d12);
                    if (mpq_cmp(r_tmp, halfq) > 0) mpq_set(r_tmp, halfq);
                }
                mpq_sub(d12, oneq, r_tmp);
                mpq_sub(r_tmp, oneq, q_pts[iq]);
                mpq_div(r_tmp, twoq, r_tmp);
                mpq_mul(d12, d12, r_tmp);

                /* d31 = (2/(1-qa)) * (1 - min(1/2, qb_eff/(2*p3a))) */
                if (mpq_sgn(p3_pts[ip]) <= 0) mpq_set(r_tmp, halfq);
                else {
                    mpq_mul_2exp(d31, p3_pts[ip], 1);
                    mpq_div(r_tmp, qb_eff, d31);
                    if (mpq_cmp(r_tmp, halfq) > 0) mpq_set(r_tmp, halfq);
                }
                mpq_sub(d31, oneq, r_tmp);
                mpq_sub(r_tmp, oneq, q_pts[iq]);
                mpq_div(r_tmp, twoq, r_tmp);
                mpq_mul(d31, d31, r_tmp);

                /* d23 = qa / (2 * p2_max * p3b) */
                if (mpq_sgn(p3_pts[ip + 1]) <= 0) mpq_set_ui(d23, 0, 1);
                else {
                    mpq_mul(r_tmp, p2_max, p3_pts[ip + 1]);
                    mpq_mul_2exp(r_tmp, r_tmp, 1);
                    mpq_div(d23, q_pts[iq], r_tmp);
                }

                {
                    mpfr_t t12, t23, t31, ph12, ph23, ph31, phsum, del12, del31, vA, vB, vc;
                    mpfr_init2(t12, PREC); mpfr_init2(t23, PREC); mpfr_init2(t31, PREC);
                    mpfr_init2(ph12, PREC); mpfr_init2(ph23, PREC); mpfr_init2(ph31, PREC);
                    mpfr_init2(phsum, PREC); mpfr_init2(del12, PREC); mpfr_init2(del31, PREC);
                    mpfr_init2(vA, PREC); mpfr_init2(vB, PREC); mpfr_init2(vc, PREC);

                    mpfr_set_q(t12, d12, MPFR_RNDD); mpfr_mul(t12, t12, sh2_lo, MPFR_RNDD); mpfr_add_ui(t12, t12, 1, MPFR_RNDD);
                    mpfr_set_q(t23, d23, MPFR_RNDD); mpfr_mul(t23, t23, sh2_lo, MPFR_RNDD); mpfr_add_ui(t23, t23, 1, MPFR_RNDD);
                    mpfr_set_q(t31, d31, MPFR_RNDD); mpfr_mul(t31, t31, sh2_lo, MPFR_RNDD); mpfr_add_ui(t31, t31, 1, MPFR_RNDD);

                    int i12 = inv_ch_lb_idx(t12, tab_ch_hi, tab_n);
                    int i23 = inv_ch_lb_idx(t23, tab_ch_hi, tab_n);
                    int i31 = inv_ch_lb_idx(t31, tab_ch_hi, tab_n);
                    if (i12 < 0 || i23 < 0 || i31 < 0) goto cleanup_inner;

                    mpfr_set(ph12, tab_phi[i12].lo, MPFR_RNDD);
                    mpfr_set(ph23, tab_phi[i23].lo, MPFR_RNDD);
                    mpfr_set(ph31, tab_phi[i31].lo, MPFR_RNDD);
                    mpfr_add(phsum, ph12, ph23, MPFR_RNDD);
                    mpfr_add(phsum, phsum, ph31, MPFR_RNDD);
                    if (mpfr_cmp(phsum, two_pi_hi) > 0) goto cleanup_inner; /* PRUNED */

                    mpfr_sub(del12, pi_iv->hi, ph12, MPFR_RNDU);
                    if (mpfr_cmp_ui(del12, 0) < 0) mpfr_set_ui(del12, 0, MPFR_RNDU);
                    mpfr_sub(del31, pi_iv->hi, ph31, MPFR_RNDU);
                    if (mpfr_cmp_ui(del31, 0) < 0) mpfr_set_ui(del31, 0, MPFR_RNDU);

                    iv_t qa_iv, qb_iv, p3a_iv, p3b_iv;
                    iv_init(&qa_iv); iv_init(&qb_iv); iv_init(&p3a_iv); iv_init(&p3b_iv);
                    iv_set_q(&qa_iv, q_pts[iq]); iv_set_q(&qb_iv, qb_eff);
                    iv_set_q(&p3a_iv, p3_pts[ip]); iv_set_q(&p3b_iv, p3_pts[ip + 1]);

                    /* Coarse check */
                    for (int k = 0; k < nbins; k++) {
                        mpfr_sub(dtmp, th_L[k].lo, del12, MPFR_RNDD);
                        if (mpfr_cmp_ui(dtmp, 0) < 0) mpfr_set_ui(dtmp, 0, MPFR_RNDD);
                        f_upper_from_tab(X2n[k], dtmp, tab_phi, tab_f_hi, tab_n, pi_iv);

                        mpfr_sub(dtmp, two_pi_lo, th_R[k].hi, MPFR_RNDD);
                        mpfr_sub(dtmp, dtmp, del12, MPFR_RNDD);
                        if (mpfr_cmp_ui(dtmp, 0) < 0) mpfr_set_ui(dtmp, 0, MPFR_RNDD);
                        if (mpfr_cmp(th_L[k].lo, dtmp) < 0) mpfr_set(dtmp, th_L[k].lo, MPFR_RNDD);
                        f_upper_from_tab(X2f[k], dtmp, tab_phi, tab_f_hi, tab_n, pi_iv);

                        mpfr_sub(dtmp, th_L[k].lo, del31, MPFR_RNDD);
                        if (mpfr_cmp_ui(dtmp, 0) < 0) mpfr_set_ui(dtmp, 0, MPFR_RNDD);
                        f_upper_from_tab(X3n[k], dtmp, tab_phi, tab_f_hi, tab_n, pi_iv);

                        mpfr_sub(dtmp, two_pi_lo, th_R[k].hi, MPFR_RNDD);
                        mpfr_sub(dtmp, dtmp, del31, MPFR_RNDD);
                        if (mpfr_cmp_ui(dtmp, 0) < 0) mpfr_set_ui(dtmp, 0, MPFR_RNDD);
                        if (mpfr_cmp(th_L[k].lo, dtmp) < 0) mpfr_set(dtmp, th_L[k].lo, MPFR_RNDD);
                        f_upper_from_tab(X3f[k], dtmp, tab_phi, tab_f_hi, tab_n, pi_iv);
                    }
                    combine_S_hi_mpfr(Sp, nbins, X1_hi, X2n, X3n, &qa_iv, &qb_iv, &p3a_iv, &p3b_iv);
                    combine_S_hi_mpfr(Sn, nbins, X1_hi, X2f, X3f, &qa_iv, &qb_iv, &p3a_iv, &p3b_iv);
                    score_sides_iv(vA, Sp, Sn, nbins, dth_iv, chRa_lo, chRb_hi, inv_denom_R0_hi, eta_iv->lo);

                    combine_S_hi_mpfr(Sp, nbins, X1_hi, X2n, X3f, &qa_iv, &qb_iv, &p3a_iv, &p3b_iv);
                    combine_S_hi_mpfr(Sn, nbins, X1_hi, X2f, X3n, &qa_iv, &qb_iv, &p3a_iv, &p3b_iv);
                    score_sides_iv(vB, Sp, Sn, nbins, dth_iv, chRa_lo, chRb_hi, inv_denom_R0_hi, eta_iv->lo);

                    mpfr_set(vc, mpfr_cmp(vA, vB) <= 0 ? vA : vB, MPFR_RNDD);
                    if (mpfr_cmp(vc, target_C_hi) > 0) {
                        if (mpfr_cmp(vc, best_min_lo) < 0) mpfr_set(best_min_lo, vc, MPFR_RNDD);
                    } else {
                        /* Refine (alpha_2, alpha_3) */
                        int n2s = (mpfr_cmp_d(del12, 1e-7) > 0) ? n_sub : 1;
                        int n3s = (mpfr_cmp_d(del31, 1e-7) > 0) ? (2 * n_sub) : 1;
                        int has_box = 0;
                        mpfr_t box_min; mpfr_init2(box_min, PREC);
                        for (int k2 = 0; k2 < n2s && !early_fail; k2++) {
                            mpfr_mul_ui(a2_lo, del12, (unsigned long)k2, MPFR_RNDD);
                            mpfr_div_ui(a2_lo, a2_lo, (unsigned long)n2s, MPFR_RNDD);
                            mpfr_mul_ui(b2_hi, del12, (unsigned long)(k2 + 1), MPFR_RNDU);
                            mpfr_div_ui(b2_hi, b2_hi, (unsigned long)n2s, MPFR_RNDU);
                            for (int k = 0; k < nbins; k++) {
                                min_circle_dist_lo(dtmp, th_L[k].lo, th_R[k].hi, a2_lo, b2_hi, pi_iv);
                                f_upper_from_tab(X2p[k], dtmp, tab_phi, tab_f_hi, tab_n, pi_iv);
                                mpfr_neg(nR_lo, th_R[k].hi, MPFR_RNDD);
                                mpfr_neg(nL_hi, th_L[k].lo, MPFR_RNDU);
                                min_circle_dist_lo(dtmp, nR_lo, nL_hi, a2_lo, b2_hi, pi_iv);
                                f_upper_from_tab(X2m[k], dtmp, tab_phi, tab_f_hi, tab_n, pi_iv);
                            }
                            for (int k3 = 0; k3 < n3s && !early_fail; k3++) {
                                /* a3 = -del31 + 2*del31*k3/n3s */
                                mpfr_t step_lo, step_hi; mpfr_init2(step_lo, PREC); mpfr_init2(step_hi, PREC);
                                mpfr_mul_ui(step_lo, del31, (unsigned long)(2 * k3), MPFR_RNDD);
                                mpfr_div_ui(step_lo, step_lo, (unsigned long)n3s, MPFR_RNDD);
                                mpfr_sub(a3_lo, step_lo, del31, MPFR_RNDD);

                                mpfr_mul_ui(step_hi, del31, (unsigned long)(2 * (k3 + 1)), MPFR_RNDU);
                                mpfr_div_ui(step_hi, step_hi, (unsigned long)n3s, MPFR_RNDU);
                                mpfr_sub(b3_hi, step_hi, del31, MPFR_RNDU);
                                mpfr_clear(step_lo); mpfr_clear(step_hi);

                                max_circle_dist_hi(dtmp, a2_lo, b2_hi, a3_lo, b3_hi, pi_iv);
                                if (mpfr_cmp(dtmp, ph23) < 0) continue; /* PRUNED by ph23! */

                                for (int k = 0; k < nbins; k++) {
                                    min_circle_dist_lo(dtmp, th_L[k].lo, th_R[k].hi, a3_lo, b3_hi, pi_iv);
                                    f_upper_from_tab(X3p[k], dtmp, tab_phi, tab_f_hi, tab_n, pi_iv);
                                    mpfr_neg(nR_lo, th_R[k].hi, MPFR_RNDD);
                                    mpfr_neg(nL_hi, th_L[k].lo, MPFR_RNDU);
                                    min_circle_dist_lo(dtmp, nR_lo, nL_hi, a3_lo, b3_hi, pi_iv);
                                    f_upper_from_tab(X3m[k], dtmp, tab_phi, tab_f_hi, tab_n, pi_iv);
                                }
                                combine_S_hi_mpfr(Sp, nbins, X1_hi, X2p, X3p, &qa_iv, &qb_iv, &p3a_iv, &p3b_iv);
                                combine_S_hi_mpfr(Sn, nbins, X1_hi, X2m, X3m, &qa_iv, &qb_iv, &p3a_iv, &p3b_iv);
                                score_sides_iv(val_lo, Sp, Sn, nbins, dth_iv, chRa_lo, chRb_hi, inv_denom_R0_hi, eta_iv->lo);
                                if (mpfr_cmp(val_lo, target_C_hi) <= 0) {
                                    mpfr_set(best_min_lo, val_lo, MPFR_RNDD);
                                    early_fail = 1;
                                }
                                if (!has_box || mpfr_cmp(val_lo, box_min) < 0) {
                                    mpfr_set(box_min, val_lo, MPFR_RNDD);
                                    has_box = 1;
                                }
                            }
                        }
                        if (has_box && mpfr_cmp(box_min, best_min_lo) < 0) {
                            mpfr_set(best_min_lo, box_min, MPFR_RNDD);
                        }
                        mpfr_clear(box_min);
                    }
                    iv_clear(&qa_iv); iv_clear(&qb_iv); iv_clear(&p3a_iv); iv_clear(&p3b_iv);

cleanup_inner:
                    mpfr_clear(t12); mpfr_clear(t23); mpfr_clear(t31);
                    mpfr_clear(ph12); mpfr_clear(ph23); mpfr_clear(ph31);
                    mpfr_clear(phsum); mpfr_clear(del12); mpfr_clear(del31);
                    mpfr_clear(vA); mpfr_clear(vB); mpfr_clear(vc);
                }

cleanup_box:
                mpq_clear(qb_eff); mpq_clear(p2_min); mpq_clear(p2_max);
                mpq_clear(d12); mpq_clear(d23); mpq_clear(d31);
                mpq_clear(halfq); mpq_clear(oneq); mpq_clear(twoq); mpq_clear(r_tmp);
            }
            for (int ip = 0; ip < np3; ip++) mpq_clear(p3_pts[ip]);
            mpq_clear(p3_hi); mpq_clear(tmpq);
        }
    }

    mpfr_t cert_delta_lo, diff_d;
    mpfr_init2(cert_delta_lo, PREC); mpfr_init2(diff_d, PREC);
    mpfr_mul(cert_delta_lo, tt2_out->lo, best_min_lo, MPFR_RNDD);
    mpfr_sub(diff_d, cert_delta_lo, delta_iv->hi, MPFR_RNDD);
    int ok = (!early_fail && mpfr_cmp_ui(diff_d, 0) > 0);
    *delta_margin_out = mpfr_get_d(diff_d, MPFR_RNDD);
    mpfr_clear(cert_delta_lo); mpfr_clear(diff_d); mpfr_clear(target_C_hi);

    /* Free allocations */
    mpfr_clear(chRa_lo); mpfr_clear(chRb_hi); mpfr_clear(sh2_lo);
    mpfr_clear(ch2Ra_lo); mpfr_clear(del2_ub); mpfr_clear(val_lo);
    mpfr_clear(a2_lo); mpfr_clear(b2_hi); mpfr_clear(a3_lo); mpfr_clear(b3_hi);
    mpfr_clear(dtmp); mpfr_clear(nR_lo); mpfr_clear(nL_hi);
    mpfr_clear(two_pi_hi); mpfr_clear(two_pi_lo);
    mpfr_clear(inv_denom_R0_hi); mpfr_clear(chR0_m1);
    mpfr_clear(R_fl_hi); mpfr_clear(ch_fl_hi); mpfr_clear(t_fl); mpfr_clear(best_min_lo);
    iv_clear(&R_floor); iv_clear(&min_R_floor); iv_clear(&ch_floor);
    for (int i = 0; i < n_R_edges; i++) iv_clear(&R_edges[i]);
    free(R_edges);
    for (int i = 0; i < nq; i++) mpq_clear(q_pts[i]);
    for (int k = 0; k < nbins; k++) {
        iv_clear(&th_L[k]); iv_clear(&th_R[k]); iv_clear(&dth_iv[k]);
        mpfr_clear(X1_hi[k]);
        mpfr_clear(Sp[k]); mpfr_clear(Sn[k]);
        mpfr_clear(X2n[k]); mpfr_clear(X2f[k]); mpfr_clear(X3n[k]); mpfr_clear(X3f[k]);
        mpfr_clear(X2p[k]); mpfr_clear(X2m[k]); mpfr_clear(X3p[k]); mpfr_clear(X3m[k]);
    }
    free(th_L); free(th_R); free(dth_iv); free(X1_hi);
    free(Sp); free(Sn); free(X2n); free(X2f); free(X3n); free(X3f);
    free(X2p); free(X2m); free(X3p); free(X3m);
    for (int k = 0; k <= tab_n; k++) {
        iv_clear(&tab_phi[k]); mpfr_clear(tab_ch_hi[k]); mpfr_clear(tab_f_hi[k]);
    }
    free(tab_phi); free(tab_ch_hi); free(tab_f_hi);
    iv_clear(&r_iv); iv_clear(&R0_ub); iv_clear(&half_R0); iv_clear(&tau0_c); iv_clear(&tau0_sq_c);
    iv_clear(&one); iv_clear(&inv_tt2); iv_clear(&chR0_c); iv_clear(&dR_max_iv);
    return ok;
}

static int verify_one(const char *path) {
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    cert_t cert;
    if (!load_cert_json(path, &cert)) {
        fprintf(stderr, "[MPFR-320 FAIL] JSON parse error: %s\n", path);
        return 0;
    }

    int is_strip = (strcmp(cert.mode, "strip_jung") == 0);
    int is_kirsz = (strcmp(cert.mode, "exact_kirszbraun") == 0);
    int is_mj = (strcmp(cert.mode, "minkowski_jensen") == 0);
    if (!(is_strip || is_kirsz || is_mj)) {
        fprintf(stderr, "[MPFR-320 FAIL] Unknown mode: %s\n", cert.mode);
        clear_cert(&cert);
        return 0;
    }

    /* 1. Exact rational structural & domain checks */
    mpq_t zero, one, c2;
    mpq_init(zero); mpq_init(one); mpq_init(c2);
    mpq_set_ui(zero, 0, 1); mpq_set_ui(one, 1, 1);
    mpq_mul(c2, cert.c, cert.c);

    if (!(mpq_cmp(zero, cert.c) < 0 && mpq_cmp(cert.c, one) < 0 &&
          mpq_cmp(c2, cert.R) < 0 && mpq_cmp(cert.R, cert.R1) < 0 &&
          mpq_cmp(cert.R1, cert.R2) < 0 && mpq_cmp(cert.R2, one) < 0 &&
          mpq_sgn(cert.K_tail) > 0 && cert.n_atoms >= 2 && cert.N_green >= 1)) {
        fprintf(stderr, "[MPFR-320 FAIL] Domain ordering check failed for %s\n", cert.name);
        mpq_clear(zero); mpq_clear(one); mpq_clear(c2); clear_cert(&cert);
        return 0;
    }

    mpq_t w_sum, m0_sum, tmpq;
    mpq_init(w_sum); mpq_init(m0_sum); mpq_init(tmpq);
    mpq_set_ui(w_sum, 0, 1); mpq_set_ui(m0_sum, 0, 1);

    for (int i = 0; i < cert.n_atoms; i++) {
        if (mpq_sgn(cert.atoms[i].w) <= 0 || mpq_sgn(cert.atoms[i].eta) < 0 || mpq_sgn(cert.atoms[i].delta) < 0) {
            fprintf(stderr, "[MPFR-320 FAIL] Non-positive w or negative eta/delta at atom %d\n", i);
            goto fail_q;
        }
        if (i == 0) {
            if (mpq_cmp(cert.atoms[0].t, c2) < 0 || mpq_sgn(cert.atoms[0].delta) != 0 || mpq_sgn(cert.atoms[0].eta) != 0) {
                fprintf(stderr, "[MPFR-320 FAIL] Boundary atom 0 invalid\n");
                goto fail_q;
            }
        } else {
            if (mpq_cmp(cert.atoms[i].t, cert.atoms[i - 1].t) <= 0) {
                fprintf(stderr, "[MPFR-320 FAIL] Atoms not strictly increasing at %d\n", i);
                goto fail_q;
            }
        }
        if (!is_mj && (mpq_sgn(cert.atoms[i].eta) != 0 || mpq_sgn(cert.atoms[i].delta) != 0)) {
            fprintf(stderr, "[MPFR-320 FAIL] Nonzero eta/delta in non-MJ mode at %d\n", i);
            goto fail_q;
        }
        mpq_add(w_sum, w_sum, cert.atoms[i].w);
        mpq_add(tmpq, one, cert.atoms[i].delta);
        mpq_mul(tmpq, tmpq, cert.atoms[i].w);
        mpq_add(m0_sum, m0_sum, tmpq);
    }
    if (mpq_cmp(cert.atoms[cert.n_atoms - 1].t, cert.R) != 0) {
        fprintf(stderr, "[MPFR-320 FAIL] Last atom t_m != R\n");
        goto fail_q;
    }

    /* 2. Exact rational M0 and K1 tail checks */
    if (mpq_cmp(w_sum, cert.R) > 0) {
        fprintf(stderr, "[MPFR-320 FAIL] M0 mass violated: sum w_j > R\n");
        goto fail_q;
    }
    if (mpq_cmp(m0_sum, cert.R) < 0) {
        fprintf(stderr, "[MPFR-320 FAIL] M0 zeroth moment violated: sum w_j(1+delta_j) < R\n");
        goto fail_q;
    }
    mpq_set_ui(tmpq, cert.K1 + 1, 1);
    mpq_mul(tmpq, tmpq, cert.atoms[cert.n_atoms - 1].w);
    if (mpq_cmp(tmpq, cert.R) < 0) {
        fprintf(stderr, "[MPFR-320 FAIL] K1 tail failed: w_m*(K1+1) < R\n");
        goto fail_q;
    }

    /* 3. Interval verification */
    iv_t pi_iv, c_iv, R_iv, R1_iv, R2_iv, K_tail_iv, one_iv, L_iv;
    iv_init(&pi_iv); iv_init(&c_iv); iv_init(&R_iv); iv_init(&R1_iv);
    iv_init(&R2_iv); iv_init(&K_tail_iv); iv_init(&one_iv); iv_init(&L_iv);
    iv_set_pi(&pi_iv);
    iv_set_q(&c_iv, cert.c); iv_set_q(&R_iv, cert.R);
    iv_set_q(&R1_iv, cert.R1); iv_set_q(&R2_iv, cert.R2);
    iv_set_q(&K_tail_iv, cert.K_tail); iv_set_ui(&one_iv, 1);
    {
        iv_t invc; iv_init(&invc);
        iv_div(&invc, &one_iv, &c_iv);
        iv_log(&L_iv, &invc);
        iv_clear(&invc);
    }

    double k_tail_margin = 0.0;
    if (!verify_tail_slope_iv(cert.mode, &c_iv, &R_iv, &K_tail_iv, &pi_iv, &k_tail_margin)) {
        fprintf(stderr, "[MPFR-320 FAIL] K_tail analytic bound failed (margin=%.3e)\n", k_tail_margin);
        goto fail_iv;
    }

    int m = cert.n_atoms;
    iv_t t_iv[MAX_ATOMS], w_iv[MAX_ATOMS], tau2_iv[MAX_ATOMS], w_tau2_iv[MAX_ATOMS];
    for (int i = 0; i < m; i++) {
        iv_init(&t_iv[i]); iv_init(&w_iv[i]); iv_init(&tau2_iv[i]); iv_init(&w_tau2_iv[i]);
        iv_set_q(&t_iv[i], cert.atoms[i].t);
        iv_set_q(&w_iv[i], cert.atoms[i].w);
    }

    double min_delta_margin = 1e30;
    int has_delta = 0;

    for (int i = 0; i < m; i++) {
        if (mpq_cmp(cert.atoms[i].t, c2) == 0) {
            iv_set_ui(&tau2_iv[i], 1);
            continue;
        }
        iv_t r_iv; iv_init(&r_iv); iv_sqrt(&r_iv, &t_iv[i]);
        if (is_strip) {
            iv_t x_iv, s0, s02, sinx, sinx2, d2, d2_2, one_m_d22, S, S2, root, tau, t1, t2, two, three;
            iv_init(&x_iv); iv_init(&s0); iv_init(&s02); iv_init(&sinx); iv_init(&sinx2);
            iv_init(&d2); iv_init(&d2_2); iv_init(&one_m_d22); iv_init(&S); iv_init(&S2);
            iv_init(&root); iv_init(&tau); iv_init(&t1); iv_init(&t2); iv_init(&two); iv_init(&three);
            iv_set_ui(&two, 2); iv_set_ui(&three, 3);

            iv_div(&t1, &r_iv, &c_iv); iv_log(&t2, &t1); iv_mul(&t1, &pi_iv, &t2); iv_div(&x_iv, &t1, &L_iv);
            iv_mul(&t1, &pi_iv, &pi_iv); iv_div_ui(&t2, &t1, 2); iv_div(&t1, &t2, &L_iv); iv_sinh(&s0, &t1);
            iv_sqr(&s02, &s0);
            iv_sin_0_pi(&sinx, &x_iv, &pi_iv); iv_sqr(&sinx2, &sinx);
            iv_add(&t1, &s02, &sinx2); iv_div(&d2, &s02, &t1);
            iv_sqr(&d2_2, &d2); iv_sub(&one_m_d22, &one_iv, &d2_2); iv_sqrt(&t1, &one_m_d22);
            iv_sqrt(&t2, &three); iv_div(&t2, &two, &t2);
            iv_mul(&S, &t2, &d2); iv_div(&S, &S, &t1);
            iv_sqr(&S2, &S); iv_add(&t1, &one_iv, &S2); iv_sqrt(&root, &t1);
            iv_add(&t2, &one_iv, &root); iv_div(&tau, &S, &t2);
            iv_sqr(&tau2_iv[i], &tau);

            iv_clear(&x_iv); iv_clear(&s0); iv_clear(&s02); iv_clear(&sinx); iv_clear(&sinx2);
            iv_clear(&d2); iv_clear(&d2_2); iv_clear(&one_m_d22); iv_clear(&S); iv_clear(&S2);
            iv_clear(&root); iv_clear(&tau); iv_clear(&t1); iv_clear(&t2); iv_clear(&two); iv_clear(&three);
        } else {
            iv_t c_over_r, g1, Cr, G_pi, negG, d_ub, R0_iv, half_R0, tau0_iv;
            iv_init(&c_over_r); iv_init(&g1); iv_init(&Cr); iv_init(&G_pi);
            iv_init(&negG); iv_init(&d_ub); iv_init(&R0_iv); iv_init(&half_R0); iv_init(&tau0_iv);

            iv_div(&c_over_r, &c_iv, &r_iv);
            gA_partial_iv(&g1, &c_iv, &r_iv, &r_iv, &pi_iv, cert.N_green, &pi_iv);
            gA_partial_iv(&Cr, &c_iv, &r_iv, &c_over_r, &pi_iv, cert.N_green, &pi_iv);
            iv_add(&G_pi, &g1, &Cr);
            iv_neg(&negG, &G_pi);
            iv_exp(&d_ub, &negG);
            iv_atanh(&R0_iv, &d_ub);
            iv_div_ui(&half_R0, &R0_iv, 2);
            iv_tanh(&tau0_iv, &half_R0);

            if (mpq_sgn(cert.atoms[i].delta) > 0) {
                iv_t eta_iv, delta_iv;
                iv_init(&eta_iv); iv_init(&delta_iv);
                iv_set_q(&eta_iv, cert.atoms[i].eta);
                iv_set_q(&delta_iv, cert.atoms[i].delta);
                double dm = 0.0;
                int ok_mj = verify_minkowski_jensen_atom_mpfr(
                    &c_iv, &t_iv[i], &eta_iv, &delta_iv, &R0_iv, &Cr, cert.N_green,
                    cert.mj_n_R, cert.mj_n_th, cert.mj_n_sub, cert.mj_dR_max, &pi_iv,
                    &tau2_iv[i], &dm
                );
                iv_clear(&eta_iv); iv_clear(&delta_iv);
                if (!ok_mj) {
                    fprintf(stderr, "[MPFR-320 FAIL] Minkowski-Jensen check failed at atom %d (margin=%.3e)\n", i, dm);
                    iv_clear(&c_over_r); iv_clear(&g1); iv_clear(&Cr); iv_clear(&G_pi);
                    iv_clear(&negG); iv_clear(&d_ub); iv_clear(&R0_iv); iv_clear(&half_R0); iv_clear(&tau0_iv);
                    iv_clear(&r_iv);
                    goto fail_atoms;
                }
                has_delta = 1;
                if (dm < min_delta_margin) min_delta_margin = dm;
            } else {
                if (mpq_sgn(cert.atoms[i].eta) != 0) {
                    fprintf(stderr, "[MPFR-320 FAIL] Nonzero eta with zero delta at atom %d\n", i);
                    iv_clear(&c_over_r); iv_clear(&g1); iv_clear(&Cr); iv_clear(&G_pi);
                    iv_clear(&negG); iv_clear(&d_ub); iv_clear(&R0_iv); iv_clear(&half_R0); iv_clear(&tau0_iv);
                    iv_clear(&r_iv);
                    goto fail_atoms;
                }
                iv_sqr(&tau2_iv[i], &tau0_iv);
            }
            iv_clear(&c_over_r); iv_clear(&g1); iv_clear(&Cr); iv_clear(&G_pi);
            iv_clear(&negG); iv_clear(&d_ub); iv_clear(&R0_iv); iv_clear(&half_R0); iv_clear(&tau0_iv);
        }
        iv_clear(&r_iv);
    }

    for (int i = 0; i < m; i++) iv_mul_pos(&w_tau2_iv[i], &w_iv[i], &tau2_iv[i]);

    /* 4. K2 analytic tail check */
    double k2_ratio = 0.0;
    {
        iv_t k2_lhs, k2_rhs, ratio, pw, term, d1, d2;
        iv_init(&k2_lhs); iv_init(&k2_rhs); iv_init(&ratio); iv_init(&pw);
        iv_init(&term); iv_init(&d1); iv_init(&d2);
        iv_set_ui(&k2_lhs, 0);
        for (int i = 0; i < m; i++) {
            iv_div(&ratio, &t_iv[i], &R1_iv);
            iv_pow_ui_pos(&pw, &ratio, cert.K2);
            iv_mul_pos(&term, &w_iv[i], &pw);
            iv_add(&k2_lhs, &k2_lhs, &term);
        }
        iv_sub(&d1, &R2_iv, &R1_iv);
        iv_sub(&d2, &one_iv, &R2_iv);
        iv_mul_pos(&term, &d1, &d2);
        iv_mul_pos(&k2_rhs, &K_tail_iv, &term);
        int ok_k2 = (mpfr_cmp(k2_lhs.hi, k2_rhs.lo) < 0);
        iv_div(&ratio, &k2_lhs, &k2_rhs);
        k2_ratio = mpfr_get_d(ratio.hi, MPFR_RNDU);
        iv_clear(&k2_lhs); iv_clear(&k2_rhs); iv_clear(&ratio); iv_clear(&pw);
        iv_clear(&term); iv_clear(&d1); iv_clear(&d2);
        if (!ok_k2) {
            fprintf(stderr, "[MPFR-320 FAIL] K2 tail check failed (ratio=%.3e)\n", k2_ratio);
            goto fail_atoms;
        }
    }

    /* 5. Finite M1 (1..K1-1) and M2 (1..K2-1) checks */
    unsigned long K_max = cert.K1 > cert.K2 ? cert.K1 : cert.K2;
    iv_t t_pow[MAX_ATOMS], R_pow, R_pow_next, rhs1, s1, s2, term, diff1, diff2, rel, tail_k, t_a, t_b;
    for (int i = 0; i < m; i++) { iv_init(&t_pow[i]); iv_set(&t_pow[i], &t_iv[i]); }
    iv_init(&R_pow); iv_init(&R_pow_next); iv_init(&rhs1); iv_init(&s1); iv_init(&s2);
    iv_init(&term); iv_init(&diff1); iv_init(&diff2); iv_init(&rel); iv_init(&tail_k);
    iv_init(&t_a); iv_init(&t_b);
    iv_mul_pos(&R_pow, &R_iv, &R_iv);

    double min_m1_rel = 1e30, min_m2_rel = 1e30;
    unsigned long min_m1_k = 0, min_m2_k = 0;
    int moment_ok = 1;

    for (unsigned long k = 1; k < K_max; k++) {
        if (k % 256 == 0) {
            for (int i = 0; i < m; i++) iv_pow_ui_pos(&t_pow[i], &t_iv[i], k);
            iv_pow_ui_pos(&R_pow, &R_iv, k + 1);
        }
        iv_div_ui(&rhs1, &R_pow, k + 1);

        if (k < cert.K1) {
            iv_set_ui(&s1, 0);
            for (int i = 0; i < m; i++) {
                iv_mul_pos(&term, &w_iv[i], &t_pow[i]);
                iv_add(&s1, &s1, &term);
            }
            iv_sub(&diff1, &s1, &rhs1);
            if (mpfr_cmp_ui(diff1.lo, 0) <= 0) {
                fprintf(stderr, "[MPFR-320 FAIL] M1 failed at k=%lu (diff_lo=%.3e)\n", k, mpfr_get_d(diff1.lo, MPFR_RNDD));
                moment_ok = 0;
                break;
            }
            iv_div(&rel, &diff1, &rhs1);
            double rv = mpfr_get_d(rel.lo, MPFR_RNDD);
            if (rv < min_m1_rel) { min_m1_rel = rv; min_m1_k = k; }
        }

        if (k < cert.K2) {
            iv_set_ui(&s2, 0);
            for (int i = 0; i < m; i++) {
                iv_mul_pos(&term, &w_tau2_iv[i], &t_pow[i]);
                iv_add(&s2, &s2, &term);
            }
            iv_mul_pos(&R_pow_next, &R_pow, &R_iv);
            iv_sub(&t_a, &one_iv, &R_pow); iv_div_ui(&t_a, &t_a, k + 1);
            iv_sub(&t_b, &one_iv, &R_pow_next); iv_div_ui(&t_b, &t_b, k + 2);
            iv_sub(&tail_k, &t_a, &t_b);
            iv_mul(&tail_k, &K_tail_iv, &tail_k);
            iv_add(&t_a, &rhs1, &tail_k);
            iv_sub(&diff2, &t_a, &s2);
            if (mpfr_cmp_ui(diff2.lo, 0) <= 0) {
                fprintf(stderr, "[MPFR-320 FAIL] M2 failed at k=%lu (diff_lo=%.3e)\n", k, mpfr_get_d(diff2.lo, MPFR_RNDD));
                moment_ok = 0;
                break;
            }
            iv_div(&rel, &diff2, &rhs1);
            double rv = mpfr_get_d(rel.lo, MPFR_RNDD);
            if (rv < min_m2_rel) { min_m2_rel = rv; min_m2_k = k; }
        }

        for (int i = 0; i < m; i++) iv_mul_pos(&t_pow[i], &t_pow[i], &t_iv[i]);
        iv_mul_pos(&R_pow, &R_pow, &R_iv);
    }

    for (int i = 0; i < m; i++) iv_clear(&t_pow[i]);
    iv_clear(&R_pow); iv_clear(&R_pow_next); iv_clear(&rhs1); iv_clear(&s1); iv_clear(&s2);
    iv_clear(&term); iv_clear(&diff1); iv_clear(&diff2); iv_clear(&rel); iv_clear(&tail_k);
    iv_clear(&t_a); iv_clear(&t_b);

    if (!moment_ok) goto fail_atoms;

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (double)(ts1.tv_sec - ts0.tv_sec) + 1e-9 * (double)(ts1.tv_nsec - ts0.tv_nsec);
    printf("[MPFR-320 PASS] %s (c=%.6f, mode=%s, atoms=%d, K1=%lu, K2=%lu) | "
           "M1_min_rel=%+.3e (k=%lu), M2_min_rel=%+.3e (k=%lu), K2_tail_ratio=%.3e",
           cert.name, mpq_get_d(cert.c), cert.mode, m, cert.K1, cert.K2,
           min_m1_rel, min_m1_k, min_m2_rel, min_m2_k, k2_ratio);
    if (has_delta) printf(", min_delta_margin=%+.3e", min_delta_margin);
    printf(" [%.2fs]\n", elapsed);

    for (int i = 0; i < m; i++) {
        iv_clear(&t_iv[i]); iv_clear(&w_iv[i]); iv_clear(&tau2_iv[i]); iv_clear(&w_tau2_iv[i]);
    }
    iv_clear(&pi_iv); iv_clear(&c_iv); iv_clear(&R_iv); iv_clear(&R1_iv);
    iv_clear(&R2_iv); iv_clear(&K_tail_iv); iv_clear(&one_iv); iv_clear(&L_iv);
    mpq_clear(zero); mpq_clear(one); mpq_clear(c2);
    mpq_clear(w_sum); mpq_clear(m0_sum); mpq_clear(tmpq);
    clear_cert(&cert);
    return 1;

fail_atoms:
    for (int i = 0; i < m; i++) {
        iv_clear(&t_iv[i]); iv_clear(&w_iv[i]); iv_clear(&tau2_iv[i]); iv_clear(&w_tau2_iv[i]);
    }
fail_iv:
    iv_clear(&pi_iv); iv_clear(&c_iv); iv_clear(&R_iv); iv_clear(&R1_iv);
    iv_clear(&R2_iv); iv_clear(&K_tail_iv); iv_clear(&one_iv); iv_clear(&L_iv);
fail_q:
    mpq_clear(zero); mpq_clear(one); mpq_clear(c2);
    mpq_clear(w_sum); mpq_clear(m0_sum); mpq_clear(tmpq);
    clear_cert(&cert);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <cert1.json> [cert2.json ...]\n", argv[0]);
        return 2;
    }
    int all_ok = 1;
    for (int i = 1; i < argc; i++) {
        if (!verify_one(argv[i])) {
            all_ok = 0;
        }
    }
    return all_ok ? 0 : 1;
}
