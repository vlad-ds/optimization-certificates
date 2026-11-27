/* C99. Arithmetic enclosures use MPFR directed endpoints. Trigonometric
   sums on the regular grid use integer fixed point with an explicit error. */
#include <ctype.h>
#include <gmp.h>
#include <limits.h>
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define P 256
#define DOWN MPFR_RNDD
#define UP MPFR_RNDU
#define MAXD 80
#define PER_UNIT 64
#define TILES (4 * PER_UNIT)
#define UNIT (INT64_C(1) << 48)
typedef struct {
  mpfr_t l, h;
} I;
static I pool[8192], zero, one, pii, goal, E, curve, step, mass, *smooth;
static int used, np, N, K;
static long leaves;
static FILE *in;
static mpz_t denom, tar;
typedef struct {
  int d;
  mpz_t *q;
  I weight;
  I *coef[TILES + 1];
} Poly;
static Poly *polys;
static void fail(const char *s) {
  fprintf(stderr, "MPFR REJECT %s\n", s);
  exit(1);
}
static void init(I *x) {
  mpfr_init2(x->l, P);
  mpfr_init2(x->h, P);
}
static I *tmp(void) {
  if (used == 8192)
    fail("arithmetic workspace");
  return pool + used++;
}
static void copy(I *x, const I *y) {
  mpfr_set(x->l, y->l, DOWN);
  mpfr_set(x->h, y->h, UP);
}
static I *num(long v) {
  I *r = tmp();
  mpfr_set_si(r->l, v, DOWN);
  mpfr_set_si(r->h, v, UP);
  return r;
}
static I *rat(mpz_srcptr a, mpz_srcptr b) {
  mpq_t q;
  mpq_init(q);
  mpq_set_num(q, a);
  mpq_set_den(q, b);
  mpq_canonicalize(q);
  I *r = tmp();
  mpfr_set_q(r->l, q, DOWN);
  mpfr_set_q(r->h, q, UP);
  mpq_clear(q);
  return r;
}
static I *add(const I *a, const I *b) {
  I *r = tmp();
  mpfr_add(r->l, a->l, b->l, DOWN);
  mpfr_add(r->h, a->h, b->h, UP);
  return r;
}
static I *sub(const I *a, const I *b) {
  I *r = tmp();
  mpfr_sub(r->l, a->l, b->h, DOWN);
  mpfr_sub(r->h, a->h, b->l, UP);
  return r;
}
static I *mul(const I *a, const I *b) {
  I *r = tmp();
  if (mpfr_sgn(b->l) >= 0) {
    mpfr_mul(r->l, a->l, mpfr_sgn(a->l) >= 0 ? b->l : b->h, DOWN);
    mpfr_mul(r->h, a->h, mpfr_sgn(a->h) >= 0 ? b->h : b->l, UP);
    return r;
  }
  if (mpfr_sgn(b->h) <= 0) {
    mpfr_mul(r->l, a->h, mpfr_sgn(a->h) >= 0 ? b->l : b->h, DOWN);
    mpfr_mul(r->h, a->l, mpfr_sgn(a->l) >= 0 ? b->h : b->l, UP);
    return r;
  }
  mpfr_t p;
  mpfr_init2(p, P);
  mpfr_mul(r->l, a->l, b->l, DOWN);
  mpfr_mul(r->h, a->l, b->l, UP);
  mpfr_srcptr x[3] = {a->l, a->h, a->h}, y[3] = {b->h, b->l, b->h};
  for (int j = 0; j < 3; j++) {
    mpfr_mul(p, x[j], y[j], DOWN);
    mpfr_min(r->l, r->l, p, DOWN);
    mpfr_mul(p, x[j], y[j], UP);
    mpfr_max(r->h, r->h, p, UP);
  }
  mpfr_clear(p);
  return r;
}
static I *divpos(const I *a, const I *b) {
  if (mpfr_sgn(b->l) <= 0)
    fail("division");
  I *r = tmp();
  mpfr_ui_div(r->l, 1, b->h, DOWN);
  mpfr_ui_div(r->h, 1, b->l, UP);
  return mul(a, r);
}
static I *divi(const I *a, unsigned long n) {
  I *r = tmp();
  mpfr_div_ui(r->l, a->l, n, DOWN);
  mpfr_div_ui(r->h, a->h, n, UP);
  return r;
}
static I *scale(const I *a, unsigned long n) {
  I *r = tmp();
  mpfr_mul_ui(r->l, a->l, n, DOWN);
  mpfr_mul_ui(r->h, a->h, n, UP);
  return r;
}
static I *power(const I *a, int n) {
  I *r = tmp();
  if (mpfr_sgn(a->l) < 0)
    fail("power");
  mpfr_pow_ui(r->l, a->l, n, DOWN);
  mpfr_pow_ui(r->h, a->h, n, UP);
  return r;
}
static I *ab(const I *a) {
  I *r = tmp();
  mpfr_abs(r->l, a->l, UP);
  mpfr_abs(r->h, a->h, UP);
  mpfr_max(r->h, r->h, r->l, UP);
  mpfr_set_ui(r->l, 0, DOWN);
  return r;
}
static I *logi(const I *a) {
  if (mpfr_sgn(a->l) <= 0)
    fail("log");
  I *r = tmp();
  mpfr_log(r->l, a->l, DOWN);
  mpfr_log(r->h, a->h, UP);
  return r;
}
static I *high(const I *a) {
  I *r = tmp();
  mpfr_set(r->l, a->h, DOWN);
  mpfr_set(r->h, a->h, UP);
  return r;
}
static I *min2(const I *a, const I *b) {
  I *r = tmp();
  mpfr_min(r->l, a->l, b->l, DOWN);
  mpfr_min(r->h, a->h, b->h, UP);
  return r;
}
static I *minone(const I *a) { return min2(a, &one); }
static I *maxone(const I *a) {
  I *r = tmp();
  mpfr_max(r->l, one.l, a->l, DOWN);
  mpfr_max(r->h, one.h, a->h, UP);
  return r;
}
static I *range(const I *a, const I *b) {
  I *r = tmp();
  mpfr_min(r->l, a->l, b->l, DOWN);
  mpfr_max(r->h, a->h, b->h, UP);
  return r;
}
static I *fx(int64_t v, uint64_t err) {
  I *r = tmp();
  mpfr_set_si_2exp(r->l, (long)(v - (int64_t)err), -48, DOWN);
  mpfr_set_si_2exp(r->h, (long)(v + (int64_t)err), -48, UP);
  return r;
}
static int64_t quant(const I *a) {
  /* a returned grid integer differs by at most two units, checked both ways. */
  I *b = scale(a, UNIT);
  if (!mpfr_fits_slong_p(b->l, MPFR_RNDN))
    fail("fixed-point range");
  long v = mpfr_get_si(b->l, MPFR_RNDN);
  if (v <= LONG_MIN + 2 || v >= LONG_MAX - 2 || mpfr_cmp_si(b->h, v + 2) > 0 ||
      mpfr_cmp_si(b->l, v - 2) < 0)
    fail("quantization error");
  return v;
}
static int64_t product(int64_t x, int64_t y) {
  uint64_t a = (uint64_t)llabs(x), b = (uint64_t)llabs(y),
           mask = (UINT64_C(1) << 24) - 1;
  uint64_t h = a >> 24, l = a & mask, j = b >> 24, k = b & mask;
  int64_t v = (int64_t)(h * j + ((h * k + j * l + ((l * k) >> 24)) >> 24));
  return (x < 0) != (y < 0) ? -v : v;
}
static void zread(mpz_t v) {
  char s[512];
  if (fscanf(in, "%511s", s) != 1)
    fail("missing integer");
  const char *u = s + (*s == '-');
  if (!*u)
    fail("integer");
  for (; *u; u++)
    if (!isdigit((unsigned char)*u))
      fail("integer syntax");
  if (mpz_set_str(v, s, 10))
    fail("integer");
}
static long small(void) {
  mpz_t z;
  mpz_init(z);
  zread(z);
  if (!mpz_fits_slong_p(z))
    fail("integer range");
  long v = mpz_get_si(z);
  mpz_clear(z);
  return v;
}
static mpq_t *qarray(int n) {
  mpq_t *v = calloc(n, sizeof(*v));
  for (int i = 0; i < n; i++)
    mpq_init(v[i]);
  return v;
}
static void freeq(mpq_t *v, int n) {
  for (int i = 0; i < n; i++)
    mpq_clear(v[i]);
  free(v);
}
/* Interpolate |Q(z-z^2)|^2 as a polynomial of s=|1-z|^2 from 2d+1
   integer samples. At each sample arithmetic uses z^2=(2-s)z-1. */
static void prepare(Poly *p) {
  int d = p->d, m = 2 * d;
  mpq_t *delta = qarray(m + 1), *basis = qarray(m + 2), *coef = qarray(m + 1),
        *loc = qarray(m + 1);
  mpz_t A, B, x, y, v;
  mpz_inits(A, B, x, y, v, NULL);
  for (int s = 0; s <= m; s++) {
    mpz_set_ui(A, 0);
    mpz_set_ui(B, 0);
    for (int j = d; j >= 0; j--) {
      mpz_mul_si(x, B, 1 - s);
      mpz_add(x, x, A);
      mpz_add(x, x, p->q[j]);
      mpz_mul_si(y, A, s - 1);
      mpz_mul_si(v, B, 1 + (2 - s) * (s - 1));
      mpz_add(B, v, y);
      mpz_set(A, x);
    }
    mpz_mul(x, A, A);
    mpz_addmul(x, B, B);
    mpz_mul(v, A, B);
    mpz_mul_si(v, v, 2 - s);
    mpz_add(x, x, v);
    mpq_set_z(delta[s], x);
  }
  mpq_t temp, fac, shift;
  mpq_inits(temp, fac, shift, NULL);
  mpq_set_ui(basis[0], 1, 1);
  for (int j = 0; j <= m; j++) {
    for (int l = 0; l <= j; l++) {
      mpq_mul(temp, basis[l], delta[0]);
      mpq_add(coef[l], coef[l], temp);
    }
    for (int l = 0; l < m - j; l++)
      mpq_sub(delta[l], delta[l + 1], delta[l]);
    for (int l = j + 1; l >= 0; l--) {
      mpq_set_si(fac, -j, 1);
      mpq_mul(temp, basis[l], fac);
      if (l)
        mpq_add(temp, temp, basis[l - 1]);
      mpq_set_ui(fac, 1, j + 1);
      mpq_mul(basis[l], temp, fac);
    }
  }
  for (int t = 0; t <= TILES; t++) {
    mpq_set_ui(shift, t, PER_UNIT);
    mpq_canonicalize(shift);
    for (int j = 0; j <= m; j++)
      mpq_set_ui(loc[j], 0, 1);
    for (int j = m; j >= 0; j--) {
      for (int l = m - j; l > 0; l--) {
        mpq_mul(temp, loc[l], shift);
        mpq_add(loc[l], temp, loc[l - 1]);
      }
      mpq_mul(temp, loc[0], shift);
      mpq_add(loc[0], temp, coef[j]);
    }
    I *arr = p->coef[t] = calloc(m + 1, sizeof(I));
    for (int j = 0; j <= m; j++) {
      init(arr + j);
      mpfr_set_q(arr[j].l, loc[j], DOWN);
      mpfr_set_q(arr[j].h, loc[j], UP);
    }
  }
  freeq(delta, m + 1);
  freeq(basis, m + 2);
  freeq(coef, m + 1);
  freeq(loc, m + 1);
  mpq_clears(temp, fac, shift, NULL);
  mpz_clears(A, B, x, y, v, NULL);
}
static I *horner(const I *a, int d, const I *x, int order) {
  I *v = num(0);
  for (int j = d; j >= order; j--) {
    unsigned w = order == 2   ? (unsigned)j * (j - 1)
                 : order == 1 ? (unsigned)j
                              : 1;
    v = add(mul(v, x), scale(a + j, w));
  }
  return v;
}
/* cos is 1-Lipschitz on the real line; evaluate at the lower endpoint. */
static I *cosine(const I *t) {
  I *r = tmp();
  mpfr_cos(r->l, t->l, DOWN);
  mpfr_cos(r->h, t->l, UP);
  I *w = sub(high(t), t);
  mpfr_sub(r->l, r->l, w->h, DOWN);
  mpfr_add(r->h, r->h, w->h, UP);
  return r;
}
static I *sval(const I *t) { return scale(sub(&one, cosine(t)), 2); }
static void cover(const I *t0, const I *t1, const I *s0, const I *s1,
                  const I *b0, const I *b1, int depth) {
  int mark = used, ok = 1;
  I *width = sub(t1, t0), *ss = range(s0, s1), *lower = min2(b0, b1);
  I *u = tmp(), *v = tmp(), *upper2 = tmp();
  copy(u, b0);
  copy(v, b1);
  copy(upper2, &zero);
  int tile = (int)floor(mpfr_get_d(s0->l, DOWN) * PER_UNIT);
  if (tile < 0)
    tile = 0;
  if (tile > TILES)
    tile = TILES;
  I *ctr = divi(num(tile), PER_UNIT), *x0 = sub(s0, ctr), *x1 = sub(s1, ctr),
    *x = sub(ss, ctr);
  int fixed = used;
  for (int j = 0; j < np; j++) {
    Poly *p = polys + j;
    const I *a = p->coef[tile];
    int d = 2 * p->d;
    I *nrm = horner(a, d, x, 0);
    if (mpfr_sgn(nrm->h) <= 0)
      fail("norm enclosure");
    copy(lower, sub(lower, divi(mul(&p->weight, logi(high(nrm))), 2)));
    if (ok && mpfr_sgn(nrm->l) > 0) {
      I *g = divpos(ab(horner(a, d, x, 1)), nrm),
        *g2 = divpos(ab(horner(a, d, x, 2)), nrm);
      I *cv = add(scale(g2, 4), add(scale(g, 2), scale(mul(g, g), 4)));
      copy(upper2, add(upper2, divi(mul(&p->weight, cv), 2)));
      I *p0 = high(horner(a, d, x0, 0)), *p1 = high(horner(a, d, x1, 0));
      if (mpfr_sgn(p0->l) > 0 && mpfr_sgn(p1->l) > 0) {
        copy(u, sub(u, divi(mul(&p->weight, logi(p0)), 2)));
        copy(v, sub(v, divi(mul(&p->weight, logi(p1)), 2)));
      } else
        ok = 0;
    } else
      ok = 0;
    used = fixed;
  }
  if (mpfr_greater_p(lower->l, goal.h) ||
      (ok && mpfr_greater_p(
                 sub(min2(u, v), divi(mul(upper2, mul(width, width)), 8))->l,
                 goal.h))) {
    leaves++;
    used = mark;
    return;
  }
  if (depth >= 32)
    fail("unresolved or false bound");
  I *t = divi(add(t0, t1), 2), *s = sval(t), *b = divi(add(b0, b1), 2);
  if (!K) {
    I *err = divi(mul(width, width), 8); /* 4*(width/2)^2/8 */
    b = sub(divi(logi(maxone(s)), 2), err);
    b0 = sub(divi(logi(maxone(s0)), 2), err);
    b1 = sub(divi(logi(maxone(s1)), 2), err);
  }
  /* Compact this frame before recursion. */
  I args[7];
  const I *src[7] = {t, s, b, b0, b1, s0, s1};
  for (int j = 0; j < 7; j++) {
    init(args + j);
    copy(args + j, src[j]);
  }
  used = mark;
  cover(t0, args, args + 5, args + 1, args + 3, args + 2, depth + 1);
  cover(args, t1, args + 1, args + 6, args + 2, args + 4, depth + 1);
  for (int j = 0; j < 7; j++) {
    mpfr_clear(args[j].l);
    mpfr_clear(args[j].h);
  }
}
static int64_t *ct;
static int64_t lookup(int64_t j) {
  int64_t p = 4 * N;
  j %= p;
  if (j < 0)
    j += p;
  if (j > 2 * N)
    j = p - j;
  return ct[j];
}
static void verify_grid(I *a) {
  I H[5], V[5], sum, rem;
  init(&sum);
  init(&rem);
  copy(&sum, &zero);
  for (int r = 0; r <= 4; r++) {
    init(H + r);
    init(V + r);
    copy(H + r, r ? &zero : &mass);
    copy(V + r, mul(&mass, power(num(2 * r + 1), r)));
    for (int j = 1; j <= K; j++) {
      int m = used;
      I *coef = ab(a + j), *pow = power(num(j), r);
      copy(H + r, add(H + r, scale(mul(coef, pow), 2)));
      copy(V + r,
           add(V + r, divi(mul(coef, add(pow, power(num(j + 2 * r), r))), j)));
      used = m;
    }
  }
  const int binom[] = {1, 4, 6, 4, 1};
  for (int r = 0; r <= 4; r++)
    copy(&sum, add(&sum, scale(mul(H + r, V + 4 - r), binom[r])));
  copy(&rem, divi(mul(&sum, power(&step, 4)), 12));
  copy(&curve, add(num(4), V + 2));
  used = 0;
  int64_t *mom = calloc(K + 1, sizeof(*mom)), *pc = calloc(K + 1, sizeof(*pc));
  for (int j = 1; j <= K; j++) {
    mom[j] = quant(a + j);
    pc[j] = quant(divi(a + j, j));
    used = 0;
  }
  ct = calloc(2 * N + 1, sizeof(*ct));
  for (int j = 0; j <= 2 * N; j++) {
    ct[j] = quant(cosine(divi(scale(&pii, j), 2 * N)));
    if (ct[j] > UNIT)
      ct[j] = UNIT;
    if (ct[j] < -UNIT)
      ct[j] = -UNIT;
    used = 0;
  }
  copy(&sum, &zero);
  for (int i = 0; i <= N; i++) {
    I *t = scale(&step, i), *s = sval(t), *f = divi(logi(maxone(s)), 2);
    if (!K) {
      copy(smooth + i, f);
      used = 0;
      continue;
    }
    I *r = tmp();
    mpfr_max(r->l, s->l, zero.l, DOWN);
    mpfr_max(r->h, s->h, zero.h, UP);
    mpfr_sqrt(r->l, r->l, DOWN);
    mpfr_sqrt(r->h, r->h, UP);
    if (i > N / 3)
      r = divpos(&one, r);
    int64_t radius = quant(minone(r));
    if (radius < 0)
      radius = 0;
    if (radius > UNIT)
      radius = UNIT;
    int64_t rp = UNIT, dens = 0, di = 0, cr = 0;
    for (int j = 1; j <= K; j++) {
      int64_t c = lookup(2 * (int64_t)i * j), c2 = lookup((int64_t)(i - N) * j);
      rp = product(rp, radius);
      dens += product(mom[j], c);
      di += product(pc[j], c);
      cr += product(pc[j], product(c2, rp));
    }
    /* sum |a_j| <= 4; k factors perturb a radius power by <=3k units.
       Include coefficient quantization, table and product truncations. */
    I *d = add(&mass, scale(fx(dens, 4 * K + 10), 2));
    I *potential =
        sub(mul(&mass, f), add(fx(di, 4 * K + 10), fx(cr, 17 * K + 25)));
    copy(smooth + i, sub(f, potential));
    int wt = (i == 0 || i == N) ? 1 : (i % 2 ? 4 : 2);
    copy(&sum, add(&sum, scale(mul(d, potential), wt)));
    used = 0;
  }
  if (K)
    copy(&E, divpos(sub(divi(&sum, 3 * N), &rem), scale(&mass, 2)));
  used = 0;
  I *err = divi(mul(&curve, power(&step, 2)), 8);
  I offset;
  init(&offset);
  copy(&offset, sub(&E, err));
  used = 0;
  for (int i = 0; i < N; i++) {
    I *t0 = scale(&step, i), *t1 = scale(&step, i + 1);
    I *s0 = sval(t0), *s1 = sval(t1), *b0 = add(smooth + i, &offset),
      *b1 = add(smooth + i + 1, &offset);
    cover(t0, t1, s0, s1, b0, b1, 0);
    used = 0;
  }
}
int main(int argc, char **argv) {
  if (argc != 2 || !(in = fopen(argv[1], "r")))
    fail("input");
  char tag[16];
  if (fscanf(in, "%15s", tag) != 1 || strcmp(tag, "C82F1"))
    fail("format");
  if (sizeof(long) < 8)
    fail("requires 64-bit long");
  for (int j = 0; j < 8192; j++)
    init(pool + j);
  I *const globals[] = {&zero, &one, &pii, &goal, &E, &curve, &step, &mass};
  for (unsigned j = 0; j < sizeof(globals) / sizeof(*globals); j++) {
    init(globals[j]);
    copy(globals[j], num(0));
  }
  copy(&one, num(1));
  mpfr_const_pi(pii.l, DOWN);
  mpfr_const_pi(pii.h, UP);
  mpz_t weight, budget, g, abs_sum, v;
  mpz_inits(denom, tar, weight, budget, g, abs_sum, v, NULL);
  zread(denom);
  zread(tar);
  if (mpz_sgn(denom) <= 0 || mpz_sgn(tar) <= 0)
    fail("denominator or target");
  copy(&goal, rat(tar, denom));
  long n = small();
  if (n < 6 || n > 196608 || n % 6)
    fail("grid");
  N = (int)n;
  if (small() != 0 || small() != 1)
    fail("incomplete coverage");
  long cnt = small(), k = small();
  if (cnt <= 0 || cnt > 64 || k < 0 || k > 4096)
    fail("dimensions");
  np = (int)cnt;
  K = (int)k;
  copy(&step, divi(&pii, N));
  polys = calloc(np, sizeof(*polys));
  for (int j = 0; j < np; j++) {
    Poly *p = polys + j;
    zread(weight);
    long d = small();
    if (mpz_sgn(weight) <= 0 || d < 1 || d > MAXD / 2)
      fail("weight or degree");
    p->d = (int)d;
    init(&p->weight);
    copy(&p->weight, rat(weight, denom));
    mpz_addmul_ui(budget, weight, d);
    p->q = calloc(d + 1, sizeof(mpz_t));
    mpz_set_ui(g, 0);
    for (int l = 0; l <= d; l++) {
      mpz_init(p->q[l]);
      zread(p->q[l]);
      mpz_gcd(g, g, p->q[l]);
    }
    if (mpz_sgn(p->q[d]) <= 0 || mpz_cmp_ui(g, 1))
      fail("normalization");
    for (int h = 0; h < j; h++) {
      if (polys[h].d != d)
        continue;
      int l = 0;
      while (l <= d && !mpz_cmp(polys[h].q[l], p->q[l]))
        l++;
      if (l > d)
        fail("duplicate");
    }
  }
  I *a = calloc(K + 1, sizeof(*a));
  for (int j = 0; j <= K; j++) {
    zread(v);
    if (!j) {
      if ((K && mpz_sgn(v) <= 0) || (!K && mpz_sgn(v) != 0))
        fail("mass");
      mpz_add(budget, budget, v);
    } else {
      mpz_abs(g, v);
      mpz_add(abs_sum, abs_sum, g);
    }
    init(a + j);
    copy(a + j, rat(v, denom));
    used = 0;
  }
  if (mpz_cmp(budget, denom) >= 0)
    fail("degree budget");
  mpz_mul_ui(g, denom, 4);
  if (mpz_cmp(abs_sum, g) > 0)
    fail("fixed-point coefficient range");
  if (fscanf(in, "%1s", tag) == 1)
    fail("trailing data");
  fclose(in);
  for (int j = 0; j < np; j++)
    prepare(polys + j);
  copy(&mass, a);
  smooth = calloc(N + 1, sizeof(I));
  for (int i = 0; i <= N; i++)
    init(smooth + i);
  verify_grid(a);
  printf("MPFR PASS %s target ", argv[1]);
  mpq_t printed;
  mpq_init(printed);
  mpq_set_num(printed, tar);
  mpq_set_den(printed, denom);
  mpq_canonicalize(printed);
  gmp_printf("%Qd", printed);
  printf(" panels %ld\n", leaves);
  return 0;
}
