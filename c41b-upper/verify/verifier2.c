/* Verifier 2 for the C41b upper-bound certificate.
   C + GMP exact rational arithmetic.  Shares no code with the search engine or with
   verifier 1 (Python/python-flint).  Differences in method, on purpose:
     - the fattened bound U_fat is computed by inclusion-exclusion over the inner quadrants
       (verifier 1 splits the region into convex pieces instead);
     - the tree is first checked structurally by a counting pass, then traversed with an
       explicit stack of exact boxes; leaves are distributed over forked workers;
     - its own JSON reader, gzip reader (zlib) and SHA-256.
   Build: cc -O2 -o verifier2 verifier2.c -I/opt/homebrew/include -L/opt/homebrew/lib -lgmp -lz
   Usage: verifier2 cert.json [--jobs N] [--T p/q] [--tree file]
   Exit status 0 iff the certificate is accepted.
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <unistd.h>
#include <sys/wait.h>
#include <sys/mman.h>
#include <gmp.h>
#include <zlib.h>

#define MK 8
#define MDIM (2 * MK)
#define MV 96

/* ------------------------------------------------------------------ SHA-256 */
static const uint32_t SK[64] = {
0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
#define ROR(x,n) (((x)>>(n))|((x)<<(32-(n))))
static void sha_block(uint32_t *h, const unsigned char *b) {
  uint32_t w[64];
  for (int i = 0; i < 16; i++) w[i] = (uint32_t)b[4*i]<<24 | (uint32_t)b[4*i+1]<<16 | (uint32_t)b[4*i+2]<<8 | b[4*i+3];
  for (int i = 16; i < 64; i++) {
    uint32_t s0 = ROR(w[i-15],7) ^ ROR(w[i-15],18) ^ (w[i-15]>>3);
    uint32_t s1 = ROR(w[i-2],17) ^ ROR(w[i-2],19) ^ (w[i-2]>>10);
    w[i] = w[i-16] + s0 + w[i-7] + s1;
  }
  uint32_t a=h[0],bb=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],hh=h[7];
  for (int i = 0; i < 64; i++) {
    uint32_t S1 = ROR(e,6)^ROR(e,11)^ROR(e,25), ch = (e&f)^(~e&g);
    uint32_t t1 = hh + S1 + ch + SK[i] + w[i];
    uint32_t S0 = ROR(a,2)^ROR(a,13)^ROR(a,22), mj = (a&bb)^(a&c)^(bb&c);
    uint32_t t2 = S0 + mj;
    hh=g; g=f; f=e; e=d+t1; d=c; c=bb; bb=a; a=t1+t2;
  }
  h[0]+=a; h[1]+=bb; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
}
static void sha256_hex(const unsigned char *m, size_t n, char *out) {
  uint32_t h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
  size_t i = 0; unsigned char blk[64];
  for (; i + 64 <= n; i += 64) sha_block(h, m + i);
  size_t r = n - i; memset(blk, 0, 64); memcpy(blk, m + i, r); blk[r] = 0x80;
  if (r >= 56) { sha_block(h, blk); memset(blk, 0, 64); }
  uint64_t bits = (uint64_t)n * 8;
  for (int j = 0; j < 8; j++) blk[63 - j] = (unsigned char)(bits >> (8 * j));
  sha_block(h, blk);
  for (int j = 0; j < 8; j++) sprintf(out + 8 * j, "%08x", h[j]);
}

/* ------------------------------------------------------------------ tiny JSON field reader */
static char *slurp(const char *path, size_t *len) {
  FILE *f = fopen(path, "rb"); if (!f) return NULL;
  fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
  char *b = malloc(n + 1); if (fread(b, 1, n, f) != (size_t)n) { fclose(f); return NULL; }
  b[n] = 0; fclose(f); if (len) *len = n; return b;
}
/* find "key" and return pointer just after the following ':' */
static const char *jkey(const char *s, const char *key) {
  char pat[128]; snprintf(pat, sizeof pat, "\"%s\"", key);
  const char *p = strstr(s, pat); if (!p) return NULL;
  p += strlen(pat); while (*p == ' ' || *p == '\n' || *p == '\t') p++;
  if (*p != ':') return NULL; return p + 1;
}
/* read next JSON string starting at p (skipping until '"'); copy to out; return pointer after it */
static const char *jstr(const char *p, char *out, int cap) {
  while (*p && *p != '"') p++;
  if (!*p) return NULL; p++;
  int i = 0; while (*p && *p != '"' && i < cap - 1) out[i++] = *p++;
  out[i] = 0; return *p == '"' ? p + 1 : NULL;
}

/* ------------------------------------------------------------------ problem data */
static int K, D;
static char ctype[MK];
static mpq_t cosv[MK], sinv[MK], Tq;
static mpq_t rlo[MDIM], rhi[MDIM];

/* a half-plane  a*x + b*y <= c */
typedef struct { mpq_t a, b, c; } HPq;
typedef struct { int n; mpq_t x[MV], y[MV]; } PolyQ;

static void poly_init(PolyQ *P) { for (int i = 0; i < MV; i++) { mpq_init(P->x[i]); mpq_init(P->y[i]); } P->n = 0; }
static void poly_copy(PolyQ *d, const PolyQ *s) { d->n = s->n; for (int i = 0; i < s->n; i++) { mpq_set(d->x[i], s->x[i]); mpq_set(d->y[i], s->y[i]); } }

static mpq_t t1, t2, t3, t4, tv[MV];
static void tmp_init(void) { mpq_init(t1); mpq_init(t2); mpq_init(t3); mpq_init(t4); for (int i = 0; i < MV; i++) mpq_init(tv[i]); }

/* value a*x+b*y-c into r */
static void hval(mpq_t r, const mpq_t a, const mpq_t b, const mpq_t c, const mpq_t x, const mpq_t y) {
  mpq_mul(r, a, x); mpq_mul(t4, b, y); mpq_add(r, r, t4); mpq_sub(r, r, c);
}
/* Q := P ∩ {a x + b y <= c}  (P convex, CCW) */
static void hclip(const PolyQ *P, const mpq_t a, const mpq_t b, const mpq_t c, PolyQ *Qo) {
  int n = P->n; Qo->n = 0;
  if (n == 0) return;
  for (int i = 0; i < n; i++) hval(tv[i], a, b, c, P->x[i], P->y[i]);
  for (int i = 0; i < n; i++) {
    int j = (i + 1 == n) ? 0 : i + 1;
    int si = mpq_sgn(tv[i]), sj = mpq_sgn(tv[j]);
    if (si <= 0) { mpq_set(Qo->x[Qo->n], P->x[i]); mpq_set(Qo->y[Qo->n], P->y[i]); Qo->n++; }
    if (si * sj < 0) {
      /* t = v_i / (v_i - v_j) */
      mpq_sub(t1, tv[i], tv[j]); mpq_div(t1, tv[i], t1);
      mpq_sub(t2, P->x[j], P->x[i]); mpq_mul(t2, t2, t1); mpq_add(Qo->x[Qo->n], P->x[i], t2);
      mpq_sub(t2, P->y[j], P->y[i]); mpq_mul(t2, t2, t1); mpq_add(Qo->y[Qo->n], P->y[i], t2);
      Qo->n++;
    }
  }
  /* remove repeated vertices */
  int m = 0;
  for (int i = 0; i < Qo->n; i++) {
    if (m > 0 && mpq_equal(Qo->x[i], Qo->x[m - 1]) && mpq_equal(Qo->y[i], Qo->y[m - 1])) continue;
    if (m != i) { mpq_set(Qo->x[m], Qo->x[i]); mpq_set(Qo->y[m], Qo->y[i]); }
    m++;
  }
  if (m > 1 && mpq_equal(Qo->x[0], Qo->x[m - 1]) && mpq_equal(Qo->y[0], Qo->y[m - 1])) m--;
  Qo->n = m;
}
/* area (not doubled) into r */
static void parea(mpq_t r, const PolyQ *P) {
  mpq_set_ui(r, 0, 1);
  for (int i = 0; i < P->n; i++) {
    int j = (i + 1 == P->n) ? 0 : i + 1;
    mpq_mul(t1, P->x[i], P->y[j]); mpq_mul(t2, P->x[j], P->y[i]); mpq_sub(t1, t1, t2); mpq_add(r, r, t1);
  }
  mpq_div_2exp(r, r, 1);
}
static void strip_poly(PolyQ *P) {
  /* [-2000,2000] x [0,1]; all corridor regions meet the strip inside |x| < 50 */
  P->n = 4;
  mpq_set_si(P->x[0], -2000, 1); mpq_set_si(P->y[0], 0, 1);
  mpq_set_si(P->x[1], 2000, 1); mpq_set_si(P->y[1], 0, 1);
  mpq_set_si(P->x[2], 2000, 1); mpq_set_si(P->y[2], 1, 1);
  mpq_set_si(P->x[3], -2000, 1); mpq_set_si(P->y[3], 1, 1);
}

/* parameters of corridor k in a box: x in [xl,xh], h in [hl,hh] */
static void corr_range(mpq_t *lo, mpq_t *hi, int k, mpq_ptr *xl, mpq_ptr *xh, mpq_ptr *hl, mpq_ptr *hh, mpq_t zero) {
  if (k == 0) { *xl = zero; *xh = zero; *hl = lo[0]; *hh = hi[0]; }
  else { *xl = lo[2 * k - 1]; *xh = hi[2 * k - 1]; *hl = lo[2 * k]; *hh = hi[2 * k]; }
}

/* ------------------------------------------------------------------ U_fat by inclusion-exclusion */
static PolyQ PA, PB, PC;
static HPq outerH[2 * MK], quadH[MK][2];
static mpq_t zeroq, accq, areaq;

static void lin(mpq_t r, const mpq_t p, const mpq_t x, const mpq_t q, const mpq_t h) { /* r = p*x + q*h */
  mpq_mul(r, p, x); mpq_mul(t3, q, h); mpq_add(r, r, t3);
}

static void build_fat(mpq_t *lo, mpq_t *hi) {
  for (int k = 0; k < K; k++) {
    mpq_ptr xl, xh, hl, hh; corr_range(lo, hi, k, &xl, &xh, &hl, &hh, zeroq);
    mpq_ptr c = cosv[k], s = sinv[k];
    HPq *o1 = &outerH[2 * k], *o2 = &outerH[2 * k + 1], *q1 = &quadH[k][0], *q2 = &quadH[k][1];
    mpq_t ms, mc; mpq_init(ms); mpq_init(mc); mpq_neg(ms, s); mpq_neg(mc, c);
    if (ctype[k] == 'L') {
      /* outer: (c,-s).q <= c*xh - s*hl ;  (s,c).q >= s*xl + c*hl */
      mpq_set(o1->a, c); mpq_set(o1->b, ms); lin(o1->c, c, xh, ms, hl);
      mpq_set(o2->a, ms); mpq_set(o2->b, mc); lin(o2->c, s, xl, c, hl); mpq_neg(o2->c, o2->c);
      /* closed shrunk quadrant: (c,-s).q <= c*xl - s*hh - 1  and  (s,c).q >= s*xh + c*hh + 1 */
      mpq_set(q1->a, c); mpq_set(q1->b, ms); lin(q1->c, c, xl, ms, hh); mpq_set_si(t1, 1, 1); mpq_sub(q1->c, q1->c, t1);
      mpq_set(q2->a, ms); mpq_set(q2->b, mc); lin(q2->c, s, xh, c, hh); mpq_set_si(t1, 1, 1); mpq_add(q2->c, q2->c, t1); mpq_neg(q2->c, q2->c);
    } else {
      /* outer: (c,-s).q >= c*xl - s*hh ;  (s,c).q <= s*xh + c*hh */
      mpq_set(o1->a, mc); mpq_set(o1->b, s); lin(o1->c, c, xl, ms, hh); mpq_neg(o1->c, o1->c);
      mpq_set(o2->a, s); mpq_set(o2->b, c); lin(o2->c, s, xh, c, hh);
      /* closed shrunk quadrant: (c,-s).q >= c*xh - s*hl + 1 and (s,c).q <= s*xl + c*hl - 1 */
      mpq_set(q1->a, mc); mpq_set(q1->b, s); lin(q1->c, c, xh, ms, hl); mpq_set_si(t1, 1, 1); mpq_add(q1->c, q1->c, t1); mpq_neg(q1->c, q1->c);
      mpq_set(q2->a, s); mpq_set(q2->b, c); lin(q2->c, s, xl, c, hl); mpq_set_si(t1, 1, 1); mpq_sub(q2->c, q2->c, t1);
    }
    mpq_clear(ms); mpq_clear(mc);
  }
}

/* U_fat into r */
static void u_fat(mpq_t r, mpq_t *lo, mpq_t *hi) {
  build_fat(lo, hi);
  PolyQ *base = &PA, *w1 = &PB, *w2 = &PC;
  strip_poly(base);
  for (int i = 0; i < 2 * K; i++) { hclip(base, outerH[i].a, outerH[i].b, outerH[i].c, w1); poly_copy(base, w1); if (base->n < 3) { mpq_set_ui(r, 0, 1); return; } }
  mpq_set_ui(r, 0, 1);
  for (int J = 0; J < (1 << K); J++) {
    poly_copy(w1, base);
    int ok = 1, bits = 0;
    for (int k = 0; k < K && ok; k++) if ((J >> k) & 1) {
      bits++;
      hclip(w1, quadH[k][0].a, quadH[k][0].b, quadH[k][0].c, w2);
      hclip(w2, quadH[k][1].a, quadH[k][1].b, quadH[k][1].c, w1);
      if (w1->n < 3) ok = 0;
    }
    if (!ok) continue;
    parea(areaq, w1);
    if (bits & 1) mpq_sub(r, r, areaq); else mpq_add(r, r, areaq);
  }
}

/* ------------------------------------------------------------------ tangent bound */
/* arm pieces: per corridor, 2 pieces x 3 half-planes  n.q <= o0 + ox*x + oh*h */
typedef struct { mpq_t nx, ny, o0, ox, oh; int k; } AHP;
static AHP arm[MK][2][3];

static void set_ahp(AHP *A, const mpq_t nx, const mpq_t ny, long o0, const mpq_t ox, const mpq_t oh, int k) {
  mpq_init(A->nx); mpq_init(A->ny); mpq_init(A->o0); mpq_init(A->ox); mpq_init(A->oh);
  mpq_set(A->nx, nx); mpq_set(A->ny, ny); mpq_set_si(A->o0, o0, 1); mpq_set(A->ox, ox); mpq_set(A->oh, oh); A->k = k;
}
static void setup_arms(void) {
  for (int k = 0; k < K; k++) {
    mpq_t c, s, mc, ms; mpq_init(c); mpq_init(s); mpq_init(mc); mpq_init(ms);
    mpq_set(c, cosv[k]); mpq_set(s, sinv[k]); mpq_neg(mc, c); mpq_neg(ms, s);
    if (ctype[k] == 'L') {
      /* left arm  {u <= a, b <= w <= b+1}, right arm {a <= u <= a+1, w >= b};
         u = (c,-s).q, w = (s,c).q, a = c x - s h - 1, b = s x + c h */
      set_ahp(&arm[k][0][0], c, ms, -1, c, ms, k);
      set_ahp(&arm[k][0][1], ms, mc, 0, ms, mc, k);
      set_ahp(&arm[k][0][2], s, c, 1, s, c, k);
      set_ahp(&arm[k][1][0], mc, s, 1, mc, s, k);
      set_ahp(&arm[k][1][1], c, ms, 0, c, ms, k);
      set_ahp(&arm[k][1][2], ms, mc, 0, ms, mc, k);
    } else {
      /* a = c x - s h, b = s x + c h ; arm1 {u >= a+1, b-1 <= w <= b}, arm2 {a <= u <= a+1, w <= b} */
      set_ahp(&arm[k][0][0], mc, s, -1, mc, s, k);
      set_ahp(&arm[k][0][1], ms, mc, 1, ms, mc, k);
      set_ahp(&arm[k][0][2], s, c, 0, s, c, k);
      set_ahp(&arm[k][1][0], mc, s, 0, mc, s, k);
      set_ahp(&arm[k][1][1], c, ms, 1, c, ms, k);
      set_ahp(&arm[k][1][2], s, c, 0, s, c, k);
    }
    mpq_clear(c); mpq_clear(s); mpq_clear(mc); mpq_clear(ms);
  }
}

static mpq_t cca[1 << MK], ccf[1 << MK], ccg[1 << MK][MDIM];
static int ncand;
static mpq_t offs[3 * MK], gq[MDIM], Gq[MDIM], pc[MDIM], hw[MDIM], aq, mq, fq, crit, lenq;

/* offset at parameter point p (x_0 = 0) */
static void off_at(mpq_t r, const AHP *A, mpq_t *p) {
  mpq_set(r, A->o0);
  if (A->k > 0) { mpq_mul(t1, A->ox, p[2 * A->k - 1]); mpq_add(r, r, t1); mpq_mul(t1, A->oh, p[2 * A->k]); mpq_add(r, r, t1); }
  else { mpq_mul(t1, A->oh, p[0]); mpq_add(r, r, t1); }
}
/* max of offset over the box */
static void off_max(mpq_t r, const AHP *A, mpq_t *lo, mpq_t *hi) {
  mpq_set(r, A->o0);
  if (A->k > 0) {
    mpq_mul(t1, A->ox, mpq_sgn(A->ox) > 0 ? hi[2 * A->k - 1] : lo[2 * A->k - 1]); mpq_add(r, r, t1);
    mpq_mul(t1, A->oh, mpq_sgn(A->oh) > 0 ? hi[2 * A->k] : lo[2 * A->k]); mpq_add(r, r, t1);
  } else {
    mpq_mul(t1, A->oh, mpq_sgn(A->oh) > 0 ? hi[0] : lo[0]); mpq_add(r, r, t1);
  }
}

static void u_tan(mpq_t r, mpq_t *lo, mpq_t *hi) {
  /* tangent point = exact centre;  hw_d = half-width = max(hi - pc, pc - lo) */
  for (int d = 0; d < D; d++) {
    mpq_sub(t1, hi[d], lo[d]); mpq_div_2exp(hw[d], t1, 1); mpq_add(pc[d], lo[d], hw[d]);
    mpq_set_ui(Gq[d], 0, 1);
  }
  mpq_set_ui(r, 0, 1); ncand = 0;
  PolyQ *P = &PA, *W = &PB;
  for (int sg = 0; sg < (1 << K); sg++) {
    const AHP *hp[3 * MK]; int nh = 0;
    for (int k = 0; k < K; k++) for (int j = 0; j < 3; j++) hp[nh++] = &arm[k][(sg >> k) & 1][j];
    /* fattened piece */
    strip_poly(P);
    for (int i = 0; i < nh && P->n >= 3; i++) { off_max(fq, hp[i], lo, hi); hclip(P, hp[i]->nx, hp[i]->ny, fq, W); poly_copy(P, W); }
    if (P->n < 3) continue;
    parea(fq, P); /* fq = fattened area */
    if (mpq_sgn(fq) <= 0) continue;
    /* piece at the tangent point */
    strip_poly(P);
    for (int i = 0; i < nh && P->n >= 3; i++) { off_at(offs[i], hp[i], pc); hclip(P, hp[i]->nx, hp[i]->ny, offs[i], W); poly_copy(P, W); }
    int used = 0;
    if (P->n >= 3) {
      parea(aq, P);
      if (mpq_sgn(aq) > 0) {
        for (int d = 0; d < D; d++) mpq_set_ui(gq[d], 0, 1);
        for (int e = 0; e < P->n; e++) {
          int f = (e + 1 == P->n) ? 0 : e + 1;
          int sup[3 * MK], ns = 0;
          for (int i = 0; i < nh; i++) {
            hval(t1, hp[i]->nx, hp[i]->ny, offs[i], P->x[e], P->y[e]);
            if (mpq_sgn(t1) != 0) continue;
            hval(t1, hp[i]->nx, hp[i]->ny, offs[i], P->x[f], P->y[f]);
            if (mpq_sgn(t1) != 0) continue;
            sup[ns++] = i;
          }
          if (ns == 0) {
            /* must be a strip edge (y = 0 or y = 1): parameter independent */
            if (mpq_equal(P->y[e], P->y[f]) && (mpq_sgn(P->y[e]) == 0 || mpq_cmp_ui(P->y[e], 1, 1) == 0)) continue;
            fprintf(stderr, "edge without support\n"); exit(2);
          }
          /* choose the supporting line with the smallest weighted gradient
             |oh| hw_h + |ox| hw_x  (ties: lowest index); valid supergradient choice */
          int bi = sup[0];
          mpq_t wbest, wcur; mpq_init(wbest); mpq_init(wcur);
          for (int u = 0; u < ns; u++) {
            const AHP *A = hp[sup[u]];
            mpq_abs(wcur, A->oh); mpq_mul(wcur, wcur, hw[A->k > 0 ? 2 * A->k : 0]);
            if (A->k > 0) { mpq_abs(t1, A->ox); mpq_mul(t1, t1, hw[2 * A->k - 1]); mpq_add(wcur, wcur, t1); }
            if (u == 0 || mpq_cmp(wcur, wbest) < 0) { mpq_set(wbest, wcur); bi = sup[u]; }
          }
          mpq_clear(wbest); mpq_clear(wcur);
          /* length along the line: |(-ny, nx).(v_f - v_e)| (normals are unit vectors) */
          const AHP *A = hp[bi];
          mpq_sub(t1, P->x[f], P->x[e]); mpq_mul(t1, t1, A->ny); mpq_neg(t1, t1);
          mpq_sub(t2, P->y[f], P->y[e]); mpq_mul(t2, t2, A->nx); mpq_add(lenq, t1, t2);
          mpq_abs(lenq, lenq);
          if (A->k > 0) { mpq_mul(t1, lenq, A->ox); mpq_add(gq[2 * A->k - 1], gq[2 * A->k - 1], t1); }
          mpq_mul(t1, lenq, A->oh); { int dd = A->k > 0 ? 2 * A->k : 0; mpq_add(gq[dd], gq[dd], t1); }
        }
        mpq_set_ui(mq, 0, 1);
        for (int d = 0; d < D; d++) { mpq_abs(t1, gq[d]); mpq_mul(t1, t1, hw[d]); mpq_add(mq, mq, t1); }
        /* candidate: ca = a0 + m^2/(4 a0), cf = fattened area, g */
        mpq_mul(t1, mq, mq); mpq_div(t1, t1, aq); mpq_div_2exp(t1, t1, 2);
        mpq_add(cca[ncand], aq, t1); mpq_set(ccf[ncand], fq);
        for (int d = 0; d < D; d++) mpq_set(ccg[ncand][d], gq[d]);
        ncand++; used = 1;
      }
    }
    if (!used) mpq_add(r, r, fq);
  }
  /* subset S of candidates receiving the tangent bound: any S is valid (PROOF.md Lemma 7).
     Rank subsets in double precision (exhaustive if <= 14 candidates, else greedy toggles
     from the full set), then evaluate the best few exactly and keep the smallest. */
  if (ncand == 0) return;
  double fa[1 << MK], ff[1 << MK], fg[1 << MK][MDIM], fw[MDIM];
  for (int i = 0; i < ncand; i++) { fa[i] = mpq_get_d(cca[i]); ff[i] = mpq_get_d(ccf[i]); for (int d = 0; d < D; d++) fg[i][d] = mpq_get_d(ccg[i][d]); }
  for (int d = 0; d < D; d++) fw[d] = mpq_get_d(hw[d]);
  long top[4]; double topv[4]; int ntop = 0;
  if (ncand <= 14) {
    for (long S = 0; S < (1L << ncand); S++) {
      double t = 0, Gs[MDIM]; for (int d = 0; d < D; d++) Gs[d] = 0;
      for (int i = 0; i < ncand; i++) if ((S >> i) & 1) { t += fa[i]; for (int d = 0; d < D; d++) Gs[d] += fg[i][d]; } else t += ff[i];
      for (int d = 0; d < D; d++) t += (Gs[d] < 0 ? -Gs[d] : Gs[d]) * fw[d];
      /* keep the 4 smallest */
      int pos = ntop; while (pos > 0 && topv[pos - 1] > t) pos--;
      if (pos < 4) { for (int q = (ntop < 4 ? ntop : 3); q > pos; q--) { top[q] = top[q - 1]; topv[q] = topv[q - 1]; } top[pos] = S; topv[pos] = t; if (ntop < 4) ntop++; }
    }
  } else {
    int in[1 << MK]; for (int i = 0; i < ncand; i++) in[i] = 1;
    double best = 1e300; int imp = 1;
    while (imp) {
      imp = 0;
      for (int j = -1; j < ncand; j++) {
        if (j >= 0) in[j] ^= 1;
        double t = 0, Gs[MDIM]; for (int d = 0; d < D; d++) Gs[d] = 0;
        for (int i = 0; i < ncand; i++) if (in[i]) { t += fa[i]; for (int d = 0; d < D; d++) Gs[d] += fg[i][d]; } else t += ff[i];
        for (int d = 0; d < D; d++) t += (Gs[d] < 0 ? -Gs[d] : Gs[d]) * fw[d];
        if (t < best - 1e-15) { best = t; if (j >= 0) imp = 1; } else if (j >= 0) in[j] ^= 1;
      }
    }
    long S = 0; for (int i = 0; i < ncand; i++) if (in[i]) S |= 1L << i;
    top[0] = S; ntop = 1;
  }
  mpq_t bestq, cur; mpq_init(bestq); mpq_init(cur); int have = 0;
  for (int q = 0; q < ntop; q++) {
    long S = top[q];
    mpq_set_ui(cur, 0, 1);
    for (int d = 0; d < D; d++) mpq_set_ui(Gq[d], 0, 1);
    for (int i = 0; i < ncand; i++) {
      if ((S >> i) & 1) { mpq_add(cur, cur, cca[i]); for (int d = 0; d < D; d++) mpq_add(Gq[d], Gq[d], ccg[i][d]); }
      else mpq_add(cur, cur, ccf[i]);
    }
    for (int d = 0; d < D; d++) { mpq_abs(t1, Gq[d]); mpq_mul(t1, t1, hw[d]); mpq_add(cur, cur, t1); }
    if (!have || mpq_cmp(cur, bestq) < 0) { mpq_set(bestq, cur); have = 1; }
    mpq_add(t2, r, bestq); if (mpq_cmp(t2, Tq) < 0) break;
  }
  mpq_add(r, r, bestq);
  mpq_clear(bestq); mpq_clear(cur);
}

/* ------------------------------------------------------------------ side conditions */
static int side_conditions(void) {
  int ok = 1; mpq_t a, b, one, e0l, e0r, el[MK], er[MK];
  mpq_init(a); mpq_init(b); mpq_init(one); mpq_set_ui(one, 1, 1); mpq_init(e0l); mpq_init(e0r);
  mpq_set_si(a, 5, 3); if (mpq_cmp(Tq, a) < 0) { fprintf(stderr, "T < 5/3\n"); ok = 0; }
  if (ctype[0] != 'L') { fprintf(stderr, "corridor 0 must be L\n"); ok = 0; }
  int haveL = 0, haveR = 0;
  for (int k = 0; k < K; k++) {
    mpq_init(el[k]); mpq_init(er[k]);
    if (ctype[k] == 'L') haveL = 1; else if (ctype[k] == 'R') haveR = 1; else ok = 0;
    mpq_mul(a, cosv[k], cosv[k]); mpq_mul(b, sinv[k], sinv[k]); mpq_add(a, a, b);
    if (!mpq_equal(a, one) || mpq_sgn(cosv[k]) <= 0 || mpq_sgn(sinv[k]) <= 0) { fprintf(stderr, "corridor %d: bad direction\n", k); ok = 0; }
    /* every angle: 1/cos <= T (window top + band of the right arm); every angle: 1/sin <= T (band of the left arm) */
    mpq_mul(a, cosv[k], Tq); if (mpq_cmp(a, one) < 0) { fprintf(stderr, "corridor %d: 1/cos > T\n", k); ok = 0; }
    mpq_mul(a, sinv[k], Tq); if (mpq_cmp(a, one) < 0) { fprintf(stderr, "corridor %d: 1/sin > T\n", k); ok = 0; }
    /* h-range */
    mpq_ptr hl = (k == 0) ? rlo[0] : rlo[2 * k], hh = (k == 0) ? rhi[0] : rhi[2 * k];
    mpq_add(a, cosv[k], sinv[k]); /* s + c */
    mpq_add(b, a, one);           /* 1 + s + c */
    if (ctype[k] == 'L') {
      mpq_neg(a, a);
      if (!mpq_equal(hl, a) || !mpq_equal(hh, one)) { fprintf(stderr, "corridor %d: h-range\n", k); ok = 0; }
      mpq_mul(el[k], b, cosv[k]); mpq_div(el[k], el[k], sinv[k]);
      mpq_mul(er[k], b, sinv[k]); mpq_div(er[k], er[k], cosv[k]);
    } else {
      if (mpq_sgn(hl) != 0 || !mpq_equal(hh, b)) { fprintf(stderr, "corridor %d: h-range\n", k); ok = 0; }
      mpq_mul(el[k], b, sinv[k]); mpq_div(el[k], el[k], cosv[k]);
      mpq_mul(er[k], b, cosv[k]); mpq_div(er[k], er[k], sinv[k]);
    }
  }
  if (!haveL || !haveR) { fprintf(stderr, "need both turn types\n"); ok = 0; }
  /* x-ranges: overlap of [-el0, er0] and [x-elk, x+erk] must be <= T outside the range */
  for (int k = 1; k < K; k++) {
    mpq_sub(a, rhi[2 * k - 1], el[k]); mpq_sub(a, er[0], a);   /* er0 - (xh - elk) */
    if (mpq_cmp(a, Tq) > 0) { fprintf(stderr, "corridor %d: x upper end\n", k); ok = 0; }
    mpq_add(a, rlo[2 * k - 1], er[k]); mpq_add(a, a, el[0]);   /* (xl + erk) + el0 */
    if (mpq_cmp(a, Tq) > 0) { fprintf(stderr, "corridor %d: x lower end\n", k); ok = 0; }
  }
  return ok;
}

/* ------------------------------------------------------------------ main */
int main(int argc, char **argv) {
  const char *certp = NULL, *Tover = NULL, *treeover = NULL; int jobs = 1;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--jobs") && i + 1 < argc) jobs = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--T") && i + 1 < argc) Tover = argv[++i];
    else if (!strcmp(argv[i], "--tree") && i + 1 < argc) treeover = argv[++i];
    else certp = argv[i];
  }
  if (!certp) { fprintf(stderr, "usage: verifier2 cert.json [--jobs N]\n"); return 2; }
  char *js = slurp(certp, NULL); if (!js) { printf("REJECT: cannot read certificate\n"); return 1; }
  char buf[4096];
  mpq_init(Tq); mpq_init(zeroq); mpq_init(accq); mpq_init(areaq);
  const char *p = jkey(js, "T"); if (!p || !jstr(p, buf, sizeof buf)) { printf("REJECT: no T\n"); return 1; }
  if (Tover) snprintf(buf, sizeof buf, "%s", Tover);
  if (mpq_set_str(Tq, buf, 10) != 0) { printf("REJECT: bad T\n"); return 1; }
  mpq_canonicalize(Tq);
  /* constraints */
  p = jkey(js, "constraints"); if (!p) { printf("REJECT: no constraints\n"); return 1; }
  const char *end = strchr(p, ']');
  K = 0;
  while (1) {
    const char *q = strstr(p, "\"type\""); if (!q || q > end) break;
    if (K >= MK) { printf("REJECT: too many corridors\n"); return 1; }
    q = jkey(q, "type"); q = jstr(q, buf, sizeof buf); ctype[K] = buf[0];
    const char *qc = jkey(q, "cos"); qc = jstr(qc, buf, sizeof buf); mpq_init(cosv[K]); if (mpq_set_str(cosv[K], buf, 10)) return 1; mpq_canonicalize(cosv[K]);
    const char *qs = jkey(q, "sin"); qs = jstr(qs, buf, sizeof buf); mpq_init(sinv[K]); if (mpq_set_str(sinv[K], buf, 10)) return 1; mpq_canonicalize(sinv[K]);
    p = (qc > qs ? qc : qs); K++;
  }
  D = 2 * K - 1;
  p = jkey(js, "root_box"); if (!p) { printf("REJECT: no root box\n"); return 1; }
  for (int d = 0; d < D; d++) {
    mpq_init(rlo[d]); mpq_init(rhi[d]);
    p = jstr(p, buf, sizeof buf); if (!p) { printf("REJECT: root box\n"); return 1; } mpq_set_str(rlo[d], buf, 10); mpq_canonicalize(rlo[d]);
    p = jstr(p, buf, sizeof buf); if (!p) { printf("REJECT: root box\n"); return 1; } mpq_set_str(rhi[d], buf, 10); mpq_canonicalize(rhi[d]);
  }
  /* tree */
  char tpath[4096], sha[65], want[128];
  p = jkey(js, "tree_file"); jstr(p, buf, sizeof buf);
  if (treeover) snprintf(tpath, sizeof tpath, "%s", treeover);
  else {
    snprintf(tpath, sizeof tpath, "%s", certp);
    char *sl = strrchr(tpath, '/'); if (sl) sl[1] = 0; else tpath[0] = 0;
    strncat(tpath, buf, sizeof tpath - strlen(tpath) - 1);
  }
  size_t glen; char *gz = slurp(tpath, &glen); if (!gz) { printf("REJECT: cannot read tree\n"); return 1; }
  if (!treeover) {
    p = jkey(js, "tree_sha256"); jstr(p, want, sizeof want);
    sha256_hex((unsigned char *)gz, glen, sha);
    if (strcmp(sha, want)) { printf("REJECT: tree sha256 mismatch\n"); return 1; }
  }
  /* gunzip */
  size_t cap = 1 << 26, tlen = 0; unsigned char *tree = malloc(cap);
  z_stream zs; memset(&zs, 0, sizeof zs);
  if (inflateInit2(&zs, 16 + MAX_WBITS) != Z_OK) return 2;
  zs.next_in = (unsigned char *)gz; zs.avail_in = glen;
  int zr;
  do {
    if (tlen == cap) { cap *= 2; tree = realloc(tree, cap); }
    zs.next_out = tree + tlen; zs.avail_out = cap - tlen;
    zr = inflate(&zs, Z_NO_FLUSH); tlen = cap - zs.avail_out;
    if (zr != Z_OK && zr != Z_STREAM_END) { printf("REJECT: corrupt gzip\n"); return 1; }
  } while (zr != Z_STREAM_END);
  inflateEnd(&zs);
  tmp_init(); poly_init(&PA); poly_init(&PB); poly_init(&PC);
  for (int k = 0; k < K; k++) for (int j = 0; j < 2; j++) {
    mpq_init(outerH[2 * k + j].a); mpq_init(outerH[2 * k + j].b); mpq_init(outerH[2 * k + j].c);
    mpq_init(quadH[k][j].a); mpq_init(quadH[k][j].b); mpq_init(quadH[k][j].c);
  }
  for (int i = 0; i < 3 * MK; i++) mpq_init(offs[i]);
  for (int d = 0; d < MDIM; d++) { mpq_init(gq[d]); mpq_init(Gq[d]); mpq_init(pc[d]); mpq_init(hw[d]); }
  mpq_init(aq); mpq_init(mq); mpq_init(fq); mpq_init(crit); mpq_init(lenq);
  for (int i = 0; i < (1 << MK); i++) { mpq_init(cca[i]); mpq_init(ccf[i]); for (int d = 0; d < MDIM; d++) mpq_init(ccg[i][d]); }
  setup_arms();
  if (!side_conditions()) { printf("REJECT: side conditions\n"); return 1; }
  gmp_printf("[v2] side conditions OK (T = %Qd, K = %d, D = %d); tree %zu bytes\n", Tq, K, D, tlen);
  fflush(stdout);

  /* structural pass: count leaves and check the tree is a complete bisection tree */
  {
    long need = 1, nleaf = 0; size_t i;
    for (i = 0; i < tlen && need > 0; i++) {
      unsigned c = tree[i];
      if (c == 0) { need--; nleaf++; }
      else if (c >= 1 && (int)c <= D) need++;
      else { printf("REJECT: invalid node code %u at byte %zu\n", c, i); return 1; }
    }
    if (need != 0 || i != tlen) { printf("REJECT: malformed tree (need=%ld, used %zu of %zu bytes)\n", need, i, tlen); return 1; }
    printf("[v2] tree structure OK: %ld leaves tile the root box\n", nleaf); fflush(stdout);
  }

  int wid = 0;
  volatile int *stopflag = mmap(NULL, sizeof(int), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
  *stopflag = 0;
  pid_t kids[64]; int nk = 0;
  for (int j = 1; j < jobs; j++) { pid_t c = fork(); if (c == 0) { wid = j; nk = -1; break; } kids[nk++] = c; }

  /* depth-first traversal with an explicit stack of boxes */
  int maxdep = 256;
  mpq_t (*slo)[MDIM] = malloc(sizeof(mpq_t[MDIM]) * (maxdep + 2));
  mpq_t (*shi)[MDIM] = malloc(sizeof(mpq_t[MDIM]) * (maxdep + 2));
  int *stage = malloc(sizeof(int) * (maxdep + 2)), *sdim = malloc(sizeof(int) * (maxdep + 2));
  for (int l = 0; l < maxdep + 2; l++) for (int d = 0; d < MDIM; d++) { mpq_init(slo[l][d]); mpq_init(shi[l][d]); }
  for (int d = 0; d < D; d++) { mpq_set(slo[0][d], rlo[d]); mpq_set(shi[0][d], rhi[d]); }
  size_t pos = 0; int top = 0; long leafidx = 0, checked = 0, bad = -1; /* -1: ok, >=0: failing leaf, -2: stopped */
  stage[0] = 0;
  mpq_t ub; mpq_init(ub);
  while (top >= 0) {
    if (stage[top] == 0) {
      unsigned c = tree[pos++];
      if (c == 0) {
        if (leafidx % jobs == wid) {
          u_fat(ub, slo[top], shi[top]);
          if (mpq_cmp(ub, Tq) >= 0) u_tan(ub, slo[top], shi[top]);
          if (mpq_cmp(ub, Tq) >= 0) { bad = leafidx; *stopflag = 1; break; }
          checked++;
          if ((checked & 1023) == 0 && *stopflag) { bad = -2; break; }
          if (wid == 0 && checked % 200000 == 0) { printf("[v2] worker 0: %ld leaves checked\n", checked); fflush(stdout); }
        }
        leafidx++;
        top--;
        continue;
      }
      int d = c - 1; sdim[top] = d; stage[top] = 1;
      if (top + 1 > maxdep) { printf("REJECT: tree too deep\n"); return 1; }
      for (int e = 0; e < D; e++) { mpq_set(slo[top + 1][e], slo[top][e]); mpq_set(shi[top + 1][e], shi[top][e]); }
      mpq_add(t1, slo[top][d], shi[top][d]); mpq_div_2exp(shi[top + 1][d], t1, 1);
      top++; stage[top] = 0;
    } else if (stage[top] == 1) {
      int d = sdim[top]; stage[top] = 2;
      for (int e = 0; e < D; e++) { mpq_set(slo[top + 1][e], slo[top][e]); mpq_set(shi[top + 1][e], shi[top][e]); }
      mpq_add(t1, slo[top][d], shi[top][d]); mpq_div_2exp(slo[top + 1][d], t1, 1);
      top++; stage[top] = 0;
    } else top--;
  }
  if (nk < 0) { /* child */
    _exit(bad != -1 ? 1 : 0);
  }
  int allok = (bad == -1);
  for (int j = 0; j < nk; j++) { int st; waitpid(kids[j], &st, 0); if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) allok = 0; }
  if (!allok) { printf("REJECT: a leaf box has exact bound >= T\n"); if (bad >= 0) printf("  failing leaf index (worker 0): %ld\n", bad); return 1; }
  printf("[v2] ACCEPT: every leaf has exact area bound < T = "); gmp_printf("%Qd\n", Tq);
  return 0;
}
