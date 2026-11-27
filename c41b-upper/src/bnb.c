/* Branch-and-bound search engine (double precision; the certificate it writes is
   re-checked in exact rational arithmetic by two independent verifiers).

   Constraint k: type 'L' (left-turn corridor, opens upward in the strip) or 'R'
   (right-turn corridor, opens downward), at an angle with cos c_k, sin s_k.
   n1 = (c,-s), n2 = (s,c).  Outer corner of corridor k is at (x_k, h_k).
     L: region {n1.p <= A+1, n2.p >= B} minus {n1.p < A, n2.p > B+1},
        A+1 = c x - s h, B = s x + c h.
     R: region {n1.p >= A, n2.p <= B} minus {n1.p > A+1, n2.p < B-1},
        A = c x - s h, B = s x + c h.
   Strip H = {0 <= y <= 1}.
   Parameters: h_0 (x_0 = 0 fixed), then (x_k, h_k) for k >= 1.
   Box bound = area of (H ∩ relaxed outer half-planes) minus (∩ over the box of the
   inner quadrants), which contains the union over the box of the true regions.

   Usage: bnb spec.txt out.tree
   spec.txt: T margin maxdepth n ; then n lines "type c s"; then dims lines "lo hi".
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAXV 64
#define MAXP 4096
#define MAXK 12
#define MAXD (2*MAXK)

typedef struct { int n; double x[MAXV], y[MAXV]; } Poly;

static int K; static char typ[MAXK]; static double cc[MAXK], ss[MAXK];
static int D; static double T, margin; static int maxdepth;
static FILE *out;
static long nleaf = 0, nnode = 0, nfail = 0;
static double worst = 0;

static void clip(const Poly *P, double nx, double ny, double c, Poly *Q) {
  /* keep nx*x+ny*y <= c */
  Q->n = 0;
  for (int i = 0; i < P->n; i++) {
    int j = (i + 1) % P->n;
    double dp = nx * P->x[i] + ny * P->y[i] - c, dq = nx * P->x[j] + ny * P->y[j] - c;
    if (dp <= 0) { Q->x[Q->n] = P->x[i]; Q->y[Q->n] = P->y[i]; Q->n++; }
    if ((dp < 0 && dq > 0) || (dp > 0 && dq < 0)) {
      double t = dp / (dp - dq);
      Q->x[Q->n] = P->x[i] + t * (P->x[j] - P->x[i]);
      Q->y[Q->n] = P->y[i] + t * (P->y[j] - P->y[i]); Q->n++;
    }
  }
}
static double parea(const Poly *P) {
  double s = 0;
  for (int i = 0; i < P->n; i++) { int j = (i + 1) % P->n; s += P->x[i] * P->y[j] - P->x[j] * P->y[i]; }
  return 0.5 * s;
}

/* box: lo[d], hi[d]; map to per-constraint x,h ranges */
static void ranges(const double *lo, const double *hi, int k, double *x0, double *x1, double *h0, double *h1) {
  if (k == 0) { *x0 = 0; *x1 = 0; *h0 = lo[0]; *h1 = hi[0]; }
  else { *x0 = lo[2 * k - 1]; *x1 = hi[2 * k - 1]; *h0 = lo[2 * k]; *h1 = hi[2 * k]; }
}

static Poly pool[2][MAXP];
static double bound(const double *lo, const double *hi) {
  Poly P, Q;
  double B = 1e4;
  P.n = 4; P.x[0] = -B; P.y[0] = 0; P.x[1] = B; P.y[1] = 0; P.x[2] = B; P.y[2] = 1; P.x[3] = -B; P.y[3] = 1;
  double qn1x[MAXK], qn1y[MAXK], qc1[MAXK], qn2x[MAXK], qn2y[MAXK], qc2[MAXK];
  for (int k = 0; k < K; k++) {
    double x0, x1, h0, h1; ranges(lo, hi, k, &x0, &x1, &h0, &h1);
    double c = cc[k], s = ss[k];
    if (typ[k] == 'L') {
      clip(&P, c, -s, c * x1 - s * h0, &Q); P = Q;            /* n1.p <= max(cx-sh) */
      clip(&P, -s, -c, -(s * x0 + c * h0), &Q); P = Q;        /* n2.p >= min(sx+ch) */
      /* quadrant removed: n1.p < c x0 - s h1 - 1  and  n2.p > s x1 + c h1 + 1 */
      qn1x[k] = c; qn1y[k] = -s; qc1[k] = c * x0 - s * h1 - 1;          /* n1.p < qc1 */
      qn2x[k] = -s; qn2y[k] = -c; qc2[k] = -(s * x1 + c * h1 + 1);      /* -n2.p < qc2 */
    } else {
      clip(&P, -c, s, -(c * x0 - s * h1), &Q); P = Q;         /* n1.p >= min(cx-sh) */
      clip(&P, s, c, s * x1 + c * h1, &Q); P = Q;             /* n2.p <= max(sx+ch) */
      /* quadrant: n1.p > c x1 - s h0 + 1 and n2.p < s x0 + c h0 - 1 */
      qn1x[k] = -c; qn1y[k] = s; qc1[k] = -(c * x1 - s * h0 + 1);
      qn2x[k] = s; qn2y[k] = c; qc2[k] = s * x0 + c * h0 - 1;
    }
    if (P.n < 3) return 0;
  }
  int cur = 0, np = 1; pool[0][0] = P;
  for (int k = 0; k < K; k++) {
    int nn = 0;
    for (int i = 0; i < np; i++) {
      Poly A;
      /* piece outside first halfplane: n1.p >= qc1  i.e. -n1.p <= -qc1 */
      clip(&pool[cur][i], -qn1x[k], -qn1y[k], -qc1[k], &A);
      if (A.n >= 3 && parea(&A) > 1e-15) { if (nn >= MAXP) { fprintf(stderr, "pool\n"); exit(2);} pool[1 - cur][nn++] = A; }
      Poly Bp, C;
      clip(&pool[cur][i], qn1x[k], qn1y[k], qc1[k], &Bp);
      clip(&Bp, -qn2x[k], -qn2y[k], -qc2[k], &C);
      if (C.n >= 3 && parea(&C) > 1e-15) { if (nn >= MAXP) { fprintf(stderr, "pool\n"); exit(2);} pool[1 - cur][nn++] = C; }
    }
    cur = 1 - cur; np = nn;
    if (np == 0) return 0;
  }
  double a = 0;
  for (int i = 0; i < np; i++) a += parea(&pool[cur][i]);
  return a;
}

static void rec(double *lo, double *hi, int depth) {
  nnode++;
  double b = bound(lo, hi);
  if (b < T - margin) { fputc(0, out); nleaf++; return; }
  if (depth >= maxdepth) {
    nfail++; if (b > worst) worst = b;
    fputc(255, out); nleaf++;
    if (nfail < 20) { fprintf(stderr, "FAIL b=%.9f box:", b); for (int d = 0; d < D; d++) fprintf(stderr, " [%.6f,%.6f]", lo[d], hi[d]); fprintf(stderr, "\n"); }
    return;
  }
  /* choose split dim: minimize max child bound */
  int bd = 0; double bv = 1e18;
  for (int d = 0; d < D; d++) {
    if (hi[d] - lo[d] < 1e-12) continue;
    double m = 0.5 * (lo[d] + hi[d]), t;
    double l2[MAXD], h2[MAXD]; memcpy(l2, lo, sizeof(double) * D); memcpy(h2, hi, sizeof(double) * D);
    h2[d] = m; double b1 = bound(l2, h2);
    h2[d] = hi[d]; l2[d] = m; double b2 = bound(l2, h2);
    t = b1 + b2 - 1e-9 * (hi[d] - lo[d]); /* minimize sum of child bounds; tie -> wider */
    if (t < bv) { bv = t; bd = d; }
  }
  fputc(1 + bd, out);
  double m = 0.5 * (lo[bd] + hi[bd]), sv = hi[bd];
  hi[bd] = m; rec(lo, hi, depth + 1); hi[bd] = sv;
  sv = lo[bd]; lo[bd] = m; rec(lo, hi, depth + 1); lo[bd] = sv;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
  FILE *f = fopen(argv[1], "r");
  if (fscanf(f, "%lf %lf %d %d", &T, &margin, &maxdepth, &K) != 4) return 1;
  for (int k = 0; k < K; k++) { char t[4]; if (fscanf(f, "%s %lf %lf", t, &cc[k], &ss[k]) != 3) return 1; typ[k] = t[0]; }
  D = 2 * K - 1;
  double lo[MAXD], hi[MAXD];
  for (int d = 0; d < D; d++) if (fscanf(f, "%lf %lf", &lo[d], &hi[d]) != 2) return 1;
  fclose(f);
  if (argc > 3) { /* evaluate a point: remaining args */
    for (int d = 0; d < D; d++) { lo[d] = hi[d] = atof(argv[3 + d]); }
    printf("%.12f\n", bound(lo, hi)); return 0;
  }
  out = fopen(argv[2], "wb");
  rec(lo, hi, 0);
  fclose(out);
  printf("nodes %ld leaves %ld fails %ld worst %.9f\n", nnode, nleaf, nfail, worst);
  return nfail ? 3 : 0;
}
