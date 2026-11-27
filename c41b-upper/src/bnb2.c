/* Branch-and-bound search engine, version 2 (double precision).
   The tree it writes is re-checked in exact rational arithmetic by the verifiers.

   Box bound = min(U_fat, sum_sigma min(U_tan(sigma), U_fatpiece(sigma))), where the
   region is split into 2^K convex pieces P_sigma (one arm-piece per corridor) and
   U_tan is the Brunn-Minkowski tangent bound  (sqrt(a0) + g.dp/(2 sqrt a0))^2.

   Usage: bnb2 spec.txt out.tree           (search)
          bnb2 spec.txt - z_1 ... z_D       (evaluate area at a point)
   spec.txt: T margin maxdepth K ; K lines "type c s" ; D=2K-1 lines "lo hi".
   Params: h_0 (x_0 = 0), then x_k h_k for k = 1..K-1.
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAXV 80
#define MAXK 10
#define MAXD (2*MAXK)
#define MAXH (2+3*MAXK)

typedef struct { int n; double x[MAXV], y[MAXV]; int lab[MAXV]; } Poly; /* edge i: v_i -> v_{i+1}, label lab[i] */

static int K; static char typ[MAXK]; static double cc[MAXK], ss[MAXK];
static int D; static double T, margin; static int maxdepth;
static FILE *out;
static long nleaf = 0, nnode = 0, nfail = 0, nfatleaf = 0;
static double worst = 0;
static double rng0[MAXD];
static int RULE = 0;
static double CANDF = 32;

/* half-plane: nx*x + ny*y <= o0 + ox*x_k + oh*h_k */
typedef struct { double nx, ny, o0, ox, oh; int k; } HP;
static HP piece[MAXK][2][3];

static void setup(void) {
  for (int k = 0; k < K; k++) {
    double c = cc[k], s = ss[k];
    HP *A = piece[k][0], *B = piece[k][1];
    if (typ[k] == 'L') {
      A[0] = (HP){ c, -s, -1, c, -s, k };
      A[1] = (HP){ -s, -c, 0, -s, -c, k };
      A[2] = (HP){ s, c, 1, s, c, k };
      B[0] = (HP){ -c, s, 1, -c, s, k };
      B[1] = (HP){ c, -s, 0, c, -s, k };
      B[2] = (HP){ -s, -c, 0, -s, -c, k };
    } else {
      A[0] = (HP){ -c, s, -1, -c, s, k };
      A[1] = (HP){ -s, -c, 1, -s, -c, k };
      A[2] = (HP){ s, c, 0, s, c, k };
      B[0] = (HP){ -c, s, 0, -c, s, k };
      B[1] = (HP){ c, -s, 1, c, -s, k };
      B[2] = (HP){ s, c, 0, s, c, k };
    }
  }
}

static void clipL(const Poly *P, double nx, double ny, double c, int lab, Poly *Q) {
  Q->n = 0;
  int m = P->n;
  for (int i = 0; i < m; i++) {
    int j = (i + 1) % m;
    double dp = nx * P->x[i] + ny * P->y[i] - c, dq = nx * P->x[j] + ny * P->y[j] - c;
    if (dp <= 0) {
      Q->x[Q->n] = P->x[i]; Q->y[Q->n] = P->y[i];
      Q->lab[Q->n] = (dq <= 0) ? P->lab[i] : P->lab[i]; Q->n++;
      if (dq > 0 && dp < 0) {
        double t = dp / (dp - dq);
        Q->x[Q->n] = P->x[i] + t * (P->x[j] - P->x[i]); Q->y[Q->n] = P->y[i] + t * (P->y[j] - P->y[i]);
        Q->lab[Q->n] = lab; Q->n++;
      } else if (dq > 0 && dp == 0) {
        Q->lab[Q->n - 1] = lab;
      }
    } else {
      if (dq < 0) {
        double t = dp / (dp - dq);
        Q->x[Q->n] = P->x[i] + t * (P->x[j] - P->x[i]); Q->y[Q->n] = P->y[i] + t * (P->y[j] - P->y[i]);
        Q->lab[Q->n] = P->lab[i]; Q->n++;
      }
    }
  }
}
static double parea(const Poly *P) {
  double s = 0;
  for (int i = 0; i < P->n; i++) { int j = (i + 1) % P->n; s += P->x[i] * P->y[j] - P->x[j] * P->y[i]; }
  return 0.5 * s;
}
static void strip(Poly *P) {
  double B = 1e4;
  P->n = 4; P->x[0] = -B; P->y[0] = 0; P->x[1] = B; P->y[1] = 0; P->x[2] = B; P->y[2] = 1; P->x[3] = -B; P->y[3] = 1;
  for (int i = 0; i < 4; i++) P->lab[i] = -1;
}
static void kr(const double *p, int k, double *x, double *h) {
  if (k == 0) { *x = 0; *h = p[0]; } else { *x = p[2 * k - 1]; *h = p[2 * k]; }
}
static int dx(int k) { return k == 0 ? -1 : 2 * k - 1; }
static int dh(int k) { return k == 0 ? 0 : 2 * k; }

/* max over box of offset */
static double offmax(const HP *H, const double *lo, const double *hi) {
  double x0, h0, x1, h1; kr(lo, H->k, &x0, &h0); kr(hi, H->k, &x1, &h1);
  return H->o0 + (H->ox > 0 ? H->ox * x1 : H->ox * x0) + (H->oh > 0 ? H->oh * h1 : H->oh * h0);
}
static double offat(const HP *H, const double *p) {
  double x, h; kr(p, H->k, &x, &h); return H->o0 + H->ox * x + H->oh * h;
}

/* global fattened bound (version 1) */
static Poly pool[2][1 << MAXK];
static double bound_fat(const double *lo, const double *hi) {
  Poly P, Q; strip(&P);
  double q1x[MAXK], q1y[MAXK], q1c[MAXK], q2x[MAXK], q2y[MAXK], q2c[MAXK];
  for (int k = 0; k < K; k++) {
    double x0, h0, x1, h1; kr(lo, k, &x0, &h0); kr(hi, k, &x1, &h1);
    double c = cc[k], s = ss[k];
    if (typ[k] == 'L') {
      clipL(&P, c, -s, c * x1 - s * h0, 0, &Q); P = Q;
      clipL(&P, -s, -c, -(s * x0 + c * h0), 0, &Q); P = Q;
      q1x[k] = c; q1y[k] = -s; q1c[k] = c * x0 - s * h1 - 1;
      q2x[k] = -s; q2y[k] = -c; q2c[k] = -(s * x1 + c * h1 + 1);
    } else {
      clipL(&P, -c, s, -(c * x0 - s * h1), 0, &Q); P = Q;
      clipL(&P, s, c, s * x1 + c * h1, 0, &Q); P = Q;
      q1x[k] = -c; q1y[k] = s; q1c[k] = -(c * x1 - s * h0 + 1);
      q2x[k] = s; q2y[k] = c; q2c[k] = s * x0 + c * h0 - 1;
    }
    if (P.n < 3) return 0;
  }
  int cur = 0, np = 1; pool[0][0] = P;
  for (int k = 0; k < K; k++) {
    int nn = 0;
    for (int i = 0; i < np; i++) {
      Poly A, Bp, C;
      clipL(&pool[cur][i], -q1x[k], -q1y[k], -q1c[k], 0, &A);
      if (A.n >= 3 && parea(&A) > 1e-15) pool[1 - cur][nn++] = A;
      clipL(&pool[cur][i], q1x[k], q1y[k], q1c[k], 0, &Bp);
      clipL(&Bp, -q2x[k], -q2y[k], -q2c[k], 0, &C);
      if (C.n >= 3 && parea(&C) > 1e-15) pool[1 - cur][nn++] = C;
    }
    cur = 1 - cur; np = nn;
    if (np == 0) return 0;
  }
  double a = 0;
  for (int i = 0; i < np; i++) a += parea(&pool[cur][i]);
  return a;
}

/* piecewise bound */
static double bound_pieces(const double *lo, const double *hi, int *ntan) {
  double pc[MAXD], w[MAXD];
  for (int d = 0; d < D; d++) { pc[d] = 0.5 * (lo[d] + hi[d]); w[d] = hi[d] - lo[d]; }
  double total = 0; *ntan = 0;
  static double ca[1 << MAXK], cf[1 << MAXK], cg[1 << MAXK][MAXD]; int nc = 0;
  int NS = 1 << K;
  for (int sg = 0; sg < NS; sg++) {
    const HP *hp[MAXH]; int nh = 0;
    for (int k = 0; k < K; k++) { int b = (sg >> k) & 1; for (int j = 0; j < 3; j++) hp[nh++] = &piece[k][b][j]; }
    /* fattened piece */
    Poly P, Q; strip(&P);
    for (int i = 0; i < nh && P.n >= 3; i++) { clipL(&P, hp[i]->nx, hp[i]->ny, offmax(hp[i], lo, hi), i, &Q); P = Q; }
    if (P.n < 3) continue;
    double ufat = parea(&P);
    if (ufat <= 1e-15) continue;
    /* tangent at centre */
    strip(&P);
    for (int i = 0; i < nh && P.n >= 3; i++) { clipL(&P, hp[i]->nx, hp[i]->ny, offat(hp[i], pc), i, &Q); P = Q; }
    double utan = 1e18;
    if (P.n >= 3) {
      double a0 = parea(&P);
      if (a0 > 1e-12) {
        double g[MAXD]; for (int d = 0; d < D; d++) g[d] = 0;
        double offc[MAXH]; for (int i = 0; i < nh; i++) offc[i] = offat(hp[i], pc);
        for (int e = 0; e < P.n; e++) {
          int f = (e + 1) % P.n;
          if (P.lab[e] < 0) continue;            /* strip edge: parameter independent */
          /* supporting half-planes of this edge; choose the one with the smallest weighted gradient */
          int best = -1; double bw = 1e300;
          for (int i = 0; i < nh; i++) {
            const HP *H = hp[i];
            double sc = 1e-11 * (1 + fabs(offc[i]));
            if (fabs(H->nx * P.x[e] + H->ny * P.y[e] - offc[i]) > sc) continue;
            if (fabs(H->nx * P.x[f] + H->ny * P.y[f] - offc[i]) > sc) continue;
            int k = H->k;
            double wt = fabs(H->oh) * 0.5 * w[dh(k)] + (dx(k) >= 0 ? fabs(H->ox) * 0.5 * w[dx(k)] : 0);
            if (wt < bw) { bw = wt; best = i; }
          }
          if (best < 0) best = P.lab[e];
          const HP *H = hp[best];
          double len = fabs(-H->ny * (P.x[f] - P.x[e]) + H->nx * (P.y[f] - P.y[e]));
          int k = H->k;
          if (dx(k) >= 0) g[dx(k)] += len * H->ox;
          g[dh(k)] += len * H->oh;
        }
        double m = 0; for (int d = 0; d < D; d++) m += fabs(g[d]) * 0.5 * w[d];
        /* candidate for the joint tangent sum */
        ca[nc] = a0 + m * m / (4 * a0); cf[nc] = ufat; memcpy(cg[nc], g, sizeof(double) * D); nc++;
        continue;
      }
    }
    total += ufat;
  }
  /* choose the subset S of candidates minimising
     sum_S ca + sum_{not S} cf + sum_d |sum_S g_d| w_d/2   (exhaustive if small) */
  double best = 1e300;
  if (nc <= 14) {
    for (int S = 0; S < (1 << nc); S++) {
      double t = 0, Gs[MAXD]; for (int d = 0; d < D; d++) Gs[d] = 0;
      for (int i = 0; i < nc; i++) if ((S >> i) & 1) { t += ca[i]; for (int d = 0; d < D; d++) Gs[d] += cg[i][d]; } else t += cf[i];
      for (int d = 0; d < D; d++) t += fabs(Gs[d]) * 0.5 * w[d];
      if (t < best) best = t;
    }
  } else { /* greedy toggling */
    int in[64]; for (int i = 0; i < nc; i++) in[i] = 1;
    int imp = 1;
    while (imp) {
      imp = 0;
      for (int j = -1; j < nc; j++) {
        if (j >= 0) in[j] ^= 1;
        double t = 0, Gs[MAXD]; for (int d = 0; d < D; d++) Gs[d] = 0;
        for (int i = 0; i < nc; i++) if (in[i]) { t += ca[i]; for (int d = 0; d < D; d++) Gs[d] += cg[i][d]; } else t += cf[i];
        for (int d = 0; d < D; d++) t += fabs(Gs[d]) * 0.5 * w[d];
        if (t < best - 1e-15) { best = t; if (j >= 0) imp = 1; } else if (j >= 0) in[j] ^= 1;
      }
    }
  }
  return total + best;

}

static double bound(const double *lo, const double *hi) {
  double uf = bound_fat(lo, hi);
  if (uf < T - margin) return uf;
  int nt; double up = bound_pieces(lo, hi, &nt);
  return up < uf ? up : uf;
}

static double pointarea(const double *p) { return bound_fat(p, p); }

static int choose(double *lo, double *hi, double b) {
  int bd = 0; double bv = -1e18;
  double mrw = 0; for (int d = 0; d < D; d++) { double r = (hi[d] - lo[d]) / rng0[d]; if (r > mrw) mrw = r; }
  int cand[MAXD]; for (int d = 0; d < D; d++) cand[d] = ((hi[d] - lo[d]) / rng0[d] >= mrw / CANDF);
  for (int d = 0; d < D; d++) { if ((hi[d]-lo[d])/rng0[d] == mrw) { bd = d; break; } }
  for (int d = 0; d < D; d++) {
    if (!cand[d]) continue;
    double m = 0.5 * (lo[d] + hi[d]);
    double l2[MAXD], h2[MAXD]; memcpy(l2, lo, sizeof(double) * D); memcpy(h2, hi, sizeof(double) * D);
    l2[d] = m; h2[d] = m; double bc = bound(l2, h2);
    double t = (b - bc) + 1e-7 * (hi[d] - lo[d]) / rng0[d];
    if (t > bv) { bv = t; bd = d; }
  }
  /* pair (x_k,h_k) collapse */
  for (int k = 1; k < K; k++) {
    int d1 = 2 * k - 1, d2 = 2 * k;
    if (!cand[d1] && !cand[d2]) continue;
    double l2[MAXD], h2[MAXD]; memcpy(l2, lo, sizeof(double) * D); memcpy(h2, hi, sizeof(double) * D);
    l2[d1] = h2[d1] = 0.5 * (lo[d1] + hi[d1]); l2[d2] = h2[d2] = 0.5 * (lo[d2] + hi[d2]);
    double t = b - bound(l2, h2);
    if (t > 2 * bv + 1e-12) {
      bv = t / 2;
      bd = (!cand[d2] || (cand[d1] && (hi[d1] - lo[d1]) / rng0[d1] >= (hi[d2] - lo[d2]) / rng0[d2])) ? d1 : d2;
    }
  }
  return bd;
}

static void rec(double *lo, double *hi, int depth) {
  nnode++;
  double b = bound(lo, hi);
  if (b < T - margin) { fputc(0, out); nleaf++; return; }
  if (depth >= maxdepth) {
    nfail++; if (b > worst) worst = b;
    fputc(255, out); nleaf++;
    if (nfail < 10) { fprintf(stderr, "FAIL b=%.9f box:", b); for (int d = 0; d < D; d++) fprintf(stderr, " [%.6f,%.6f]", lo[d], hi[d]); fprintf(stderr, "\n"); }
    return;
  }
  int bd = choose(lo, hi, b);
  fputc(1 + bd, out);
  double m = 0.5 * (lo[bd] + hi[bd]), sv = hi[bd];
  hi[bd] = m; rec(lo, hi, depth + 1); hi[bd] = sv;
  sv = lo[bd]; lo[bd] = m; rec(lo, hi, depth + 1); lo[bd] = sv;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
  FILE *f = fopen(argv[1], "r");
  if (fscanf(f, "%lf %lf %d %d", &T, &margin, &maxdepth, &K) != 4) return 1;
  for (int k = 0; k < K; k++) { char t[4]; if (fscanf(f, "%3s %lf %lf", t, &cc[k], &ss[k]) != 3) return 1; typ[k] = t[0]; }
  D = 2 * K - 1;
  double lo[MAXD], hi[MAXD];
  for (int d = 0; d < D; d++) if (fscanf(f, "%lf %lf", &lo[d], &hi[d]) != 2) return 1;
  fclose(f);
  setup();
  if (getenv("RULE")) RULE = atoi(getenv("RULE"));
  if (getenv("CANDF")) CANDF = atof(getenv("CANDF"));
  for (int d = 0; d < D; d++) rng0[d] = hi[d] - lo[d];
  if (argc > 3) {
    double p[MAXD]; for (int d = 0; d < D; d++) p[d] = atof(argv[3 + d]);
    printf("fat %.12f\n", pointarea(p));
    int nt; printf("pieces %.12f\n", bound_pieces(p, p, &nt)); return 0;
  }
  out = fopen(argv[2], "wb");
  rec(lo, hi, 0);
  fclose(out);
  printf("nodes %ld leaves %ld fails %ld worst %.9f\n", nnode, nleaf, nfail, worst);
  return nfail ? 3 : 0;
}
