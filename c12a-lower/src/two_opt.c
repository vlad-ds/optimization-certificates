/* 2-opt local search with neighbour lists (heuristic upper bound on the tour length; empirical only).
   Input (stdin): n torus(0/1) side, then n lines "x y", then n*K neighbour indices (K given in argv).
   Output: tour length. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int n, K, torus; static double side, *X, *Y; static int *nb, *tour, *pos;
static double dist(int a, int b) {
  double dx = fabs(X[a] - X[b]), dy = fabs(Y[a] - Y[b]);
  if (torus) { if (dx > side / 2) dx = side - dx; if (dy > side / 2) dy = side - dy; }
  return sqrt(dx * dx + dy * dy);
}
static void reverse(int i, int j) { /* reverse tour[i..j] cyclically, i<=j positions */
  while (i < j) { int a = tour[i], b = tour[j]; tour[i] = b; pos[b] = i; tour[j] = a; pos[a] = j; i++; j--; }
}
int main(int argc, char **argv) {
  K = atoi(argv[1]);
  if (scanf("%d %d %lf", &n, &torus, &side) != 3) return 1;
  X = malloc(n * sizeof(double)); Y = malloc(n * sizeof(double));
  nb = malloc((size_t)n * K * sizeof(int)); tour = malloc(n * sizeof(int)); pos = malloc(n * sizeof(int));
  for (int i = 0; i < n; i++) if (scanf("%lf %lf", &X[i], &Y[i]) != 2) return 1;
  for (long i = 0; i < (long)n * K; i++) if (scanf("%d", &nb[i]) != 1) return 1;
  /* nearest-neighbour start */
  char *used = calloc(n, 1); int cur = 0; used[0] = 1; tour[0] = 0;
  for (int k = 1; k < n; k++) {
    int best = -1; double bd = 1e300;
    for (int j = 0; j < K; j++) { int c = nb[(long)cur * K + j]; if (!used[c]) { double d = dist(cur, c); if (d < bd) { bd = d; best = c; } } }
    if (best < 0) for (int c = 0; c < n; c++) if (!used[c]) { double d = dist(cur, c); if (d < bd) { bd = d; best = c; } }
    used[best] = 1; tour[k] = best; cur = best;
  }
  for (int i = 0; i < n; i++) pos[tour[i]] = i;
  int improved = 1;
  while (improved) {
    improved = 0;
    for (int i = 0; i < n; i++) {
      int a = tour[i], b = tour[(i + 1) % n]; double dab = dist(a, b);
      for (int j = 0; j < K; j++) {
        int c = nb[(long)a * K + j]; double dac = dist(a, c); if (dac >= dab) break;
        int pc = pos[c], d = tour[(pc + 1) % n];
        double delta = dac + dist(b, d) - dab - dist(c, d);
        if (delta < -1e-12) { /* reverse b..c */
          int pi = (i + 1) % n, pj = pc;
          if (pi <= pj) reverse(pi, pj); else { reverse(pj + 1, pi - 1); }
          improved = 1; break;
        }
      }
    }
  }
  double L = 0; for (int i = 0; i < n; i++) L += dist(tour[i], tour[(i + 1) % n]);
  printf("%.10f\n", L); return 0;
}
