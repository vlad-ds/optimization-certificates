/* parallel driver around bnb2.c: expand the tree to depth TOPD, then fork workers on the
   frontier subtrees and assemble one preorder tree. usage: bnb3 spec out.tree TOPD NW */
#define main bnb2_main
#include "bnb2.c"
#undef main
#include <unistd.h>
#include <sys/wait.h>
static double (*FL)[MAXD], (*FH)[MAXD]; static int nfront = 0, capf = 0;
static unsigned char *top; static long ntop = 0, captop = 0;
static int TOPD;
static void putop(int c){ if(ntop==captop){captop=captop?2*captop:1<<20; top=realloc(top,captop);} top[ntop++]=(unsigned char)c; }
static void rec_top(double *lo, double *hi, int depth) {
  double b = bound(lo, hi);
  if (b < T - margin) { putop(0); return; }
  if (depth >= TOPD) {
    putop(254);
    if (nfront == capf) { capf = capf ? 2 * capf : 4096; FL = realloc(FL, sizeof(double[MAXD]) * capf); FH = realloc(FH, sizeof(double[MAXD]) * capf); }
    memcpy(FL[nfront], lo, sizeof(double) * MAXD); memcpy(FH[nfront], hi, sizeof(double) * MAXD); nfront++;
    return;
  }
  int bd = choose(lo, hi, b);
  putop(1 + bd);
  double m = 0.5 * (lo[bd] + hi[bd]), sv = hi[bd];
  hi[bd] = m; rec_top(lo, hi, depth + 1); hi[bd] = sv;
  sv = lo[bd]; lo[bd] = m; rec_top(lo, hi, depth + 1); lo[bd] = sv;
}
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r");
  if (fscanf(f, "%lf %lf %d %d", &T, &margin, &maxdepth, &K) != 4) return 1;
  for (int k = 0; k < K; k++) { char t[4]; if (fscanf(f, "%3s %lf %lf", t, &cc[k], &ss[k]) != 3) return 1; typ[k] = t[0]; }
  D = 2 * K - 1; double lo[MAXD], hi[MAXD];
  for (int d = 0; d < D; d++) if (fscanf(f, "%lf %lf", &lo[d], &hi[d]) != 2) return 1;
  fclose(f); setup(); for (int d = 0; d < D; d++) rng0[d] = hi[d] - lo[d];
  TOPD = atoi(argv[3]); int NW = atoi(argv[4]);
  rec_top(lo, hi, 0);
  fprintf(stderr, "top: %ld bytes, %d frontier boxes\n", ntop, nfront);
  char fn[4096];
  for (int w = 0; w < NW; w++) {
    if (fork() == 0) {
      snprintf(fn, sizeof fn, "%s.part%d", argv[2], w);
      out = fopen(fn, "wb");
      char ixn[4096]; snprintf(ixn, sizeof ixn, "%s.idx%d", argv[2], w); FILE *ix = fopen(ixn, "wb");
      for (int i = w; i < nfront; i += NW) {
        long st = ftell(out);
        rec(FL[i], FH[i], TOPD);
        long en = ftell(out); long rec2[3] = { i, st, en - st }; fwrite(rec2, sizeof(long), 3, ix);
      }
      fclose(out); fclose(ix);
      fprintf(stderr, "worker %d: nodes %ld leaves %ld fails %ld worst %.9f\n", w, nnode, nleaf, nfail, worst);
      _exit(nfail ? 3 : 0);
    }
  }
  int bad = 0; for (int w = 0; w < NW; w++) { int st; wait(&st); if (!WIFEXITED(st) || WEXITSTATUS(st)) bad = 1; }
  /* assemble */
  long *off = malloc(sizeof(long) * nfront), *len = malloc(sizeof(long) * nfront); int *who = malloc(sizeof(int) * nfront);
  FILE *parts[64];
  for (int w = 0; w < NW; w++) {
    snprintf(fn, sizeof fn, "%s.idx%d", argv[2], w); FILE *ix = fopen(fn, "rb"); long r3[3];
    while (fread(r3, sizeof(long), 3, ix) == 3) { off[r3[0]] = r3[1]; len[r3[0]] = r3[2]; who[r3[0]] = w; }
    fclose(ix); remove(fn);
    snprintf(fn, sizeof fn, "%s.part%d", argv[2], w); parts[w] = fopen(fn, "rb");
  }
  FILE *o = fopen(argv[2], "wb"); long fi = 0, total = 0; unsigned char *buf = malloc(1 << 20);
  for (long i = 0; i < ntop; i++) {
    if (top[i] != 254) { fputc(top[i], o); total++; continue; }
    FILE *pp = parts[who[fi]]; fseek(pp, off[fi], SEEK_SET); long rem = len[fi];
    while (rem > 0) { long ch = rem > (1 << 20) ? (1 << 20) : rem; if (fread(buf, 1, ch, pp) != (size_t)ch) return 4; fwrite(buf, 1, ch, o); rem -= ch; }
    total += len[fi]; fi++;
  }
  fclose(o);
  for (int w = 0; w < NW; w++) { fclose(parts[w]); snprintf(fn, sizeof fn, "%s.part%d", argv[2], w); remove(fn); }
  fprintf(stderr, "assembled %ld bytes, fails=%d\n", total, bad);
  return bad ? 3 : 0;
}
