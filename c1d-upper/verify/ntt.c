/* Exact integer polynomial square using four modular transforms, with
   mixed radix recovery of every coefficient. Input: little endian int64. */
#include <gmp.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
_Static_assert(sizeof(long) == 8, "requires LP64 GMP integer interfaces");
typedef uint64_t U;
typedef __uint128_t W;
static const U primes[] = {9223372195768565761ULL, 9223372316027650049ULL,
                           9223372522186080257ULL, 9223373024697253889ULL};
static const U generators[] = {7, 3, 3, 3};
static void die(const char *s) {
  fprintf(stderr, "%s\n", s);
  exit(2);
}
static U powmod(U a, U k, U p) {
  U y = 1;
  while (k) {
    if (k & 1)
      y = (W)y * a % p;
    a = (W)a * a % p;
    k /= 2;
  }
  return y;
}
typedef struct {
  U p, neg_inv, unit;
} Ring;
static inline U mul(U a, U b, Ring r) {
  W z = (W)a * b;
  W total = z + (W)((U)z * r.neg_inv) * r.p;
  U t = total >> 64;
  return (total < z || t >= r.p) ? t - r.p : t;
}
static void transform(U *a, size_t n, int inverse, Ring r, U generator) {
  for (size_t j = 0, i = 1; i < n; i++) {
    size_t k = n >> 1;
    while (j & k) {
      j ^= k;
      k >>= 1;
    }
    j ^= k;
    if (i < j) {
      U tmp = a[i];
      a[i] = a[j];
      a[j] = tmp;
    }
  }
  U *roots = malloc((n > 1 ? n / 2 : 1) * sizeof(U));
  if (!roots)
    die("memory");
  for (size_t len = 2; len <= n; len *= 2) {
    U e = (r.p - 1) / len;
    U w = (W)powmod(generator, inverse ? r.p - 1 - e : e, r.p) * r.unit % r.p;
    size_t half = len / 2;
    roots[0] = r.unit;
    for (size_t j = 1; j < half; j++)
      roots[j] = mul(roots[j - 1], w, r);
    for (size_t i = 0; i < n; i += len)
      for (size_t j = 0; j < half; j++) {
        U u = a[i + j], v = mul(a[i + j + half], roots[j], r);
        U sum = u + v;
        a[i + j] = (sum < u || sum >= r.p) ? sum - r.p : sum;
        a[i + j + half] = u >= v ? u - v : u + r.p - v;
      }
  }
  free(roots);
  if (inverse) {
    U factor = powmod(n, r.p - 2, r.p); /* remove Montgomery encoding too */
    for (size_t i = 0; i < n; i++)
      a[i] = mul(a[i], factor, r);
  }
}
int main(int argc, char **argv) {
  if (argc != 3)
    die("usage: ntt CELLS.bin NUM/DEN");
  double start = (double)clock() / CLOCKS_PER_SEC;
  FILE *f = fopen(argv[1], "rb");
  if (!f)
    die("open");
  if (fseek(f, 0, SEEK_END))
    die("seek");
  long bytes = ftell(f);
  rewind(f);
  if (bytes <= 0 || bytes % 8 || bytes / 8 > (1L << 30))
    die("size");
  size_t n = bytes / 8, m = 1;
  while (m < 2 * n - 1)
    m *= 2;
  int64_t *v = malloc(bytes);
  if (!v)
    die("memory");
  mpz_t sum, bound, product, c, mid, lo, hi, peak;
  mpz_inits(sum, bound, product, c, mid, lo, hi, peak, NULL);
  for (size_t i = 0; i < n; i++) {
    unsigned char b[8];
    if (fread(b, 1, 8, f) != 8)
      die("read");
    U x = 0;
    for (unsigned j = 0; j < 8; j++)
      x |= (U)b[j] << (8 * j);
    v[i] = (int64_t)x;
    mpz_set_si(c, v[i]);
    mpz_add(sum, sum, c);
    mpz_addmul(bound, c, c);
  }
  fclose(f);
  if (!mpz_sgn(sum))
    die("zero integral");
  U *res[4], inverse[4][4];
  mpz_set_ui(product, 1);
  for (unsigned h = 0; h < 4; h++) {
    U p = primes[h], inv = 1;
    /* Pocklington for p=k*2^32+1, 2^32>sqrt(p).
       The only required prime divisor of F=2^32 is 2. */
    if ((p - 1) % ((U)1 << 32) ||
        powmod(generators[h], (p - 1) / 2, p) != p - 1)
      die("prime proof");
    for (int j = 0; j < 6; j++)
      inv *= 2 - p * inv;
    Ring r = {p, -inv, ((W)1 << 64) % p};
    U *a = calloc(m, sizeof(U));
    if (!a)
      die("memory");
    for (size_t i = 0; i < n; i++) {
      U t = v[i] < 0 ? p - (0 - (U)v[i]) : (U)v[i];
      a[i] = (W)t * r.unit % p;
    }
    transform(a, m, 0, r, generators[h]);
    for (size_t i = 0; i < m; i++)
      a[i] = mul(a[i], a[i], r);
    transform(a, m, 1, r, generators[h]);
    res[h] = a;
    mpz_mul_ui(product, product, p);
    for (unsigned k = 0; k < h; k++)
      inverse[k][h] = powmod(primes[k], p - 2, p);
  }
  mpz_fdiv_q_2exp(mid, product, 1);
  if (mpz_cmp(mid, bound) < 0)
    die("CRT range");
  for (size_t i = 0; i < 2 * n - 1; i++) {
    U digit[4];
    for (unsigned h = 0; h < 4; h++) {
      U p = primes[h], d = res[h][i];
      for (unsigned k = 0; k < h; k++) {
        d = (W)(d >= digit[k] ? d - digit[k] : p + d - digit[k]) *
            inverse[k][h] % p;
      }
      digit[h] = d;
    }
    mpz_set_ui(c, digit[3]);
    for (int h = 2; h >= 0; h--) {
      mpz_mul_ui(c, c, primes[h]);
      mpz_add_ui(c, c, digit[h]);
    }
    if (mpz_cmp(c, mid) > 0)
      mpz_sub(c, c, product);
    if (i == 0 || mpz_cmp(c, hi) > 0)
      mpz_set(hi, c);
    if (i == 0 || mpz_cmp(c, lo) < 0)
      mpz_set(lo, c);
  }
  mpz_neg(peak, lo);
  if (mpz_cmp(hi, peak) > 0)
    mpz_set(peak, hi);
  mpq_t ratio, claim;
  mpq_inits(ratio, claim, NULL);
  mpz_mul_ui(mpq_numref(ratio), peak, 2 * n);
  mpz_mul(mpq_denref(ratio), sum, sum);
  mpq_canonicalize(ratio);
  gmp_printf("NTT n=%zu min=%Zd max=%Zd fraction=%Qd sec=%.3f\n", n, lo, hi,
             ratio, (double)clock() / CLOCKS_PER_SEC - start);
  if (mpq_set_str(claim, argv[2], 10) || mpz_sgn(mpq_denref(claim)) <= 0)
    die("invalid claim");
  mpq_canonicalize(claim);
  if (mpq_cmp(ratio, claim))
    die("REJECT fraction mismatch");
  return 0;
}
