/* Third independent verifier: pure O(N^2) direct exact __int128 loop (zero FFT, zero NTT, zero Kronecker, zero float). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <inttypes.h>
#include <time.h>

static void print_u128(unsigned __int128 x) {
    if (x == 0) { putchar('0'); return; }
    char buf[64];
    int n = 0;
    while (x > 0) { buf[n++] = (char)('0' + (int)(x % 10)); x /= 10; }
    while (n > 0) putchar(buf[--n]);
}

int main(int argc, char **argv) {
    for (int a = 1; a < argc; a++) {
        FILE *fp = fopen(argv[a], "rb");
        if (!fp) { perror("fopen"); return 1; }
        fseek(fp, 0, SEEK_END);
        long sz = ftell(fp);
        fseek(fp, 0, SEEK_SET);
        char *buf = malloc((size_t)sz + 1);
        if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) return 1;
        buf[sz] = 0;
        fclose(fp);

        const char *pn = strstr(buf, "\"n\"");
        const char *pD = strstr(buf, "\"D\"");
        const char *ph = strstr(buf, "\"heights_int\"");
        if (!pn || !pD || !ph) return 2;
        int64_t N = strtoll(strchr(pn, ':') + 1, NULL, 10);
        int64_t D = strtoll(strchr(pD, ':') + 1, NULL, 10);
        const char *p = strchr(ph, '[');
        if (!p) return 2;
        p++;

        uint64_t *k = malloc((size_t)N * sizeof(uint64_t));
        uint64_t *r = malloc((size_t)N * sizeof(uint64_t));
        unsigned __int128 sumk = 0;
        for (int64_t i = 0; i < N; i++) {
            while (*p && (*p < '0' || *p > '9')) p++;
            char *end;
            int64_t v = strtoll(p, &end, 10);
            p = end;
            if (v < 0 || v > D) { fprintf(stderr, "bound fail\n"); return 3; }
            k[i] = (uint64_t)v;
            sumk += (uint64_t)v;
        }
        if (2 * sumk != (unsigned __int128)N * (unsigned __int128)D) {
            fprintf(stderr, "mass fail\n"); return 4;
        }
        for (int64_t j = 0; j < N; j++) r[j] = (uint64_t)D - k[N - 1 - j];

        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        unsigned __int128 maxT = 0;
        int64_t argm = -1;
        for (int64_t m = 0; m <= 2 * N - 2; m++) {
            int64_t lo = (m - (N - 1) > 0) ? (m - (N - 1)) : 0;
            int64_t hi = (m < N - 1) ? m : (N - 1);
            unsigned __int128 acc = 0;
            for (int64_t i = lo; i <= hi; i++) {
                acc += (unsigned __int128)k[i] * (unsigned __int128)r[m - i];
            }
            if (argm < 0 || acc > maxT) { maxT = acc; argm = m; }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
        printf("BRUTEFORCE_O_N2 (%s): N=%" PRId64 ", D=%" PRId64 ", max_T=", argv[a], N, D);
        print_u128(maxT);
        printf(" (fits signed int64: %s) at m=%" PRId64 " (s=%" PRId64 ") in %.3fs\n",
               (maxT <= (unsigned __int128)INT64_MAX ? "YES" : "NO"), argm, (N - 1 - argm), dt);
        free(k); free(r); free(buf);
    }
    return 0;
}
