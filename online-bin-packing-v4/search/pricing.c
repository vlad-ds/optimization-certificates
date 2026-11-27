/* Candidate generation only. Exact machine checks live in verify/. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 U;
typedef struct {
    U size;
    double gain, rate;
    int id;
} Item;
typedef struct {
    Item *item;
    int n;
    double best, grid, cutoff;
    int *path, *out;
    unsigned visits;
} Search;
static int rankrate(const void *a, const void *b) {
    double x = ((const Item *)a)->rate, y = ((const Item *)b)->rate;
    return (x < y) - (x > y);
}
static void dfs(Search *s, int j, U room, double got) {
    if (++s->visits > 6000) return;
    if (got > s->best) {
        s->best = got;
        memcpy(s->out, s->path, s->n * sizeof(int));
    }
    for (; j < s->n; j++) {
        if (s->visits > 6000) return;
        Item i = s->item[j];
        if (got + ((double)room / s->grid) * i.rate <=
            (s->best > s->cutoff ? s->best : s->cutoff) + 2e-14)
            return;
        int cnt = room < i.size ? 0 : (int)(room / i.size);
        for (int k = cnt; k > 0; k--) {
            s->path[j] = k;
            dfs(s, j + 1, room - k * i.size, got + k * i.gain);
        }
        s->path[j] = 0;
    }
}
double pricing(int n, const uint64_t *halves, const int *order, const double *gains, uint64_t caphi,
               uint64_t caplo, double grid, double cutoff, int *counts) {
    Item items[n + 1];
    int kept = 0;
    double last = 0.;
    U cap = ((U)caphi << 64) | caplo;
    for (int j = 0; j < n; j++) {
        int id = order[j];
        U size = ((U)halves[2 * id] << 64) | halves[2 * id + 1];
        double p = gains[id];
        if (size > cap || p <= last + 1e-14)
            continue;
        if (kept && items[kept - 1].size == size)
            kept--;
        items[kept++] = (Item){size, p, p / ((double)size / grid), id};
        last = p;
    }
    qsort(items, kept, sizeof(Item), rankrate);
    int path[n + 1], out[n + 1];
    memset(path, 0, sizeof(path));
    memset(out, 0, sizeof(out));
    Search s = {items, kept, 0., grid, cutoff, path, out, 0};
    dfs(&s, 0, cap, 0.);
    for (int j = 0; j < kept; j++)
        if (out[j])
            counts[items[j].id] = out[j];
    return s.best;
}
