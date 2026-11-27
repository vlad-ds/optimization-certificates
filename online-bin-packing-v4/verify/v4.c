/* Stand-alone v4 checker. The only external arithmetic dependency is libgmp. */
#include <errno.h>
#include <stdio.h>
#include <gmp.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { MAXCLASS = 4096, MAXROW = 20000, MAXTYPE = 32768, GRID = 6000 };
typedef mpq_ptr Rat;
static mpq_t *pages[4096];
static size_t cursor, made;
static void require(bool test, const char *label) {
    if (!test) {
        fprintf(stderr, "reject: %s\n", label);
        exit(1);
    }
}
static Rat temp(void) {
    size_t i = cursor++, p = i / 512;
    require(p < 4096, "rational arena");
    if (!pages[p])
        pages[p] = calloc(512, sizeof(mpq_t));
    require(pages[p] != NULL, "allocation");
    Rat r = pages[p][i % 512];
    if (i == made) {
        mpq_init(r);
        made++;
    }
    return r;
}
static Rat integer(long n) {
    Rat q = temp();
    mpq_set_si(q, n, 1);
    return q;
}
static Rat number(const char *s) {
    Rat r = temp();
    require(mpq_set_str(r, s, 10) == 0 && mpz_sgn(mpq_denref(r)) > 0, "rational syntax");
    mpq_canonicalize(r);
    return r;
}
static Rat plus(Rat a, Rat b) {
    Rat r = temp();
    mpq_add(r, a, b);
    return r;
}
static Rat minus(Rat a, Rat b) {
    Rat r = temp();
    mpq_sub(r, a, b);
    return r;
}
static Rat times(Rat a, Rat b) {
    Rat r = temp();
    mpq_mul(r, a, b);
    return r;
}
static Rat quot(Rat a, Rat b) {
    Rat r = temp();
    require(mpq_sgn(b) != 0, "division");
    mpq_div(r, a, b);
    return r;
}
static Rat maxq(Rat a, Rat b) { return mpq_cmp(a, b) > 0 ? a : b; }
static Rat minq(Rat a, Rat b) { return mpq_cmp(a, b) < 0 ? a : b; }
static Rat zero, one, half, third;
static FILE *get(const char *path) {
    FILE *f = fopen(path, "r");
    require(f != NULL, "input file");
    return f;
}
static FILE *sibling(const char *path, const char *name, bool required) {
    char *s = calloc(strlen(path) + strlen(name) + 2, 1);
    require(s != NULL, "path");
    strcpy(s, path);
    char *base = strrchr(s, '/');
    strcpy(base ? base + 1 : s, name);
    FILE *f = fopen(s, "r");
    free(s);
    if (!f)
        require(!required && errno == ENOENT, "sibling table");
    return f;
}
typedef struct {
    int id;
    Rat mass, vol;
} Type;
typedef struct {
    Type *data;
    int n;
    Rat mean;
} Class;
typedef struct {
    Rat left, right, u, v, w, boost;
} Row;
static Class cl[MAXCLASS];
static Row rows[MAXROW];
static int nclass, large, nrow, nband, constants;
static Rat edge[MAXCLASS], reserve[MAXCLASS], band[MAXCLASS], minfill;
static bool anchor_on;
static Rat sand_lower[MAXCLASS], sand_fill[MAXCLASS];
static int sand_layers;

static Rat anchor_scale;
static int records(FILE *f, char **parts, int n) {
    static char buf[16384];
    if (!fgets(buf, sizeof buf, f)) {
        require(feof(f), "file read");
        return 0;
    }
    int i = 0;
    char *s = strtok(buf, " \t\r\n");
    while (s) {
        require(i < n, "extra fields");
        parts[i++] = s;
        s = strtok(NULL, " \t\r\n");
    }
    require(i == n, "missing fields");
    return 1;
}
static int indexof(const char *s) {
    char *tail;
    long n = strtol(s, &tail, 10);
    require(*s && !*tail && n >= -4 && n < 10000000, "integer");
    return (int)n;
}
static int locate(Rat x) {
    int l = 2, h = nclass;
    while (l < h) {
        int m = (l + h) / 2;
        if (mpq_cmp(edge[m], x) <= 0)
            h = m;
        else
            l = m + 1;
    }
    return l;
}
static int rowof(Rat x) {
    int l = 0, r = nrow;
    while (l < r) {
        int m = (l + r) / 2;
        if (mpq_cmp(rows[m].left, x) < 0)
            l = m + 1;
        else
            r = m;
    }
    return l;
}
static void cut(Rat x) {
    int j = rowof(x);
    require(!mpq_cmp(x, half) || (j < nrow && !mpq_cmp(rows[j].left, x)), "scenario coverage");
}
static Type *findtype(int j, int id) {
    for (int i = 0; i < cl[j].n; i++)
        if (cl[j].data[i].id == id)
            return &cl[j].data[i];
    return NULL;
}
static void load(char **av) {
    FILE *f = get(av[1]);
    char *s[8];
    while (records(f, s, 2)) {
        require(nclass < MAXCLASS - 1 && indexof(s[0]) == nclass, "boundary indexing");
        Rat v = edge[nclass] = number(s[1]);
        require(mpq_sgn(v) > 0 && (!nclass || mpq_cmp(edge[nclass - 1], v) > 0), "boundary order");
        if (!mpq_cmp(v, third))
            large = nclass;
        nclass++;
    }
    fclose(f);
    require(nclass > 3 && large > 1 && !mpq_cmp(one, edge[0]) && !mpq_cmp(half, edge[1]),
            "basic boundaries");
    bool historical = getenv("VERIFY_HISTORICAL") != NULL;
    f = sibling(av[1], "reserves", !historical);
    bool old_targets = !f;
    int nt = 0;
    if (old_targets) {
        reserve[1] = number("17/60");
        reserve[2] = one;
        nt = 2;
    }
    while (f && records(f, s, 2)) {
        int i = indexof(s[0]);
        require(i == ++nt && i < MAXCLASS, "tiny target index");
        Rat r = reserve[i] = number(s[1]);
        require(mpq_sgn(r) > 0 && mpq_cmp(r, one) <= 0, "tiny target");
    }
    if (f)
        fclose(f);
    f = get(av[2]);
    int count = 0;
    while (records(f, s, 3)) {
        int j = indexof(s[0]), i = indexof(s[1]);
        require(j >= 2 && j <= nclass && i > 0 && !findtype(j, i) && ++count < MAXTYPE,
                "container index");
        Class *c = &cl[j];
        c->data = realloc(c->data, sizeof(Type) * (c->n + 1));
        require(c->data != NULL, "types");
        Type *t = &c->data[c->n++];
        memset(t, 0, sizeof(*t));
        t->id = i;
        t->mass = number(s[2]);
        require(j != nclass || i <= nt, "tiny reservation");
        t->vol = j == nclass ? reserve[i] : times(integer(i), edge[j - 1]);
        require(mpq_sgn(t->mass) > 0 && mpq_cmp(t->vol, one) <= 0, "container or share");
        require(j > large || i <= 2, "large cardinality");
    }
    fclose(f);
    for (int j = 2; j <= nclass; j++) {
        Rat mass = integer(0), mean = integer(0);
        for (int i = 0; i < cl[j].n; i++) {
            Type t = cl[j].data[i];
            mpq_add(mass, mass, t.mass);
            mpq_add(mean, mean, times(integer(t.id), t.mass));
        }
        require(!mpq_cmp(mass, one), "reserve balance");
        cl[j].mean = mean;
        if (j <= large)
            require(findtype(j, 2) != NULL, "pair quota");
    }
    bool has_bands = strcmp(av[5], "-") != 0;
    f = has_bands ? sibling(av[5], "closure", !historical) : NULL;
    bool hybrid_mode = f != NULL;
    if (f) {
        require(records(f, s, 1) && !strcmp(s[0], "hybrid-uniform") && !records(f, s, 1),
                "tiny closure mode");
        fclose(f);
    }
    f = has_bands ? get(av[5]) : NULL;
    Rat last = zero;
    while (f && records(f, s, 1)) {
        Rat h = number(s[0]);
        require(nband < MAXCLASS - 1 && mpq_cmp(h, last) > 0 && mpq_cmp(h, edge[nclass - 1]) < 0,
                "band order");
        band[nband++] = last = h;
    }
    if (f)
        fclose(f);
    band[nband++] = edge[nclass - 1];
    Rat fine_limit = number("1/100");
    minfill = one;
    for (int k = 0; k < nband; k++) {
        Rat h = band[k], l = k ? band[k - 1] : zero, avg = integer(0);
        for (int i = 0; i < cl[nclass].n; i++) {
            Type t = cl[nclass].data[i];
            Rat z = quot(t.vol, h);
            mpz_t floor;
            mpz_init(floor);
            mpz_fdiv_q(floor, mpq_numref(z), mpq_denref(z));
            Rat mult = temp();
            mpq_set_z(mult, floor);
            mpz_clear(floor);
            Rat by_load = minus(t.vol, h), by_count = times(l, mult);
            Rat fill = hybrid_mode ? maxq(by_load, by_count)
                                   : (!k || mpq_cmp(h, fine_limit) <= 0 ? by_load : by_count);
            require(mpq_sgn(fill) > 0, "tiny fill");
            mpq_add(avg, avg, times(fill, t.mass));
        }
        minfill = minq(minfill, avg);
        if (!hybrid_mode) {
            if (!k || mpq_cmp(l, fine_limit) <= 0) {
                sand_lower[sand_layers] = l;
                sand_fill[sand_layers++] = minfill;
            } else
                sand_fill[sand_layers - 1] = minfill;
        }
    }
    if (hybrid_mode) {
        sand_layers = 1;
        sand_lower[0] = zero;
        sand_fill[0] = minfill;
    }
    f = sibling(av[1], "global-anchors", !historical);
    if (f) {
        char policy[32], factor[1024], tail[2];
        int fields = fscanf(f, "%31s %1023s %1s", policy, factor, tail);
        require((fields == 1 || fields == 2) && !strcmp(policy, "width-scaled"),
                "global anchor rule");
        anchor_scale = fields == 2 ? number(factor) : one;
        require(mpq_sgn(anchor_scale) >= 0, "global anchor discount");
        fclose(f);
        anchor_on = true;
    }
    f = get(av[3]);
    last = zero;
    while (records(f, s, 5)) {
        require(nrow < MAXROW, "row count");
        Row *r = &rows[nrow++];
        r->left = number(s[0]);
        r->right = number(s[1]);
        r->u = number(s[2]);
        r->v = number(s[3]);
        r->w = number(s[4]);
        r->boost = one;
        require(!mpq_cmp(last, r->left) && mpq_cmp(r->left, r->right) < 0, "scenario coverage");
        last = r->right;
        require(mpq_sgn(r->u) >= 0 && mpq_cmp(r->u, r->v) <= 0 && mpq_cmp(r->v, one) <= 0 &&
                    mpq_sgn(r->w) >= 0 && mpq_cmp(r->w, one) <= 0,
                "dual range");
        int j = locate(r->left);
        if (j <= large) {
            Rat d = findtype(j, 2)->mass, a = minus(one, d);
            require(mpq_cmp(plus(times(plus(one, d), r->u), times(a, r->w)), one) >= 0,
                    "regular singleton");
            require(mpq_cmp(plus(times(d, r->u), r->v), one) >= 0, "convenient pair");
            require(
                mpq_cmp(plus(times(a, r->v), times(d, plus(plus(r->u, r->u), minus(one, r->w)))),
                        one) >= 0,
                "matched pair");
        } else
            require(!mpq_sgn(r->u) && !mpq_sgn(r->v), "ordinary dual");
    }
    fclose(f);
    require(nrow && !mpq_cmp(last, half), "scenario coverage");
    for (int j = 1; j < nclass; j++)
        cut(edge[j]);
    for (int j = 2; j <= nclass; j++)
        for (int i = 0; i < cl[j].n; i++) {
            Type t = cl[j].data[i];
            cut(minq(t.vol, minus(one, t.vol)));
        }
    f = sibling(av[1], "tiny-weights", false);
    if (f) {
        while (records(f, s, 3)) {
            Rat x = number(s[0]), y = number(s[1]), z = number(s[2]);
            int i = rowof(x);
            require(i < nrow && !mpq_cmp(x, rows[i].left) && !mpq_cmp(y, rows[i].right) &&
                        rows[i].boost == one && mpq_cmp(z, one) >= 0,
                    "tiny factor");
            rows[i].boost = z;
        }
        fclose(f);
    }
    int exceptional = 14;
    if (old_targets) {
        Rat worst = integer(3);
        for (int j = 2; j <= large; j++) {
            Type *single = findtype(j, 1);
            if (!single)
                continue;
            Rat a = single->mass, d = findtype(j, 2)->mass;
            Rat lambda = quot(integer(5), d);
            worst = maxq(worst, plus(integer(8), times(lambda, plus(integer(2), quot(one, a)))));
        }
        mpz_t ceil;
        mpz_init(ceil);
        mpz_cdiv_q(ceil, mpq_numref(worst), mpq_denref(worst));
        require(mpz_fits_sint_p(ceil), "historical additive range");
        exceptional = (int)mpz_get_si(ceil);
        mpz_clear(ceil);
    }
    constants = exceptional + 6 * (large - 1) + 3 * nband * cl[nclass].n;
    Rat small_total = integer(0);
    for (int j = large + 1; j < nclass; j++) {
        Class c = cl[j];
        int longest = 0;
        for (int i = 0; i < c.n; i++)
            if (c.data[i].id > longest)
                longest = c.data[i].id;
        if (!anchor_on) {
            constants += (1 + longest) * c.n;
            continue;
        }
        long unused = longest - 1;
        for (int i = 0; i < c.n; i++)
            unused += longest - c.data[i].id;
        constants += c.n - 1;
        mpq_add(small_total, small_total, quot(integer(unused), c.mean));
    }
    mpz_t up;
    mpz_init(up);
    mpz_cdiv_q(up, mpq_numref(small_total), mpq_denref(small_total));
    require(mpz_fits_sint_p(up), "small allowance range");
    constants += (int)mpz_get_si(up);
    mpz_clear(up);
}
typedef struct {
    Rat s, h;
    int code;
} Proxy;
typedef struct {
    Proxy a[MAXCLASS + 4];
    int n;
} Menu;
static void addproxy(Menu *m, Rat s, Rat h, int code) {
    require(m->n < MAXCLASS + 4, "proxy count");
    m->a[m->n++] = (Proxy){s, h, code};
}
static Rat build(Row r, Menu *whole, Menu *gap, bool check_density, bool broken) {
    int k = locate(r.left);
    Rat density = NULL;
    addproxy(whole, half, broken ? integer(2) : r.w, -1);
    for (int j = 2; j <= nclass; j++) {
        if (j == k && k <= large) {
            addproxy(whole, r.left, r.v, -3);
            if (mpq_cmp(edge[j], r.left) < 0)
                addproxy(whole, edge[j], r.u, -2);
            addproxy(gap, edge[j], r.u, -2);
            continue;
        }
        Rat cost = integer(0);
        for (int i = 0; i < cl[j].n; i++) {
            Type t = cl[j].data[i];
            Rat neg = minus(one, r.w);
            Rat base = mpq_cmp(t.vol, half) > 0
                           ? (mpq_cmp(plus(t.vol, r.left), one) >= 0 ? one : r.w)
                           : (mpq_cmp(t.vol, r.left) <= 0 ? neg : one);
            mpq_add(cost, cost, times(base, t.mass));
        }
        if (j == nclass) {
            density = quot(cost, minfill);
            if (check_density)
                require(mpq_sgn(density) >= 0 && mpq_cmp(density, integer(2)) <= 0, "tiny density");
            break;
        }
        Rat basic = quot(cost, cl[j].mean);
        if (anchor_on && j <= large && mpq_cmp(r.right, third) <= 0) {
            Rat h = edge[j - 1], g = minus(minus(one, r.right), h);
            if (mpq_cmp(plus(plus(h, h), r.left), one) >= 0 && mpq_cmp(edge[j], g) < 0 &&
                mpq_cmp(g, h) < 0) {
                Rat strength = times(anchor_scale, minus(g, edge[j]));
                require(mpq_cmp(strength, one) <= 0, "global anchor discount");
                Rat beta = times(minus(one, r.w), strength), d = findtype(j, 2)->mass;
                basic = quot(minus(one, times(d, beta)), plus(one, d));
                addproxy(whole, g, plus(basic, beta), -4);
            }
        }
        addproxy(whole, edge[j], basic, j);
        if (j >= k)
            addproxy(gap, edge[j], basic, j);
    }
    return times(r.boost, density);
}
typedef struct {
    Rat size, gain, rate;
} Choice;
static int bysize(const void *pa, const void *pb) {
    const Choice *a = pa, *b = pb;
    int c = mpq_cmp(a->size, b->size);
    return c ? c : mpq_cmp(b->gain, a->gain);
}
static int byrate(const void *pa, const void *pb) {
    const Choice *a = pa, *b = pb;
    return mpq_cmp(b->rate, a->rate);
}
typedef struct {
    Choice *a;
    int n, hits;
    Rat best;
    uint64_t *upper;
} Search;
static uint64_t rounded(Rat r, uint64_t multiple, bool ceiling) {
    mpz_t a;
    mpz_init(a);
    mpz_mul_ui(a, mpq_numref(r), multiple);
    if (ceiling)
        mpz_cdiv_q(a, a, mpq_denref(r));
    else
        mpz_fdiv_q(a, a, mpq_denref(r));
    require(mpz_sgn(a) >= 0 && mpz_fits_ulong_p(a), "rounding range");
    unsigned long x = mpz_get_ui(a);
    mpz_clear(a);
    return x;
}
static const uint64_t profit_unit = 10000000000UL;
static void envelope(Search *s) {
    size_t stride = GRID + 1;
    s->upper = calloc((s->n + 1) * stride, sizeof(uint64_t));
    require(s->upper != NULL, "knapsack table");
    for (int i = s->n - 1; i >= 0; i--) {
        uint64_t *row = s->upper + i * stride;
        memcpy(row, row + stride, stride * sizeof(*row));
        int size = (int)rounded(s->a[i].size, GRID, false);
        uint64_t gain = rounded(s->a[i].gain, profit_unit, true);
        require(size > 0 && gain < UINT64_MAX / (GRID + 1), "grid arithmetic");
        for (int c = size; c <= GRID; c++)
            if (row[c - size] + gain > row[c])
                row[c] = row[c - size] + gain;
    }
}
static void visit(Search *s, int i, Rat space, Rat value) {
    if (mpq_cmp(value, s->best) > 0)
        mpq_set(s->best, value);
    if (i == s->n)
        return;
    if (++s->hits == 400)
        envelope(s);
    size_t start = cursor;
    for (; i < s->n; i++) {
        cursor = start;
        Choice a = s->a[i];
        if (mpq_cmp(plus(value, times(space, a.rate)), s->best) <= 0)
            break;
        if (s->upper) {
            int cell = (int)rounded(space, GRID, true) - 1;
            require(cell >= 0 && cell <= GRID, "grid capacity");
            uint64_t optimistic = s->upper[(size_t)i * (GRID + 1) + cell];
            Rat room = temp();
            mpq_set_ui(room, optimistic, profit_unit);
            mpq_canonicalize(room);
            if (mpq_cmp(plus(value, room), s->best) <= 0)
                break;
        }
        uint64_t n = rounded(quot(space, a.size), 1, true) - 1;
        if (!n)
            continue;
        Rat rem = minus(space, times(integer(n), a.size)),
            sum = plus(value, times(integer(n), a.gain));
        for (; n; n--) {
            visit(s, i + 1, rem, sum);
            mpq_add(rem, rem, a.size);
            mpq_sub(sum, sum, a.gain);
        }
    }
    cursor = start;
}
static Rat price(Menu *menu, Rat cap, Rat density, Rat achieved, Rat minimum_sand) {
    Rat base = times(cap, density);
    Rat best = integer(0);
    if (mpq_cmp(achieved, base) > 0)
        mpq_sub(best, achieved, base);
    cap = minus(cap, minimum_sand);
    Choice *options = calloc(menu->n + 1, sizeof(*options));
    require(options != NULL, "options");
    int n = 0;
    for (int i = 0; i < menu->n; i++) {
        Proxy p = menu->a[i];
        if (mpq_cmp(p.s, cap) >= 0)
            continue;
        Rat g = minus(p.h, times(density, p.s));
        if (mpq_sgn(g) > 0)
            options[n++] = (Choice){p.s, g, quot(g, p.s)};
    }
    qsort(options, n, sizeof(*options), bysize);
    int kept = 0;
    Rat highest = zero;
    for (int i = 0; i < n; i++)
        if (mpq_cmp(options[i].gain, highest) > 0) {
            highest = options[i].gain;
            options[kept++] = options[i];
        }
    qsort(options, kept, sizeof(*options), byrate);
    Search s = {options, kept, 0, best, NULL};
    visit(&s, 0, cap, zero);
    free(s.upper);
    free(options);
    return plus(base, best);
}
static Rat rowmax(Row row, bool alter) {
    Menu all = {0}, gap = {0};
    Rat density = build(row, &all, &gap, true, alter);
    Rat best = integer(0);
    for (int layer = sand_layers - 1; layer >= 0; layer--) {
        size_t checkpoint = cursor;
        Rat d = times(density, quot(minfill, sand_fill[layer])), limit = sand_lower[layer];
        mpq_set(best, price(&all, one, d, best, limit));
        if (mpq_cmp(limit, row.right) < 0)
            mpq_set(best, plus(one, price(&gap, row.right, d, minus(best, one), limit)));
        cursor = checkpoint;
    }
    return best;
}
typedef struct {
    char rule[40];
    int family, n, ids[MAXCLASS], copies[MAXCLASS];
} Term;
static Rat slack(Row r, Rat R, const Term *p) {
    if (!strcmp(p->rule, "pattern")) {
        Menu a = {0}, b = {0};
        int index = 0, layer = -1;
        bool gap = false;
        for (int family = 0; family < 2; family++) {
            for (int j = 0; j < sand_layers; j++) {
                if (family && mpq_cmp(sand_lower[j], r.right) >= 0)
                    continue;
                if (index++ == p->family) {
                    layer = j;
                    gap = family != 0;
                }
            }
        }
        require(layer >= 0, "LP family");
        Rat weight = gap ? one : zero, space = gap ? r.right : one;
        Rat density = times(build(r, &a, &b, false, false), quot(minfill, sand_fill[layer]));
        Menu *m = gap ? &b : &a;
        for (int i = 0; i < p->n; i++) {
            int found = 0;
            for (int j = 0; j < m->n; j++)
                if (m->a[j].code == p->ids[i]) {
                    found++;
                    Rat n = integer(p->copies[i]);
                    space = minus(space, times(n, m->a[j].s));
                    weight = plus(weight, times(n, m->a[j].h));
                }
            require(found == 1, "LP proxy");
        }
        require(mpq_cmp(space, sand_lower[layer]) > 0, "infeasible LP pattern");
        return minus(R, plus(weight, times(space, density)));
    }
    const char *rule = p->rule;
    if (!strcmp(rule, "wmax"))
        return minus(one, r.w);
    if (!strcmp(rule, "umax"))
        return minus(one, r.u);
    if (!strcmp(rule, "vmax"))
        return minus(one, r.v);
    int k = locate(r.left);
    if (!strcmp(rule, "uzero") || !strcmp(rule, "vzero")) {
        require(k > large, "LP domain");
        return minus(zero, rule[0] == 'u' ? r.u : r.v);
    }
    require(k <= large, "LP threshold domain");
    Rat d = findtype(k, 2)->mass, a = minus(one, d);
    if (!strcmp(rule, "order"))
        return minus(r.v, r.u);
    if (!strcmp(rule, "single"))
        return minus(plus(times(plus(one, d), r.u), times(a, r.w)), one);
    if (!strcmp(rule, "big"))
        return minus(plus(times(d, r.u), r.v), one);
    require(!strcmp(rule, "matched"), "LP rule");
    return minus(plus(times(a, r.v), times(d, plus(plus(r.u, r.u), minus(one, r.w)))), one);
}
static void lower(const char *file, Rat target) {
    FILE *f = get(file);
    char *s[3];
    require(records(f, s, 2), "LP header");
    int idx = rowof(number(s[0]));
    require(idx < nrow && !mpq_cmp(rows[idx].left, number(s[0])) &&
                !mpq_cmp(rows[idx].right, number(s[1])),
            "LP interval");
    Row base = rows[idx];
    if (getenv("VERIFY_NATURAL_LOWER"))
        require(!mpq_cmp(base.boost, one), "natural lower");
    Rat totals[5];
    for (int i = 0; i < 5; i++)
        totals[i] = integer(0);
    char line[65536];
    while (fgets(line, sizeof(line), f)) {
        char *m = strtok(line, " \n\t"), *label = strtok(NULL, " \n\t");
        require(m && label && strlen(label) < 40, "LP record");
        size_t save = cursor;
        Rat mass = number(m);
        require(mpq_sgn(mass) > 0, "LP multiplier");
        Term t = {0};
        strcpy(t.rule, label);
        if (!strcmp(label, "pattern")) {
            char *a = strtok(NULL, " \n\t"), *b = strtok(NULL, " \n\t");
            require(a && b, "LP family record");
            t.family = indexof(a);
            t.n = indexof(b);
            require(t.n >= 0 && t.n < MAXCLASS, "LP pattern length");
            for (int i = 0; i < t.n; i++) {
                a = strtok(NULL, " \n\t");
                b = strtok(NULL, " \n\t");
                require(a && b, "LP pattern length");
                t.ids[i] = indexof(a);
                t.copies[i] = indexof(b);
                require(t.copies[i] > 0, "LP multiplicity");
            }
        }
        require(!strtok(NULL, " \n\t"), "LP trailing token");
        for (int axis = 0; axis < 5; axis++) {
            size_t fresh = cursor;
            Row r = base;
            r.u = axis == 2 ? one : zero;
            r.v = axis == 3 ? one : zero;
            r.w = axis == 4 ? one : zero;
            Rat val = slack(r, axis == 1 ? one : zero, &t);
            mpq_add(totals[axis], totals[axis], times(mass, val));
            cursor = fresh;
        }
        cursor = save;
    }
    fclose(f);
    require(!mpq_cmp(minus(zero, totals[0]), target), "fixed-table LP objective mismatch");
    for (int i = 1; i < 5; i++)
        require(mpq_cmp(minus(totals[i], totals[0]), i == 1 ? one : zero) <= 0,
                "LP conic coefficient");
}
/* Reprice the archived fixed-factor anchor experiment on its original row. */
static void pilot(const char *path) {
    FILE *f = get(path);
    char *s[6];
    require(records(f, s, 6), "historical anchor record");
    Rat left = number(s[0]), right = number(s[1]), factor = number(s[3]);
    int j = indexof(s[2]);
    Rat old = number(s[4]), revised = number(s[5]);
    require(!records(f, s, 6), "historical anchor file");
    fclose(f);
    int id = rowof(left);
    require(id < nrow && !mpq_cmp(rows[id].left, left) && !mpq_cmp(rows[id].right, right) &&
                !anchor_on && sand_layers == 1 && j >= 2 && j <= large &&
                mpq_cmp(right, third) <= 0 && mpq_sgn(factor) > 0 && mpq_cmp(factor, one) <= 0,
            "historical anchor row");
    Row r = rows[id];
    Menu whole = {0}, gap = {0};
    Rat density = build(r, &whole, &gap, true, false);
    Rat h = edge[j - 1], g = minus(minus(one, right), h);
    require(mpq_cmp(edge[j], g) < 0 && mpq_cmp(g, h) < 0 &&
                mpq_cmp(minus(one, plus(h, h)), left) <= 0,
            "historical anchor eligibility");
    Rat before = rowmax(r, false);
    Rat d = findtype(j, 2)->mass, beta = times(factor, minus(one, r.w));
    Rat cheap = quot(minus(one, times(d, beta)), plus(one, d));
    bool found = false;
    for (int n = 0; n < whole.n; n++) {
        if (whole.a[n].code == j) {
            whole.a[n].h = cheap;
            found = true;
        }
    }
    require(found, "historical anchor class");
    addproxy(&whole, g, plus(cheap, beta), -4);
    Rat after = maxq(price(&whole, one, density, zero, zero),
                     plus(one, price(&gap, right, density, zero, zero)));
    require(!mpq_cmp(old, before) && !mpq_cmp(revised, after) && mpq_cmp(after, before) < 0,
            "historical anchor values");
    gmp_printf("%Qd %Qd %d %Qd %Qd\n", left, right, j, before, after);
}

int main(int argc, char **args) {
    bool local_case = argc == 8 && !strcmp(args[6], "--anchor");
    require(local_case || argc == 6 || (argc == 7 && !strcmp(args[6], "--alter-weight")),
            "bounds proportions duals target bands");
    zero = integer(0);
    one = integer(1);
    half = number("1/2");
    third = number("1/3");
    load(args);
    if (local_case) {
        pilot(args[7]);
        return 0;
    }
    if (getenv("CLAIM_C"))
        require(constants == indexof(getenv("CLAIM_C")), "additive mismatch");
    Rat target = number(args[4]), best = integer(0);
    if (getenv("VERIFY_LOWER"))
        lower(getenv("VERIFY_LOWER"), target);
    if (getenv("VERIFY_FIRST")) {
        FILE *f = get(getenv("VERIFY_FIRST"));
        char *h[2];
        require(records(f, h, 2), "initial hint");
        int i = rowof(number(h[0]));
        require(i < nrow && !mpq_cmp(rows[i].left, number(h[0])) &&
                    !mpq_cmp(rows[i].right, number(h[1])),
                "initial hint");
        fclose(f);
        size_t save = cursor;
        require(mpq_cmp(rowmax(rows[i], argc == 7), target) <= 0, "knapsack exceeds target");
        cursor = save;
    }
    const char *path = getenv("VERIFY_TRACE");
    FILE *trace = path ? fopen(path, "w") : NULL;
    require(!path || trace, "output");
    int worst = 0;
    for (int i = 0; i < nrow; i++) {
        size_t save = cursor;
        Rat r = rowmax(rows[i], argc == 7);
        require(mpq_cmp(r, target) <= 0, "knapsack exceeds target");
        if (mpq_cmp(r, best) >= 0) {
            mpq_set(best, r);
            worst = i;
        }
        if (trace)
            gmp_fprintf(trace, "%Qd %Qd %Qd\n", rows[i].left, rows[i].right, r);
        cursor = save;
    }
    if (trace)
        fclose(trace);
    gmp_printf("scenarios %d maximum %Qd %Qd %Qd\nadditive constant %d\n", nrow, best,
               rows[worst].left, rows[worst].right, constants);
    return 0;
}
