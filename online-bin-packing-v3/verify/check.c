/* Independent exact AH verifier. Compile as C11 with libgmp.
 * Fill a bin one item at a time in nonincreasing surplus-density order.
 * Each recursion level fixes the next item and permits further copies.
 */
#include <stdio.h>
#include <errno.h>
#include <gmp.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <stdint.h>

#define LIMIT 2048
#define TYPES 256
#define NEED(p, msg)                                                                               \
    do {                                                                                           \
        if (!(p)) {                                                                                \
            fprintf(stderr, "reject: %s\n", msg);                                                  \
            exit(1);                                                                               \
        }                                                                                          \
    } while (0)
typedef mpq_ptr Q;
static mpq_t *blocks[1024];
static size_t used, initialized;
static Q fresh(void) {
    size_t n = used++, block = n / 1024;
    NEED(block < 1024, "arithmetic workspace");
    if (!blocks[block])
        blocks[block] = calloc(1024, sizeof(mpq_t));
    Q q = blocks[block][n % 1024];
    if (n >= initialized) {
        mpq_init(q);
        initialized++;
    }
    return q;
}
static Q num(long n) {
    Q q = fresh();
    mpq_set_si(q, n, 1);
    return q;
}
static Q parse(const char *s) {
    Q q = fresh();
    NEED(!mpq_set_str(q, s, 10) && mpz_sgn(mpq_denref(q)) > 0, "rational");
    mpq_canonicalize(q);
    return q;
}
static Q add(Q a, Q b) {
    Q q = fresh();
    mpq_add(q, a, b);
    return q;
}
static Q sub(Q a, Q b) {
    Q q = fresh();
    mpq_sub(q, a, b);
    return q;
}
static Q mul(Q a, Q b) {
    Q q = fresh();
    mpq_mul(q, a, b);
    return q;
}
static Q divide(Q a, Q b) {
    Q q = fresh();
    NEED(mpq_sgn(b), "zero divisor");
    mpq_div(q, a, b);
    return q;
}
static int cmp(Q a, Q b) { return mpq_cmp(a, b); }
static Q zero, one, half, third, reserve[TYPES];
static Q edge[LIMIT], share[LIMIT][TYPES], band[LIMIT], cuts[2 * LIMIT];
static int E, L, bands, countcuts;
static bool explicit_reserves, hybrid_uniform;
static Q minload, layerfloor[LIMIT], layerfill[LIMIT];
static int layers;
static FILE *input(const char *path) {
    FILE *f = fopen(path, "r");
    NEED(f, "input file");
    return f;
}
static void include(Q v) {
    if (cmp(v, half) > 0)
        v = sub(one, v);
    int i = 0;
    while (i < countcuts && cmp(cuts[i], v) < 0)
        i++;
    if (i < countcuts && !cmp(cuts[i], v))
        return;
    NEED(countcuts < 2 * LIMIT, "too many cuts");
    memmove(cuts + i + 1, cuts + i, (countcuts - i) * sizeof(Q));
    cuts[i] = v;
    countcuts++;
}
static Q factor_left[2*LIMIT], factor_right[2*LIMIT], tiny_factor[2*LIMIT];
static int nfactor;
static bool factor_seen[2*LIMIT];
static Q weight_factor(Q x, Q y) {
    int left=0, right=nfactor;
    while (left<right) {
        int mid=(left+right)/2;
        if (cmp(factor_left[mid],x)<0) left=mid+1; else right=mid;
    }
    if (left==nfactor || cmp(factor_left[left],x)) return one;
    NEED(!cmp(factor_right[left],y), "tiny coefficient interval");
    factor_seen[left]=true;
    return tiny_factor[left];
}
static void read_factors(const char *bounds) {
    char *path=calloc(strlen(bounds)+sizeof("tiny-weights"),1);
    NEED(path,"tiny coefficient path");
    strcpy(path,bounds);
    char *end=strrchr(path,'/');
    strcpy(end ? end+1 : path,"tiny-weights");
    FILE *f=fopen(path,"r");
    free(path);
    if (!f) { NEED(errno==ENOENT,"tiny coefficient file open"); return; }
    char a[2048],b[2048],c[2048];
    int rc;
    while ((rc=fscanf(f,"%2047s %2047s %2047s",a,b,c))==3) {
        int i=nfactor++;
        NEED(i<2*LIMIT,"tiny coefficient count");
        factor_left[i]=parse(a); factor_right[i]=parse(b); tiny_factor[i]=parse(c);
        NEED(cmp(factor_left[i],factor_right[i])<0 && cmp(tiny_factor[i],one)>=0 &&
             (!i || cmp(factor_right[i-1],factor_left[i])<=0),"tiny coefficient order or range");
    }
    NEED(rc==EOF,"tiny coefficient syntax");
    fclose(f);
}
static void readmodel(char **args) {
    char buf[2048];
    int j, i, rc;
    size_t n = strlen(args[1]) + sizeof("reserves");
    char *path = calloc(n, 1);
    NEED(path, "reserve path");
    strcpy(path, args[1]);
    char *slash = strrchr(path, '/');
    strcpy(slash ? slash + 1 : path, "reserves");
    FILE *f = fopen(path, "r");
    free(path);
    if (f) {
        explicit_reserves = true;
        memset(reserve, 0, sizeof(reserve));
        int count = 0;
        while ((rc = fscanf(f, "%d %2047s", &i, buf)) == 2) {
            NEED(i == ++count && i < TYPES, "reserve index");
            reserve[i] = parse(buf);
            NEED(mpq_sgn(reserve[i]) > 0 && cmp(reserve[i], one) <= 0, "reserve range");
        }
        NEED(rc == EOF && count, "reserve syntax");
        fclose(f);
    } else NEED(errno == ENOENT, "reserve table open");
    f = input(args[1]);
    while ((rc = fscanf(f, "%d %2047s", &j, buf)) == 2) {
        NEED(j == E && E < LIMIT - 1, "boundary index");
        edge[E] = parse(buf);
        if (E)
            NEED(cmp(edge[E - 1], edge[E]) > 0, "boundary order");
        if (!cmp(edge[E], third))
            L = E;
        include(edge[E++]);
    }
    NEED(rc == EOF && E >= 4 && L > 1 && !cmp(edge[0], one) && !cmp(edge[1], half) &&
             mpq_sgn(edge[E - 1]) > 0,
         "class taxonomy");
    fclose(f);
    f = input(args[2]);
    while ((rc = fscanf(f, "%d %d %2047s", &j, &i, buf)) == 3) {
        NEED(j >= 2 && j <= E && i >= 1 && i < TYPES && !share[j][i], "type index");
        NEED(j < E || reserve[i], "tiny type");
        NEED(j > L || i <= 2, "large type");
        Q a = share[j][i] = parse(buf), vol = j == E ? reserve[i] : mul(num(i), edge[j - 1]);
        NEED(mpq_sgn(a) > 0 && cmp(vol, one) <= 0, "container or share");
        include(vol);
    }
    NEED(rc == EOF, "share syntax");
    fclose(f);
    for (j = 2; j <= E; j++) {
        Q sum = num(0);
        for (i = 1; i < TYPES; i++)
            if (share[j][i])
                mpq_add(sum, sum, share[j][i]);
        NEED(!cmp(sum, one), "reserve balance");
        if (j <= L)
            NEED(share[j][2], "large pair missing");
    }

    if (strcmp(args[5], "-")) {
        size_t bytes = strlen(args[5]) + sizeof("closure");
        char *modepath = calloc(bytes, 1);
        NEED(modepath, "closure path");
        strcpy(modepath, args[5]);
        char *lastslash = strrchr(modepath, '/');
        strcpy(lastslash ? lastslash + 1 : modepath, "closure");
        FILE *mode = fopen(modepath, "r");
        free(modepath);
        if (mode) {
            NEED(fscanf(mode, "%2047s", buf) == 1 && !strcmp(buf, "hybrid-uniform")
                 && fscanf(mode, "%2047s", buf) == EOF, "tiny closure mode");
            fclose(mode);
            hybrid_uniform = true;
        } else NEED(errno == ENOENT, "closure file open");
        f = input(args[5]);
        while (fscanf(f, "%2047s", buf) == 1) {
            Q v = parse(buf);
            NEED(bands < LIMIT - 1 && mpq_sgn(v) > 0 && cmp(v, edge[E - 1]) < 0 &&
                     (!bands || cmp(v, band[bands - 1]) > 0),
                 "band order");
            band[bands++] = v;
        }
        fclose(f);
    }
    band[bands++] = edge[E - 1];
    Q cutoff = parse("1/100");
    minload = num(1);
    for (i = 0; i < bands; i++) {
        size_t rowmark = used;
        Q volume = num(0);
        for (int t = 1; t < TYPES; t++) {
            if (!share[E][t]) continue;
            Q fill = sub(reserve[t], band[i]);
            if (i && (hybrid_uniform || cmp(band[i], cutoff) > 0)) {
                Q ratio = divide(reserve[t], band[i]);
                mpz_t count;
                mpz_init(count);
                mpz_fdiv_q(count, mpq_numref(ratio), mpq_denref(ratio));
                Q n = fresh();
                mpq_set_z(n, count);
                mpz_clear(count);
                NEED(cmp(mul(n, band[i]), reserve[t]) <= 0, "overfull band");
                Q by_count = mul(n, band[i - 1]);
                if (!hybrid_uniform || cmp(by_count, fill) > 0) fill = by_count;
            }
            NEED(mpq_sgn(fill) > 0 && cmp(fill, reserve[t]) <= 0, "invalid tiny fill");
            volume = add(volume, mul(fill, share[E][t]));
        }
        if (hybrid_uniform) {
            if (cmp(volume, minload) < 0) mpq_set(minload, volume);
            used = rowmark;
            continue;
        }
        if (!i || cmp(band[i], cutoff) <= 0 || !cmp(band[i - 1], cutoff)) {
            layerfloor[layers] = i ? band[i - 1] : zero;
            layerfill[layers++] = volume;
        } else if (cmp(volume, layerfill[layers - 1]) < 0)
            layerfill[layers - 1] = volume;
        if (cmp(volume, minload) < 0)
            mpq_set(minload, volume);
    }
    if (hybrid_uniform) {
        layers = 1;
        layerfloor[0] = zero;
        layerfill[0] = minload;
    }
}
typedef struct {
    Q s, w, rate;
} Item;
typedef struct {
    Item data[LIMIT + 2];
    int n;
} Family;
static void push(Family *f, Q size, Q weight) { f->data[f->n++] = (Item){size, weight, NULL}; }
static int byrate(const void *a, const void *b) {
    return cmp(((const Item *)b)->rate, ((const Item *)a)->rate);
}
/* For difficult residual problems bound all suffixes on a coarser
 * lattice. Rounding sizes down and gains up only enlarges this knapsack. */
enum { GRID = 12000, GAIN_SCALE = 1000000000 };
typedef struct {
    unsigned long calls;
    int width;
    int size[LIMIT + 2];
    uint64_t *upper;
    bool disabled;
} Relaxation;

static unsigned long scaled(Q q, unsigned scale, bool ceiling) {
    mpz_t n;
    mpz_init(n);
    mpz_mul_ui(n, mpq_numref(q), scale);
    if (ceiling) mpz_cdiv_q(n, n, mpq_denref(q));
    else mpz_fdiv_q(n, n, mpq_denref(q));
    NEED(mpz_fits_ulong_p(n), "scaled integer range");
    unsigned long result = mpz_get_ui(n);
    mpz_clear(n);
    return result;
}
static void make_relaxation(const Family *f, Relaxation *r) {
    for (int j = 0; j < f->n; ++j) {
        if (!r->size[j]) {
            r->disabled = true;
            return;
        }
    }
    size_t stride = (size_t)r->width + 1;
    r->upper = calloc((size_t)(f->n + 1) * stride, sizeof(*r->upper));
    NEED(r->upper, "relaxation allocation");
    for (int j = f->n - 1; j >= 0; --j) {
        uint64_t *here = r->upper + j * stride;
        memcpy(here, here + stride, stride * sizeof(*here));
        int sj = r->size[j];
        uint64_t gain = scaled(f->data[j].w, GAIN_SCALE, true);
        for (int t = sj; t <= r->width; ++t) {
            uint64_t extra = here[t-sj] + gain;
            if (extra > here[t]) here[t] = extra;
        }
    }
}
static void extend(const Family *f, int first, Q freecap, Q value, Q best,
                   Relaxation *r, int room) {
    if (cmp(value, best) > 0)
        mpq_set(best, value);
    if (++r->calls == 1024 && !r->disabled) make_relaxation(f, r);
    for (int j = first; j < f->n; j++) {
        size_t mark = used;
        Item e = f->data[j];
        if (cmp(add(value, mul(e.rate, freecap)), best) <= 0) {
            used = mark;
            break;
        }
        if (r->upper) {
            uint64_t q = r->upper[j * (size_t)(r->width + 1) + room];
            Q upper = fresh();
            mpz_import(mpq_numref(upper), 1, 1, sizeof(q), 0, 0, &q);
            mpz_set_ui(mpq_denref(upper), GAIN_SCALE);
            mpq_canonicalize(upper);
            if (cmp(add(value, upper), best) <= 0) {
                used = mark;
                break;
            }
        }
        if (cmp(e.s, freecap) < 0) {
            NEED(room >= r->size[j], "projected capacity");
            extend(f, j, sub(freecap, e.s), add(value, e.w), best, r, room-r->size[j]);
        }
        used = mark;
    }
}
static Q price(Family input, Q capacity, Q density, Q minimum, Q incumbent) {
    Family *f = &input;
    int kept = 0;
    for (int i = 0; i < f->n; i++) {
        Item e = f->data[i];
        e.w = sub(e.w, mul(e.s, density));
        if (mpq_sgn(e.w) <= 0 || cmp(e.s, capacity) >= 0)
            continue;
        e.rate = divide(e.w, e.s);
        f->data[kept++] = e;
    }
    qsort(f->data, kept, sizeof(Item), byrate);
    f->n = 0;
    for (int i = 0; i < kept; i++) {
        Item e = f->data[i];
        bool useful = true;
        for (int j = 0; j < f->n; j++) {
            Item better = f->data[j];
            if (cmp(better.s, e.s) <= 0 && cmp(better.w, e.w) >= 0) {
                useful = false;
                break;
            }
        }
        if (useful)
            f->data[f->n++] = e;
    }
    Q best = sub(incumbent, mul(capacity, density));
    if (mpq_sgn(best) < 0)
        mpq_set(best, zero);
    Q freecap = sub(capacity, minimum);
    Relaxation relaxed = {0};
    /* An integer projected load is strictly below GRID times freecap. */
    relaxed.width = (int)scaled(freecap, GRID, true) - 1;
    for (int i = 0; i < f->n; ++i) relaxed.size[i] = (int)scaled(f->data[i].s, GRID, false);
    extend(f, 0, freecap, zero, best, &relaxed, relaxed.width);
    free(relaxed.upper);
    return add(best, mul(capacity, density));
}
/* A row subdivision can leave the whole-bin knapsack identical. Compare
 * all exact data before reusing its value. The gap capacity is recomputed. */
static int cached_n = -1;
static mpq_t previous_size[LIMIT + 2], previous_weight[LIMIT + 2], previous_density, previous_peak;
static int cache_initialized;

static Q whole_price(Family f, Q density) {
    bool same = f.n == cached_n && !cmp(density, previous_density);
    for (int j = 0; same && j < f.n; ++j)
        same = !cmp(f.data[j].s, previous_size[j]) && !cmp(f.data[j].w, previous_weight[j]);
    if (!same) {
        if (!cache_initialized) {
            mpq_inits(previous_density, previous_peak, NULL);
            cache_initialized = 1;
        }
        static int allocated;
        for (int j = 0; j < f.n; ++j) {
            if (j >= allocated) mpq_inits(previous_size[j], previous_weight[j], NULL);
            mpq_set(previous_size[j], f.data[j].s);
            mpq_set(previous_weight[j], f.data[j].w);
        }
        if (f.n > allocated) allocated = f.n;
        cached_n = f.n;
        mpq_set(previous_density, density);
        mpq_set(previous_peak, price(f, one, density, zero, zero));
    }
    return previous_peak;
}
static int anchor_class;
static Q anchor_share;
static int check_duals(Q x, Q u, Q v, Q w) {
    NEED(mpq_sgn(u) >= 0 && cmp(u, v) <= 0 && cmp(v, one) <= 0 && mpq_sgn(w) >= 0 &&
             cmp(w, one) <= 0,
         "dual range");
    int k = 2;
    while (k < E && cmp(x, edge[k]) < 0)
        k++;
    if (k <= L) {
        Q a = share[k][1] ? share[k][1] : zero, b = share[k][2];
        NEED(cmp(add(mul(u, add(one, b)), mul(w, a)), one) >= 0, "regular singleton");
        NEED(cmp(add(v, mul(u, b)), one) >= 0, "convenient pair");
        NEED(cmp(add(mul(a, v), mul(b, add(add(u, u), sub(one, w)))), one) >= 0, "matched pair");
    } else
        NEED(!mpq_sgn(u) && !mpq_sgn(v), "ordinary duals");
    return k;
}
static Q scenario(Q x, Q y, Q u, Q v, Q w, bool corrupt) {
    int k = check_duals(x,u,v,w);
    Family whole = {0}, gap = {0};
    Q rho = NULL;
    push(&whole, half, corrupt ? num(2) : w);
    for (int j = 2; j <= E; j++) {
        if (k == j && k <= L) {
            push(&gap, edge[k], u);
            if (cmp(x, edge[k]) > 0)
                push(&whole, edge[k], u);
            push(&whole, x, v);
            continue;
        }
        if (anchor_class && j == anchor_class) {
            Q upper = edge[j-1], split = sub(sub(one, upper), y), d = share[j][2];
            NEED(j <= L && cmp(y, third) <= 0 && cmp(split, edge[j]) > 0 &&
                 cmp(split, upper) < 0 && cmp(add(add(upper,upper),x), one) >= 0,
                 "actual-size split interval");
            Q surcharge = mul(sub(one,w), anchor_share);
            Q low = divide(sub(one, mul(surcharge, d)), add(one,d));
            push(&whole, edge[j], low);
            push(&whole, split, add(low,surcharge));
            continue;
        }
        Q cost = num(0), capacity = num(0);
        for (int t = 1; t < TYPES; t++)
            if (share[j][t]) {
                Q vol = j == E ? reserve[t] : mul(num(t), edge[j - 1]);
                Q credit = one;
                if (cmp(vol, half) > 0 && cmp(sub(one, vol), x) > 0)
                    credit = w;
                if (cmp(vol, half) <= 0 && cmp(vol, x) <= 0)
                    credit = sub(one, w);
                cost = add(cost, mul(credit, share[j][t]));
                capacity = add(capacity, mul(num(t), share[j][t]));
            }
        if (j == E)
            rho = divide(cost, minload);
        else {
            Q weight = divide(cost, capacity);
            push(&whole, edge[j], weight);
            if (j >= k)
                push(&gap, edge[j], weight);
        }
    }
    NEED(rho && mpq_sgn(rho) >= 0 && cmp(rho, num(2)) <= 0, "tiny density");
    rho=mul(rho,weight_factor(x,y));
    Q best = num(0), prefix = num(1);
    for (int group = 0; group < layers; group++) {
        if (cmp(layerfill[group], prefix) < 0)
            mpq_set(prefix, layerfill[group]);
        Q density = divide(mul(rho, minload), prefix);
        Q v1 = layers == 1 ? whole_price(whole, density) : price(whole, one, density, layerfloor[group], best);
        if (cmp(v1, best) > 0)
            mpq_set(best, v1);
        if (cmp(layerfloor[group], y) < 0) {
            Q v2 = add(one, price(gap, y, density, layerfloor[group], sub(best, one)));
            if (cmp(v2, best) > 0)
                mpq_set(best, v2);
        }
    }
    return best;
}
/* A direct sum of ordinary-class deficits plus the worst special class. */
static void print_additive_bound(void) {
    Q special = num(0);
    long ordinary = 0;
    for (int t = 1; t < TYPES; t++) if (share[E][t]) ordinary += 3 * bands;
    for (int j = 2; j < E; j++) {
        if (j <= L) {
            ordinary += 6;
            Q extra = num(3);
            if (share[j][1]) {
                Q lambda = add(num(5), divide(mul(num(5), share[j][1]), share[j][2]));
                extra = add(num(8), add(mul(num(2), lambda), divide(lambda, share[j][1])));
            }
            if (cmp(extra, special) > 0)
                mpq_set(special, extra);
        } else {
            long largest = 0, types = 0;
            for (int i = 1; i < TYPES; i++)
                if (share[j][i]) {
                    largest = i;
                    types++;
                }
            ordinary += (1 + largest) * types;
        }
    }
    mpz_t bound;
    mpz_init(bound);
    mpz_cdiv_q(bound, mpq_numref(special), mpq_denref(special));
    if (explicit_reserves) mpz_set_ui(bound, 14);
    mpz_add_ui(bound, bound, ordinary);
    gmp_printf("additive constant %Zd\n", bound);
    mpz_clear(bound);
}

/* Check an LP lower bound by evaluating each asserted affine constraint at
 * zero and the four unit vectors. Multipliers are read as rationals. */
typedef struct {
    char rule[32];
    int family, entries, id[64], count[64];
} LowerTerm;

static Q slack(const LowerTerm *t, Q x, Q y, int k, int axis) {
    Q R = axis == 0 ? one : zero, u = axis == 1 ? one : zero, v = axis == 2 ? one : zero,
      w = axis == 3 ? one : zero;
    if (!strcmp(t->rule, "umax"))
        return sub(one, u);
    if (!strcmp(t->rule, "vmax"))
        return sub(one, v);
    if (!strcmp(t->rule, "wmax"))
        return sub(one, w);
    if (!strcmp(t->rule, "uzero") || !strcmp(t->rule, "vzero")) {
        NEED(k > L, "wrong threshold-domain constraint");
        return sub(zero, t->rule[0] == 'u' ? u : v);
    }
    if (strcmp(t->rule, "pattern")) {
        NEED(k <= L, "threshold constraint in ordinary scenario");
        Q a = share[k][1] ? share[k][1] : zero, d = share[k][2];
        if (!strcmp(t->rule, "order"))
            return sub(v, u);
        if (!strcmp(t->rule, "single"))
            return sub(add(mul(u, add(one, d)), mul(w, a)), one);
        if (!strcmp(t->rule, "big"))
            return sub(add(mul(d, u), v), one);
        if (!strcmp(t->rule, "matched"))
            return sub(add(mul(a, v), mul(d, add(add(u, u), sub(one, w)))), one);
        NEED(false, "unknown LP rule");
    }
    int group = t->family;
    bool gap = group >= layers;
    if (gap)
        group -= layers;
    NEED(group >= 0 && group < layers, "invalid pricing family");
    Q cap = gap ? y : one, remaining = cap;
    Q cost = gap ? one : zero;
    for (int pos = 0; pos <= t->entries; pos++) {
        int j = pos == t->entries ? E : t->id[pos];
        Q size = NULL, weight = NULL;
        if (j == -1) {
            NEED(!gap, "huge proxy in gap");
            size = half;
            weight = w;
        } else if (j == -2) {
            NEED(k <= L && (gap || cmp(x, edge[k]) > 0), "invalid low proxy");
            size = edge[k];
            weight = u;
        } else if (j == -3) {
            NEED(k <= L && !gap, "invalid high proxy");
            size = x;
            weight = v;
        } else {
            NEED(j >= 2 && j <= E && !(k == j && k <= L) && (!gap || j >= k),
                 "invalid ordinary proxy");
            NEED((j == E) == (pos == t->entries), "invalid tiny proxy");
            Q total = num(0), planned = num(0);
            for (int i = 1; i < TYPES; i++)
                if (share[j][i]) {
                    Q vol = j == E ? reserve[i] : mul(num(i), edge[j - 1]);
                    Q charge = cmp(vol, half) > 0 ? (cmp(vol, sub(one, x)) >= 0 ? one : w)
                                                  : (cmp(vol, x) <= 0 ? sub(one, w) : one);
                    total = add(total, mul(share[j][i], charge));
                    planned = add(planned, mul(share[j][i], num(i)));
                }
            if (j == E) {
                Q guaranteed = layerfill[0];
                for (int i = 1; i <= group; i++)
                    if (cmp(layerfill[i], guaranteed) < 0)
                        guaranteed = layerfill[i];
                NEED(cmp(remaining, layerfloor[group]) > 0, "infeasible LP pattern");
                cost = add(cost, mul(remaining, mul(weight_factor(x,y),divide(total, guaranteed))));
                break;
            }
            size = edge[j];
            weight = divide(total, planned);
        }
        Q n = num(t->count[pos]);
        remaining = sub(remaining, mul(size, n));
        cost = add(cost, mul(weight, n));
    }
    return sub(R, cost);
}
static void verify_lower(const char *path, const char *duals, Q target) {
    FILE *f = input(path);
    char a[2048], b[2048], other[2048];
    int rc;
    NEED(fscanf(f, "%2047s %2047s", a, b) == 2, "LP header");
    Q x = parse(a), y = parse(b);
    if (getenv("VERIFY_NATURAL_LOWER"))
        NEED(!cmp(weight_factor(x,y),one), "lower witness uses increased tiny weight");
    FILE *rows = input(duals);
    bool exists = false;
    while (fscanf(rows, "%2047s %2047s %2047s %2047s %2047s", a, b, other, other, other) == 5) {
        if (!cmp(parse(a), x) && !cmp(parse(b), y)) {
            exists = true;
            break;
        }
    }
    fclose(rows);
    NEED(exists, "LP scenario outside certificate");
    int k = 2;
    while (k < E && cmp(x, edge[k]) < 0)
        k++;
    Q constant = num(0), coeffs[] = {num(0), num(0), num(0), num(0)};
    LowerTerm t;
    while ((rc = fscanf(f, "%2047s %31s", a, t.rule)) == 2) {
        size_t mark = used;
        Q mass = parse(a);
        NEED(mpq_sgn(mass) > 0, "LP multiplier");
        if (!strcmp(t.rule, "pattern")) {
            NEED(fscanf(f, "%d %d", &t.family, &t.entries) == 2 && t.entries >= 0 &&
                     t.entries <= 64,
                 "LP pattern header");
            for (int i = 0; i < t.entries; i++)
                NEED(fscanf(f, "%d %d", &t.id[i], &t.count[i]) == 2 && t.count[i] > 0,
                     "LP multiplicity");
        }
        Q origin = slack(&t, x, y, k, -1);
        mpq_add(constant, constant, mul(mass, origin));
        for (int i = 0; i < 4; i++)
            mpq_add(coeffs[i], coeffs[i], mul(mass, sub(slack(&t, x, y, k, i), origin)));
        used = mark;
    }
    NEED(rc == EOF && !cmp(sub(zero, constant), target), "fixed-table LP objective mismatch");
    for (int j = 0; j < 4; j++)
        NEED(cmp(coeffs[j], j ? zero : one) <= 0, "LP conic combination");
    fclose(f);
    gmp_printf("fixed-table LP lower bound %Qd\n", target);
}

static void verify_anchor(const char *file, const char *duals) {
    char a[2048], b[2048], c[2048], d[2048], e[2048];
    int j;
    FILE *casefile = input(file);
    NEED(fscanf(casefile, "%2047s %2047s %d %2047s %2047s %2047s", a,b,&j,c,d,e)==6,
         "actual-size case record");
    Q x=parse(a), y=parse(b), factor=parse(c), before=parse(d), after=parse(e);
    NEED(fscanf(casefile,"%2047s",a)==EOF && j>=2 && j<=L && mpq_sgn(factor)>0 &&
         cmp(factor,one)<=0 && cmp(after,before)<0 && layers==1, "actual-size case parameters");
    fclose(casefile);
    FILE *table = input(duals);
    int hits = 0;
    while (fscanf(table,"%2047s %2047s %2047s %2047s %2047s",a,b,c,d,e)==5) {
        if (cmp(parse(a),x) || cmp(parse(b),y)) continue;
        Q u=parse(c), v=parse(d), w=parse(e);
        NEED(!cmp(scenario(x,y,u,v,w,false),before), "endpoint maximum");
        anchor_class=j;
        anchor_share=factor;
        NEED(!cmp(scenario(x,y,u,v,w,false),after), "actual-size maximum");
        anchor_class=0;
        hits++;
    }
    fclose(table);
    NEED(hits==1, "actual-size scenario coverage");
    gmp_printf("%Qd %Qd %d %Qd %Qd\n",x,y,j,before,after);
}

int main(int argc, char **argv) {
    NEED(argc == 6 || (argc == 8 && !strcmp(argv[6], "--anchor")) || (argc == 7 && !strcmp(argv[6], "--alter-weight")),
         "bounds shares duals rational_target bands_or_dash [--alter-weight]");
    zero = num(0);
    one = num(1);
    half = parse("1/2");
    third = parse("1/3");
    reserve[1] = parse("17/60");
    reserve[2] = one;
    readmodel(argv);
    read_factors(argv[1]);
    if (argc == 8) { verify_anchor(argv[7], argv[3]); return 0; }
    Q target = parse(argv[4]), worst = num(0), last = num(0);
    if (getenv("VERIFY_LOWER"))
        verify_lower(getenv("VERIFY_LOWER"), argv[3], target);
    const char *tracepath = getenv("VERIFY_TRACE");
    FILE *trace = tracepath ? fopen(tracepath, "w") : NULL;
    NEED(!tracepath || trace, "trace file");
    FILE *f = input(argv[3]);
    int lines = 0, next = 1, rc;
    char a[2048], b[2048], c[2048], d[2048], e[2048];
    Q preferred_x = NULL, preferred_y = NULL;
    if (getenv("VERIFY_FIRST")) {
        FILE *hint = input(getenv("VERIFY_FIRST"));
        NEED(fscanf(hint,"%2047s %2047s",a,b)==2, "initial row hint");
        preferred_x=parse(a); preferred_y=parse(b);
        fclose(hint);
    }
    int found = 0;
    while ((rc=fscanf(f,"%2047s %2047s %2047s %2047s %2047s",a,b,c,d,e))==5) {
        size_t mark=used;
        Q x=parse(a), y=parse(b), u=parse(c), v=parse(d), w=parse(e);
        NEED(!cmp(x,last) && cmp(x,y)<0 && next<countcuts && cmp(y,cuts[next])<=0,
             "scenario coverage");
        if (!cmp(y,cuts[next])) next++;
        check_duals(x,u,v,w);
        if (preferred_x && !cmp(x,preferred_x) && !cmp(y,preferred_y)) {
            NEED(cmp(scenario(x,y,u,v,w,argc==7),target)<=0, "knapsack exceeds target");
            found++;
        }
        mpq_set(last,y);
        used=mark;
    }
    NEED(rc==EOF && next==countcuts && !cmp(last,half), "incomplete scenarios");
    NEED(!preferred_x || found==1, "initial row coverage");
    rewind(f);
    next=1;
    mpq_set(last,zero);
    while ((rc = fscanf(f, "%2047s %2047s %2047s %2047s %2047s", a, b, c, d, e)) == 5) {
        size_t mark = used;
        Q x = parse(a), y = parse(b);
        NEED(!cmp(x, last) && cmp(x, y) < 0 && next < countcuts && cmp(y, cuts[next]) <= 0,
             "scenario coverage");
        if (!cmp(y, cuts[next]))
            next++;
        Q bound = scenario(x, y, parse(c), parse(d), parse(e), argc == 7);
        if (trace)
            gmp_fprintf(trace, "%Qd %Qd %Qd\n", x, y, bound);
        if (cmp(bound, worst) > 0)
            mpq_set(worst, bound);
        NEED(cmp(bound, target) <= 0, "knapsack exceeds target");
        mpq_set(last, y);
        used = mark;
        lines++;
    }
    NEED(rc == EOF && next == countcuts && !cmp(last, half), "incomplete scenarios");
    fclose(f);
    if (trace)
        fclose(trace);
    gmp_printf("%d scenarios; exact maximum %Qd\n", lines, worst);
    for (int i=0;i<nfactor;i++) NEED(factor_seen[i], "tiny coefficient interval");
    print_additive_bound();
    return 0;
}
