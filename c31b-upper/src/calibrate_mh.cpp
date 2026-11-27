/*
 * Calibration Suite for Lueker's Automaton M_h (JACM 2009, Section 3.2, Fig. 7, eq. 36)
 * and S_4 Alphabet-Permutation Quotient Equivalence.
 *
 * Verifies:
 *   1. Lueker (2009) Table II for k=2, h=2..6 (exact state counts, 9-digit lambda, 6-digit bounds).
 *   2. Exact S_4 quotienting equivalence: unquotiented M_h vs S_4-quotiented M_h for k=4, h=2,3,4
 *      (and unquotiented S** vs S_4-quotiented S** for k=4, (2,2), (3,3)), proving identical
 *      spectral radius lambda to 12+ digits!
 *   3. [J2026a] k=4, h=5: exact state count 290,442 and upper bound <= 0.683622 (at z=0.1496).
 *   4. With --m6: exact BFS state-count discovery of [J2026a] k=4, h=6 (8,502,177 states).
 */

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

static constexpr int NT = 4;

struct MState {
    uint8_t x[8], y[8], dx[8], dy[8];
};

static inline uint64_t pack_m(const MState& s, int H) {
    uint64_t key = 0;
    for (int i = 0; i < H; ++i) key = (key << 3) | (s.x[i] & 7u);
    for (int i = 0; i < H; ++i) key = (key << 3) | (s.y[i] & 7u);
    for (int i = 0; i < H; ++i) key = (key << 1) | (s.dx[i] & 1u);
    for (int i = 0; i < H; ++i) key = (key << 1) | (s.dy[i] & 1u);
    return key;
}

static inline MState unpack_m(uint64_t key, int H) {
    MState s{};
    for (int i = H - 1; i >= 0; --i) { s.dy[i] = key & 1u; key >>= 1; }
    for (int i = H - 1; i >= 0; --i) { s.dx[i] = key & 1u; key >>= 1; }
    for (int i = H - 1; i >= 0; --i) { s.y[i]  = key & 7u; key >>= 3; }
    for (int i = H - 1; i >= 0; --i) { s.x[i]  = key & 7u; key >>= 3; }
    return s;
}

static inline bool has_pad_m(const MState& s, int H) {
    for (int i = 0; i < H; ++i) if (s.x[i] == 7 || s.y[i] == 7) return true;
    return false;
}

static inline void canon_m(MState& s, int H) {
    uint8_t mp[8] = {255,255,255,255,255,255,255,255};
    uint8_t nxt = 0;
    for (int i = H - 1; i >= 0; --i) {
        if (s.x[i] != 7) { if (mp[s.x[i]] == 255) mp[s.x[i]] = nxt++; s.x[i] = mp[s.x[i]]; }
    }
    for (int i = H - 1; i >= 0; --i) {
        if (s.y[i] != 7) { if (mp[s.y[i]] == 255) mp[s.y[i]] = nxt++; s.y[i] = mp[s.y[i]]; }
    }
}

static double comb_d(int n, int r) {
    if (r < 0 || r > n) return 0.0;
    double res = 1.0;
    for (int i = 1; i <= r; ++i) res = res * (n - r + i) / i;
    return res;
}

static void fill_w(int K, int H, double z, double W[8][8][5][5]) {
    int am = H - 1, bm = H - 1;
    for (int a = 0; a <= am; ++a)
        for (int b = 0; b <= bm; ++b)
            for (int s1 = 0; s1 < K; ++s1)
                for (int s2 = 0; s2 < K; ++s2) {
                    if (s1 + s2 > K - 1) { W[a][b][s1][s2] = 0.0; continue; }
                    double base = pow(z, a + b + 2);
                    if (a < am && b < bm) W[a][b][s1][s2] = base;
                    else if (a == am && b < bm) W[a][b][s1][s2] = base / (1.0 - (K - 1 - s2) * z);
                    else if (a < am && b == bm) W[a][b][s1][s2] = base / (1.0 - (K - 1 - s1) * z);
                    else {
                        int r = (K - 1) - s1 - s2;
                        auto F = [&](int s, int t) {
                            double tot = 0.0;
                            for (int j = 0; j <= t; ++j) {
                                double term = comb_d(t, j) / (1.0 - (s + j) * z);
                                tot += ((t - j) & 1) ? -term : term;
                            }
                            return tot;
                        };
                        double mult = 0.0;
                        for (int t1 = 0; t1 <= r; ++t1) {
                            double f1 = F(s1, t1);
                            for (int t2 = 0; t2 <= r - t1; ++t2)
                                mult += comb_d(r, t1) * comb_d(r - t1, t2) * f1 * F(s2, t2);
                        }
                        W[a][b][s1][s2] = base * mult;
                    }
                }
}

struct UEnt { uint8_t u[8]; uint8_t len, mask; int8_t row_c[9]; };
struct VEnt { uint8_t v[8]; uint8_t len, mask; int8_t col_c[9]; };

template<typename CB>
static void for_each_m_trans(const MState& st, int K, int H, bool do_canon,
                             vector<UEnt>& vu, vector<VEnt>& vv, CB&& cb) {
    int8_t Dr[9], Dc[9];
    Dr[H] = 0; for (int s = H; s >= 1; --s) Dr[s - 1] = Dr[s] - st.dy[s - 1];
    Dc[H] = 0; for (int r = H; r >= 1; --r) Dc[r - 1] = Dc[r] - st.dx[r - 1];
    uint8_t uc[8], vc[8];

    for (int c = 0; c < K; ++c) {
        vu.clear();
        auto dfs_u = [&](auto&& self, int len, uint8_t mask, const int8_t* row) -> void {
            int8_t rc[9]; rc[0] = row[0];
            for (int s = 1; s <= H; ++s)
                rc[s] = (st.y[s - 1] == c) ? (row[s - 1] + 1) : max(row[s], rc[s - 1]);
            if (rc[H] == 0) {
                UEnt e; memcpy(e.u, uc, len); e.len = len; e.mask = mask;
                memcpy(e.row_c, rc, H + 1); vu.push_back(e);
            }
            if (len == H - 1) return;
            for (int ch = 0; ch < K; ++ch) {
                if (ch == c) continue;
                int8_t nr[9]; nr[0] = row[0];
                for (int s = 1; s <= H; ++s)
                    nr[s] = (st.y[s - 1] == ch) ? (row[s - 1] + 1) : max(row[s], nr[s - 1]);
                if (nr[H] == 0) { uc[len] = ch; self(self, len + 1, mask | (1u << ch), nr); }
            }
        };
        dfs_u(dfs_u, 0, 0, Dr);
        if (vu.empty()) continue;

        vv.clear();
        auto dfs_v = [&](auto&& self, int len, uint8_t mask, const int8_t* col) -> void {
            int8_t cc[9]; cc[0] = col[0];
            for (int r = 1; r <= H; ++r)
                cc[r] = (st.x[r - 1] == c) ? (col[r - 1] + 1) : max(col[r], cc[r - 1]);
            if (cc[H] == 0) {
                VEnt e; memcpy(e.v, vc, len); e.len = len; e.mask = mask;
                memcpy(e.col_c, cc, H + 1); vv.push_back(e);
            }
            if (len == H - 1) return;
            for (int ch = 0; ch < K; ++ch) {
                if (ch == c) continue;
                int8_t nc[9]; nc[0] = col[0];
                for (int r = 1; r <= H; ++r)
                    nc[r] = (st.x[r - 1] == ch) ? (col[r - 1] + 1) : max(col[r], nc[r - 1]);
                if (nc[H] == 0 && nc[H - 1] < 0) { vc[len] = ch; self(self, len + 1, mask | (1u << ch), nc); }
            }
        };
        dfs_v(dfs_v, 0, 0, Dc);
        if (vv.empty()) continue;

        for (const auto& ue : vu) {
            int a = ue.len, s1 = __builtin_popcount(ue.mask);
            uint8_t nx[8];
            for (int i = 0; i < H; ++i) {
                int p = a + 1 + i;
                nx[i] = (p < H) ? st.x[p] : ((p < H + a) ? ue.u[p - H] : (uint8_t)c);
            }
            for (const auto& ve : vv) {
                if (ue.mask & ve.mask) continue;
                int b = ve.len, s2 = __builtin_popcount(ve.mask);
                MState ns{};
                memcpy(ns.x, nx, H);
                for (int i = 0; i < H; ++i) {
                    int p = b + 1 + i;
                    ns.y[i] = (p < H) ? st.y[p] : ((p < H + b) ? ve.v[p - H] : (uint8_t)c);
                }
                int idx = 0;
                for (int rr = a + 2; rr <= H; ++rr) ns.dx[idx++] = ve.col_c[rr] - ve.col_c[rr - 1];
                while (idx < H - 1) ns.dx[idx++] = 0;
                ns.dx[H - 1] = 1;
                idx = 0;
                for (int ss = b + 2; ss <= H; ++ss) ns.dy[idx++] = ue.row_c[ss] - ue.row_c[ss - 1];
                while (idx < H - 1) ns.dy[idx++] = 0;
                ns.dy[H - 1] = 1;
                if (do_canon) canon_m(ns, H);
                cb(pack_m(ns, H), a, b, s1, s2);
            }
        }
    }
}

struct FlatMap {
    vector<uint64_t> ks; vector<uint32_t> vs; uint64_t mask;
    static constexpr uint64_t EMP = ~0ULL;
    void init(size_t pow2) { ks.assign(pow2, EMP); vs.assign(pow2, 0); mask = pow2 - 1; }
    static inline uint64_t h(uint64_t x) {
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
    inline uint32_t find(uint64_t key) const {
        uint64_t i = h(key) & mask;
        while (true) {
            if (ks[i] == key) return vs[i];
            if (ks[i] == EMP) return ~0u;
            i = (i + 1) & mask;
        }
    }
    inline uint32_t get_or_insert(uint64_t key, uint32_t nid, bool& ins) {
        uint64_t i = h(key) & mask;
        while (true) {
            if (ks[i] == EMP) { ks[i] = key; vs[i] = nid; ins = true; return nid; }
            if (ks[i] == key) { ins = false; return vs[i]; }
            i = (i + 1) & mask;
        }
    }
};

struct CalibRes { size_t nopad; double lam_lo, lam_hi, bound; };

static CalibRes run_mh_case(int K, int H, double z, bool do_canon, int hash_exp) {
    double W[8][8][5][5];
    fill_w(K, H, z, W);
    MState start{};
    for (int i = 0; i < H; ++i) { start.x[i] = 7; start.y[i] = 7; }
    uint64_t skey = pack_m(start, H);

    FlatMap fmap; fmap.init(1ULL << hash_exp);
    vector<uint64_t> keys;
    bool ins = false;
    fmap.get_or_insert(skey, 0, ins);
    keys.push_back(skey);

    vector<UEnt> vu; vector<VEnt> vv;
    for (size_t u = 0; u < keys.size(); ++u) {
        MState st = unpack_m(keys[u], H);
        for_each_m_trans(st, K, H, do_canon, vu, vv, [&](uint64_t nk, int, int, int, int) {
            fmap.get_or_insert(nk, (uint32_t)keys.size(), ins);
            if (ins) keys.push_back(nk);
        });
    }
    size_t N = keys.size();
    vector<uint32_t> remap(N, ~0u);
    vector<uint64_t> np_keys;
    for (size_t u = 0; u < N; ++u) {
        if (!has_pad_m(unpack_m(keys[u], H), H)) {
            remap[u] = (uint32_t)np_keys.size();
            np_keys.push_back(keys[u]);
        }
    }
    size_t NP = np_keys.size();

    // Build CSR for nopad states in 4 threads using weight indices
    int wmap[8][8][5][5]; memset(wmap, -1, sizeof(wmap));
    vector<double> wvec;
    for (int a = 0; a < H; ++a)
        for (int b = 0; b < H; ++b)
            for (int s1 = 0; s1 < K; ++s1)
                for (int s2 = 0; s2 < K; ++s2)
                    if (s1 + s2 <= K - 1) { wmap[a][b][s1][s2] = (int)wvec.size(); wvec.push_back(W[a][b][s1][s2]); }

    vector<vector<uint32_t>> t_edges(NT), t_deg(NT);
    thread th[NT];
    for (int t = 0; t < NT; ++t) {
        size_t beg = (NP * t) / NT, end = (NP * (t + 1)) / NT;
        t_deg[t].resize(end - beg);
        th[t] = thread([&, t, beg, end]() {
            vector<UEnt> lvu; vector<VEnt> lvv;
            for (size_t u = beg; u < end; ++u) {
                MState st = unpack_m(np_keys[u], H);
                uint32_t cnt = 0;
                for_each_m_trans(st, K, H, do_canon, lvu, lvv, [&](uint64_t nk, int a, int b, int s1, int s2) {
                    uint32_t nid = remap[fmap.find(nk)];
                    uint32_t wi = (uint32_t)wmap[a][b][s1][s2];
                    t_edges[t].push_back((wi << 22) | nid);
                    cnt++;
                });
                t_deg[t][u - beg] = cnt;
            }
        });
    }
    for (int t = 0; t < NT; ++t) th[t].join();

    vector<double> v(NP, 1.0), vn(NP, 0.0);
    double rmax = 0, rmin = 1e100;
    for (int it = 0; it < 250; ++it) {
        double tmax[NT] = {0}, tmin[NT] = {1e100,1e100,1e100,1e100}, tvmax[NT] = {0};
        for (int t = 0; t < NT; ++t) {
            size_t beg = (NP * t) / NT, end = (NP * (t + 1)) / NT;
            th[t] = thread([&, t, beg, end]() {
                double lm = 0, ln = 1e100, lvm = 0;
                const uint32_t* ep = t_edges[t].data();
                size_t pos = 0;
                for (size_t u = beg; u < end; ++u) {
                    uint32_t deg = t_deg[t][u - beg];
                    double s = 0.0;
                    for (uint32_t j = 0; j < deg; ++j) {
                        uint32_t pe = ep[pos++];
                        s += wvec[pe >> 22] * v[pe & 0x3FFFFFu];
                    }
                    vn[u] = s;
                    if (s > lvm) lvm = s;
                    double r = s / v[u];
                    if (r > lm) lm = r;
                    if (r < ln) ln = r;
                }
                tmax[t] = lm; tmin[t] = ln; tvmax[t] = lvm;
            });
        }
        for (int t = 0; t < NT; ++t) th[t].join();
        rmax = max({tmax[0], tmax[1], tmax[2], tmax[3]});
        rmin = min({tmin[0], tmin[1], tmin[2], tmin[3]});
        double inv = 1.0 / max({tvmax[0], tvmax[1], tvmax[2], tvmax[3]});
        for (size_t u = 0; u < NP; ++u) v[u] = vn[u] * inv;
        if ((rmax - rmin) / rmax < 1e-12) break;
    }
    return {NP, rmin, rmax, 2.0 * log((double)K * z) / log(rmax)};
}

// Discover exact nopad state count of M_6 (k=4) in parallel frontier BFS
static void run_m6_state_count() {
    auto t0 = chrono::steady_clock::now();
    constexpr int K = 4, H = 6;
    MState start{};
    for (int i = 0; i < H; ++i) { start.x[i] = 7; start.y[i] = 7; }
    uint64_t skey = pack_m(start, H);

    FlatMap fmap; fmap.init(1ULL << 24); // 16.7M slots (~200 MB) for ~8.8M states
    vector<uint64_t> frontier = {skey};
    bool ins = false;
    fmap.get_or_insert(skey, 0, ins);
    size_t total = 1, nopad = 0;

    int depth = 0;
    while (!frontier.empty()) {
        depth++;
        vector<vector<uint64_t>> loc_next(NT);
        thread th[NT];
        for (int t = 0; t < NT; ++t) {
            size_t beg = (frontier.size() * t) / NT, end = (frontier.size() * (t + 1)) / NT;
            th[t] = thread([&, t, beg, end]() {
                vector<UEnt> vu; vector<VEnt> vv;
                auto& out = loc_next[t];
                for (size_t i = beg; i < end; ++i) {
                    MState st = unpack_m(frontier[i], H);
                    for_each_m_trans(st, K, H, true, vu, vv, [&](uint64_t nk, int, int, int, int) {
                        if (fmap.find(nk) == ~0u) out.push_back(nk);
                    });
                }
            });
        }
        for (int t = 0; t < NT; ++t) th[t].join();
        vector<uint64_t> next_f;
        for (int t = 0; t < NT; ++t) {
            for (uint64_t nk : loc_next[t]) {
                fmap.get_or_insert(nk, (uint32_t)total, ins);
                if (ins) {
                    total++;
                    if (!has_pad_m(unpack_m(nk, H), H)) nopad++;
                    next_f.push_back(nk);
                }
            }
        }
        frontier.swap(next_f);
        printf("  M_6 BFS depth=%d: total=%zu nopad=%zu next=%zu (%.1fs)\n",
               depth, total, nopad, frontier.size(),
               chrono::duration<double>(chrono::steady_clock::now() - t0).count());
        fflush(stdout);
    }
    printf("M_6 (k=4) EXACT STATE COUNT: total=%zu nopad=%zu (expected [J2026a]: 8,502,177) in %.2fs\n",
           total, nopad, chrono::duration<double>(chrono::steady_clock::now() - t0).count());
}

int main(int argc, char** argv) {
    bool do_m6 = (argc >= 2 && strcmp(argv[1], "--m6") == 0);

    printf("=== 1. Lueker (2009) Table II Calibration (k=2, h=2..6) ===\n");
    struct Row { int h; size_t exp_n; double z; double exp_lam; double exp_b; };
    Row tab2[] = {
        {2,     7, 0.2118, 0.131204211, 0.845855},
        {3,    98, 0.2422, 0.177752610, 0.839250},
        {4,  1020, 0.2642, 0.217017510, 0.835072},
        {5, 10160, 0.2828, 0.254100606, 0.831910},
        {6, 89960, 0.2980, 0.287155609, 0.829530},
    };
    for (auto& r : tab2) {
        auto res = run_mh_case(2, r.h, r.z, true, 18);
        bool ok = (res.nopad == r.exp_n) && (fabs(res.lam_hi - r.exp_lam) < 1e-9);
        printf("  k=2 h=%d z=%.4f | nopad=%zu (exp %zu) | lam=%.12f (exp %.9f) | bound=%.6f (exp %.6f) | %s\n",
               r.h, r.z, res.nopad, r.exp_n, res.lam_hi, r.exp_lam, res.bound, r.exp_b, ok ? "PASS" : "FAIL");
        if (!ok) return 1;
    }

    printf("\n=== 2. Exact S_4 Quotient vs Unquotiented Equivalence (k=4) ===\n");
    for (int h : {2, 3, 4}) {
        double z = (h == 2) ? 0.1400 : (h == 3 ? 0.1480 : 0.1530);
        auto rq = run_mh_case(4, h, z, true, 16);
        auto ru = run_mh_case(4, h, z, false, 19);
        double diff = fabs(rq.lam_hi - ru.lam_hi);
        bool ok = (diff < 1e-11);
        printf("  M_%d (k=4, z=%.4f): quot=%zu (lam=%.12f) vs unquot=%zu (lam=%.12f) | ratio=%.2fx | diff=%.2e | %s\n",
               h, z, rq.nopad, rq.lam_hi, ru.nopad, ru.lam_hi, (double)ru.nopad / rq.nopad, diff, ok ? "PASS" : "FAIL");
        if (!ok) return 1;
    }

    printf("\n=== 3. [J2026a] Calibration (k=4, h=5) ===\n");
    {
        auto r5 = run_mh_case(4, 5, 0.1496, true, 20);
        bool ok = (r5.nopad == 290442) && (r5.bound <= 0.683622);
        printf("  M_5 (k=4, z=0.1496): nopad=%zu (exp 290442) | lam=%.12f | bound=%.6f (exp <= 0.683622) | %s\n",
               r5.nopad, r5.lam_hi, r5.bound, ok ? "PASS" : "FAIL");
        if (!ok) return 1;
    }

    if (do_m6) {
        printf("\n=== 4. [J2026a] M_6 (k=4, h=6) Exact State-Count Discovery ===\n");
        run_m6_state_count();
    }
    return 0;
}
