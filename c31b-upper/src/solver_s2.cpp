#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <sys/resource.h>
#include <thread>
#include <utility>
#include <vector>
using namespace std;

// Publication-grade 4-thread solver for the single-step untruncated mask-closed
// canonical-backtrack automaton S**_{hx, hy} over alphabet size k=4.
//
// Usage:
//   ./solver_s2 <hx> <hy> <hash_pow2_exp> <P_Z> <Q_Z> [out_prefix] [extra P_Z...]
// Example:
//   ./solver_s2 7 6 29 79 500 results/s2_7_6
//
// Memory discipline:
//   Pass 1 (BFS): FlatMap(2^exp) + keys + row_ptr; edges streamed to temp file.
//   Pass 2 (Eigensolve): FlatMap & keys freed; edges + row_ptr + v + vn in RAM.
//   Pass 3 (Certify + Save): Quantize v -> uint32_t V in [1, 2^30], certify exact
//     128-bit integer inequality at ALL N states (including start and all padded states),
//     reorder V into ascending canonical uint64_t key order, and write certificate.

static constexpr int K_ALPHA = 4;
static constexpr int NTHREADS = 4;

static int HX = 7;
static int HY = 6;

struct State {
    uint8_t x[8], y[8], dx[8], dy[8];
    uint8_t vmask, umask;
};

static inline uint64_t pack_state(const State& s) {
    uint64_t key = 0;
    for (int i = 0; i < HX; ++i) key = (key << 3) | (s.x[i] & 7u);
    for (int i = 0; i < HY; ++i) key = (key << 3) | (s.y[i] & 7u);
    for (int i = 0; i < HX; ++i) key = (key << 1) | (s.dx[i] & 1u);
    for (int i = 0; i < HY; ++i) key = (key << 1) | (s.dy[i] & 1u);
    key = (key << 4) | (s.vmask & 15u);
    key = (key << 4) | (s.umask & 15u);
    return key;
}

static inline State unpack_state(uint64_t key) {
    State s{};
    s.umask = key & 15u; key >>= 4;
    s.vmask = key & 15u; key >>= 4;
    for (int i = HY - 1; i >= 0; --i) { s.dy[i] = key & 1u; key >>= 1; }
    for (int i = HX - 1; i >= 0; --i) { s.dx[i] = key & 1u; key >>= 1; }
    for (int i = HY - 1; i >= 0; --i) { s.y[i] = key & 7u; key >>= 3; }
    for (int i = HX - 1; i >= 0; --i) { s.x[i] = key & 7u; key >>= 3; }
    return s;
}

static inline bool has_pad(const State& s) {
    for (int i = 0; i < HX; ++i) if (s.x[i] == 7) return true;
    for (int i = 0; i < HY; ++i) if (s.y[i] == 7) return true;
    return false;
}

static inline void canon_sk(State& s) {
    uint8_t map[8] = {255,255,255,255,255,255,255,255};
    uint8_t nxt = 0;
    for (int i = HX - 1; i >= 0; --i) {
        uint8_t ch = s.x[i];
        if (ch != 7) { if (map[ch] == 255) map[ch] = nxt++; s.x[i] = map[ch]; }
    }
    for (int i = HY - 1; i >= 0; --i) {
        uint8_t ch = s.y[i];
        if (ch != 7) { if (map[ch] == 255) map[ch] = nxt++; s.y[i] = map[ch]; }
    }
    uint8_t nvm = 0, num = 0;
    for (int ch = 0; ch < K_ALPHA; ++ch) {
        if (s.vmask & (1u << ch)) { if (map[ch] == 255) map[ch] = nxt++; nvm |= (1u << map[ch]); }
    }
    for (int ch = 0; ch < K_ALPHA; ++ch) {
        if (s.umask & (1u << ch)) { if (map[ch] == 255) map[ch] = nxt++; num |= (1u << map[ch]); }
    }
    s.vmask = nvm;
    s.umask = num;
}

// Fast computation of rf (letters with new row[HY] >= 1) and cf (letters with new col[HX] >= 1)
static inline void compute_forb_only(const State& st, uint8_t& row_forb, uint8_t& col_forb) {
    int8_t D_row0[9], D_col0[9];
    D_row0[HY] = 0; for (int s = HY; s >= 1; --s) D_row0[s - 1] = D_row0[s] - st.dy[s - 1];
    D_col0[HX] = 0; for (int r = HX; r >= 1; --r) D_col0[r - 1] = D_col0[r] - st.dx[r - 1];
    row_forb = 0; col_forb = 0;
    for (int d = 0; d < K_ALPHA; ++d) {
        int8_t prev = D_row0[0];
        for (int s = 1; s <= HY; ++s) {
            int8_t cur = (st.y[s - 1] == d) ? (D_row0[s - 1] + 1) : max(D_row0[s], prev);
            prev = cur;
        }
        if (prev >= 1) row_forb |= (1u << d);

        prev = D_col0[0];
        for (int r = 1; r <= HX; ++r) {
            int8_t cur = (st.x[r - 1] == d) ? (D_col0[r - 1] + 1) : max(D_col0[r], prev);
            prev = cur;
        }
        if (prev >= 1) col_forb |= (1u << d);
    }
}

static inline bool close_masks(State& ns) {
    uint8_t rf = 0, cf = 0;
    compute_forb_only(ns, rf, cf);
    ns.vmask |= rf;
    if (ns.umask != 0) ns.umask |= cf;
    if ((ns.vmask | ns.umask | cf) == 0xFu) return false;
    return true;
}

// Generate all valid S** transitions from st (computing rows/cols ONCE per state!)
static inline void gen_transitions(const State& st, pair<uint64_t, uint8_t>* out, int& nout) {
    nout = 0;
    int8_t D_row0[9], D_col0[9];
    D_row0[HY] = 0; for (int s = HY; s >= 1; --s) D_row0[s - 1] = D_row0[s] - st.dy[s - 1];
    D_col0[HX] = 0; for (int r = HX; r >= 1; --r) D_col0[r - 1] = D_col0[r] - st.dx[r - 1];

    int8_t rows[4][9], cols[4][9];
    uint8_t rf = 0, cf = 0;
    for (int d = 0; d < K_ALPHA; ++d) {
        rows[d][0] = D_row0[0];
        for (int s = 1; s <= HY; ++s)
            rows[d][s] = (st.y[s - 1] == d) ? (D_row0[s - 1] + 1) : max(D_row0[s], rows[d][s - 1]);
        if (rows[d][HY] >= 1) rf |= (1u << d);

        cols[d][0] = D_col0[0];
        for (int r = 1; r <= HX; ++r)
            cols[d][r] = (st.x[r - 1] == d) ? (D_col0[r - 1] + 1) : max(D_col0[r], cols[d][r - 1]);
        if (cols[d][HX] >= 1) cf |= (1u << d);
    }

    uint8_t eff_vmask = st.vmask | rf;
    uint8_t eff_umask = st.umask;

    // 1. DOWN steps
    for (int ch = 0; ch < K_ALPHA; ++ch) {
        if (eff_vmask & (1u << ch)) continue;
        if (rows[ch][HY] != 0) continue;
        State ns = st;
        for (int i = 0; i < HX - 1; ++i) { ns.x[i] = st.x[i + 1]; ns.dx[i] = st.dx[i + 1]; }
        ns.x[HX - 1] = (uint8_t)ch;
        ns.dx[HX - 1] = 0;
        for (int s = 1; s <= HY; ++s) ns.dy[s - 1] = (uint8_t)(rows[ch][s] - rows[ch][s - 1]);
        ns.vmask = eff_vmask;
        ns.umask = eff_umask | cf | (1u << ch);
        if (close_masks(ns)) {
            canon_sk(ns);
            out[nout++] = {pack_state(ns), 0};
        }
    }

    // 2. RIGHT steps
    if (eff_umask == 0) {
        for (int ch = 0; ch < K_ALPHA; ++ch) {
            if (cols[ch][HX] != 0 || (st.x[HX - 1] != 7 && cols[ch][HX - 1] >= 0)) continue;
            State ns = st;
            for (int i = 0; i < HY - 1; ++i) { ns.y[i] = st.y[i + 1]; ns.dy[i] = st.dy[i + 1]; }
            ns.y[HY - 1] = (uint8_t)ch;
            ns.dy[HY - 1] = 0;
            for (int r = 1; r <= HX; ++r) ns.dx[r - 1] = (uint8_t)(cols[ch][r] - cols[ch][r - 1]);
            ns.vmask = eff_vmask | (1u << ch);
            ns.umask = 0;
            if (close_masks(ns)) {
                canon_sk(ns);
                out[nout++] = {pack_state(ns), 0};
            }
        }
    }

    // 3. DIAG steps
    for (int ch = 0; ch < K_ALPHA; ++ch) {
        if ((eff_vmask | eff_umask | cf) & (1u << ch)) continue;
        if (rows[ch][HY] != 0 || cols[ch][HX] != 0) continue;
        State ns{};
        for (int i = 0; i < HX - 1; ++i) ns.x[i] = st.x[i + 1];
        ns.x[HX - 1] = (uint8_t)ch;
        for (int i = 0; i < HY - 1; ++i) ns.y[i] = st.y[i + 1];
        ns.y[HY - 1] = (uint8_t)ch;
        for (int r = 2; r <= HX; ++r) ns.dx[r - 2] = (uint8_t)(cols[ch][r] - cols[ch][r - 1]);
        ns.dx[HX - 1] = 1;
        for (int s = 2; s <= HY; ++s) ns.dy[s - 2] = (uint8_t)(rows[ch][s] - rows[ch][s - 1]);
        ns.dy[HY - 1] = 1;
        ns.vmask = 0;
        ns.umask = 0;
        if (close_masks(ns)) {
            canon_sk(ns);
            out[nout++] = {pack_state(ns), 1};
        }
    }
}

struct FlatMap {
    vector<uint64_t> ks;
    vector<uint32_t> vs;
    uint64_t mask;
    static constexpr uint64_t EMPTY = ~0ULL;

    void init(size_t pow2) {
        ks.assign(pow2, EMPTY);
        vs.assign(pow2, 0);
        mask = pow2 - 1;
    }
    static inline uint64_t hash64(uint64_t x) {
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        x ^= x >> 31; return x;
    }
    inline uint32_t get_or_insert(uint64_t key, uint32_t next_id, bool& ins) {
        uint64_t i = hash64(key) & mask;
        while (true) {
            if (ks[i] == EMPTY) { ks[i] = key; vs[i] = next_id; ins = true; return next_id; }
            if (ks[i] == key) { ins = false; return vs[i]; }
            i = (i + 1) & mask;
        }
    }
};

// Solve rho(B_z + lam^{-1} C_z) = 1 on ALL N states (including pad & start!)
static void solve_eig(size_t N, const vector<uint32_t>& row_ptr, const vector<uint32_t>& edges,
                      const vector<uint8_t>& is_nopad, double z, vector<double>& v,
                      double& out_lam, double& out_rmin_np, double& out_rmax_all) {
    vector<double> vn(N, 0.0);
    double z2 = z * z;
    double lam = 0.25;

    auto do_it = [&](double cur_lam, int nit, double& rmin_np, double& rmax_all, double& sb, double& sc, double& sv) {
        double z2l = z2 / cur_lam;
        for (int it = 0; it < nit; ++it) {
            double tmax[NTHREADS] = {0}, tmin[NTHREADS] = {1e100,1e100,1e100,1e100}, tvmax[NTHREADS] = {0};
            double tsb[NTHREADS] = {0}, tsc[NTHREADS] = {0}, tsv[NTHREADS] = {0};
            bool col = (it == nit - 1);
            thread th[NTHREADS];
            for (int t = 0; t < NTHREADS; ++t) {
                size_t beg = (N * t) / NTHREADS, end = (N * (t + 1)) / NTHREADS;
                th[t] = thread([&, t, beg, end, col]() {
                    double lm = 0.0, ln = 1e100, lvm = 0.0, lb = 0.0, lc = 0.0, lv = 0.0;
                    for (size_t u = beg; u < end; ++u) {
                        double b = 0.0, c = 0.0;
                        uint32_t e0 = row_ptr[u], e1 = row_ptr[u + 1];
                        for (uint32_t e = e0; e < e1; ++e) {
                            uint32_t pe = edges[e];
                            double vj = v[pe & 0x7FFFFFFFu];
                            if (pe >> 31) c += vj; else b += vj;
                        }
                        double s = z * b + z2l * c;
                        vn[u] = s;
                        if (s > lvm) lvm = s;
                        double r = s / v[u];
                        if (r > lm) lm = r;
                        if (is_nopad[u]) {
                            if (r < ln) ln = r;
                            if (col) { lb += z * b; lc += z2 * c; lv += v[u]; }
                        }
                    }
                    tmax[t] = lm; tmin[t] = ln; tvmax[t] = lvm;
                    tsb[t] = lb; tsc[t] = lc; tsv[t] = lv;
                });
            }
            for (int t = 0; t < NTHREADS; ++t) th[t].join();
            rmax_all = max({tmax[0], tmax[1], tmax[2], tmax[3]});
            rmin_np  = min({tmin[0], tmin[1], tmin[2], tmin[3]});
            double vmax = max({tvmax[0], tvmax[1], tvmax[2], tvmax[3]});
            double inv = 1.0 / vmax;
            for (int t = 0; t < NTHREADS; ++t) {
                size_t beg = (N * t) / NTHREADS, end = (N * (t + 1)) / NTHREADS;
                th[t] = thread([&, beg, end, inv]() {
                    for (size_t u = beg; u < end; ++u) v[u] = vn[u] * inv;
                });
            }
            for (int t = 0; t < NTHREADS; ++t) th[t].join();
            if (col) {
                sb = tsb[0]+tsb[1]+tsb[2]+tsb[3];
                sc = tsc[0]+tsc[1]+tsc[2]+tsc[3];
                sv = tsv[0]+tsv[1]+tsv[2]+tsv[3];
            }
        }
    };

    double rmin_np = 0, rmax_all = 0, sb = 0, sc = 0, sv = 0;
    for (int outer = 0; outer < 12; ++outer) {
        int nit = (outer < 4) ? 15 : 25;
        do_it(lam, nit, rmin_np, rmax_all, sb, sc, sv);
        double new_lam = sc / (sv - sb);
        double diff = fabs(new_lam - lam) / lam;
        lam = new_lam;
        if (diff < 1e-11 && (rmax_all - rmin_np) / rmax_all < 1e-10) break;
    }
    // Polish at locked lam so ALL states (pad & nopad) converge to spread < 1e-11
    do_it(lam, 80, rmin_np, rmax_all, sb, sc, sv);
    out_lam = lam;
    out_rmin_np = rmin_np;
    out_rmax_all = rmax_all;
}

int main(int argc, char** argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <hx> <hy> <hash_pow2> <P_Z> <Q_Z> [out_prefix]\n", argv[0]);
        return 1;
    }
    HX = atoi(argv[1]);
    HY = atoi(argv[2]);
    int hash_exp = atoi(argv[3]);
    int64_t P_Z = atoll(argv[4]);
    int64_t Q_Z = atoll(argv[5]);
    string out_prefix = (argc >= 7) ? argv[6] : "";
    double z = (double)P_Z / (double)Q_Z;

    printf("=== Solver S**_(%d,%d) k=4 z=%lld/%lld (%.6f) hash=2^%d ===\n",
           HX, HY, (long long)P_Z, (long long)Q_Z, z, hash_exp);
    fflush(stdout);

    auto t0 = chrono::steady_clock::now();

    // Pass 1: BFS discovery, streaming edges to temporary file on disk to keep peak RAM <= 10 GB
    string tmp_edges_path = out_prefix.empty() ? "tmp_edges.bin" : (out_prefix + ".tmp_edges.bin");
    string tmp_keys_path  = out_prefix.empty() ? "tmp_keys.bin"  : (out_prefix + ".tmp_keys.bin");

    FILE* f_edges = fopen(tmp_edges_path.c_str(), "wb");
    if (!f_edges) { perror("fopen tmp_edges"); return 1; }
    static constexpr size_t WBUF_CAP = 1 << 22; // 16 MB write buffer
    vector<uint32_t> wbuf;
    wbuf.reserve(WBUF_CAP);

    State start{};
    for (int i = 0; i < HX; ++i) { start.x[i] = 7; start.dx[i] = 0; }
    for (int i = 0; i < HY; ++i) { start.y[i] = 7; start.dy[i] = 0; }
    uint64_t skey = pack_state(start);

    FlatMap fmap;
    fmap.init(1ULL << hash_exp);
    vector<uint64_t> keys;
    keys.reserve(1ULL << (hash_exp - 2));
    vector<uint32_t> row_ptr;
    row_ptr.reserve(1ULL << (hash_exp - 2));

    bool ins = false;
    fmap.get_or_insert(skey, 0, ins);
    keys.push_back(skey);
    row_ptr.push_back(0);

    pair<uint64_t, uint8_t> trans[16];
    size_t nopad_cnt = 0;
    uint64_t total_edges = 0;

    for (size_t u = 0; u < keys.size(); ++u) {
        State st = unpack_state(keys[u]);
        if (!has_pad(st)) nopad_cnt++;
        int nout = 0;
        gen_transitions(st, trans, nout);
        for (int j = 0; j < nout; ++j) {
            uint32_t vid = fmap.get_or_insert(trans[j].first, (uint32_t)keys.size(), ins);
            if (ins) {
                if (keys.size() >= (1ULL << 31)) { fprintf(stderr, "ERROR: >2^31 states\n"); return 1; }
                keys.push_back(trans[j].first);
            }
            wbuf.push_back(vid | ((uint32_t)trans[j].second << 31));
            total_edges++;
        }
        if (wbuf.size() >= WBUF_CAP - 32) {
            fwrite(wbuf.data(), sizeof(uint32_t), wbuf.size(), f_edges);
            wbuf.clear();
        }
        if (total_edges >= (1ULL << 32)) { fprintf(stderr, "ERROR: >2^32 edges\n"); return 1; }
        row_ptr.push_back((uint32_t)total_edges);
        if ((u & 0xFFFFFF) == 0 && u > 0) {
            printf("  BFS progress: visited=%zuM discovered=%zuM edges=%lluM (%.1fs)\n",
                   u / 1000000, keys.size() / 1000000, (unsigned long long)(total_edges / 1000000),
                   chrono::duration<double>(chrono::steady_clock::now() - t0).count());
            fflush(stdout);
        }
    }
    if (!wbuf.empty()) {
        fwrite(wbuf.data(), sizeof(uint32_t), wbuf.size(), f_edges);
        wbuf.clear();
    }
    fclose(f_edges);
    wbuf.shrink_to_fit();

    size_t N = keys.size();
    auto t1 = chrono::steady_clock::now();
    printf("Pass 1 DONE: total=%zu nopad=%zu nnz=%llu (avg=%.3f) in %.2fs\n",
           N, nopad_cnt, (unsigned long long)total_edges, (double)total_edges / N,
           chrono::duration<double>(t1 - t0).count());
    fflush(stdout);

    // Free hash map immediately!
    fmap.ks.clear(); fmap.ks.shrink_to_fit();
    fmap.vs.clear(); fmap.vs.shrink_to_fit();

    // Compute is_nopad, write keys to temp file (if saving witness), then free keys!
    vector<uint8_t> is_nopad(N, 0);
    for (size_t u = 0; u < N; ++u) is_nopad[u] = !has_pad(unpack_state(keys[u]));

    if (!out_prefix.empty()) {
        FILE* fk = fopen(tmp_keys_path.c_str(), "wb");
        if (!fk) { perror("fopen tmp_keys"); return 1; }
        fwrite(keys.data(), sizeof(uint64_t), N, fk);
        fclose(fk);
    }
    keys.clear(); keys.shrink_to_fit();

    // Pass 2: Load edges into RAM and solve Perron eigenvector!
    vector<uint32_t> edges(total_edges);
    {
        FILE* fe = fopen(tmp_edges_path.c_str(), "rb");
        if (!fe) { perror("fopen read tmp_edges"); return 1; }
        size_t got = fread(edges.data(), sizeof(uint32_t), total_edges, fe);
        fclose(fe);
        if (got != total_edges) { fprintf(stderr, "Short read on edges\n"); return 1; }
    }
    // Delete tmp_edges file right away
    remove(tmp_edges_path.c_str());

    auto t2 = chrono::steady_clock::now();
    vector<double> v(N, 1.0);
    double lam = 0.0, rmin_np = 0.0, rmax_all = 0.0;
    solve_eig(N, row_ptr, edges, is_nopad, z, v, lam, rmin_np, rmax_all);
    auto t3 = chrono::steady_clock::now();

    double vmin = 1e100, vmax = 0.0;
    for (size_t u = 0; u < N; ++u) {
        if (v[u] < vmin) vmin = v[u];
        if (v[u] > vmax) vmax = v[u];
    }
    printf("Pass 2 DONE (%.2fs): lam=%.12f rmin_np=%.11f rmax_all=%.11f | v in [%.3e, %.3e] ratio=%.2f\n",
           chrono::duration<double>(t3 - t2).count(), lam, rmin_np, rmax_all, vmin, vmax, vmax / vmin);
    fflush(stdout);

    // Pass 3: Quantize v -> positive uint32_t V in [1, 2^30], compute EXACT certified rational lam = P_L / Q_L!
    // Exact inequality at every state u in 0..N-1:
    //   (P_Z / Q_Z) * sum_B(V) + (P_Z^2 / Q_Z^2) * (Q_L / P_L) * sum_C(V) <= V[u]
    // <=> P_Z^2 * Q_L * sum_C(V) <= P_L * (Q_Z^2 * V[u] - P_Z * Q_Z * sum_B(V))
    // So required P_L / Q_L >= max_u [ P_Z^2 * sum_C(V) / (Q_Z^2 * V[u] - P_Z * Q_Z * sum_B(V)) ]!
    static constexpr double V_SCALE = 1073741824.0; // 2^30
    vector<uint32_t> V(N);
    uint32_t Vmin = ~0u, Vmax = 0;
    for (size_t u = 0; u < N; ++u) {
        double scaled = floor(v[u] * (V_SCALE / vmax) + 0.5);
        if (scaled < 1.0) scaled = 1.0;
        if (scaled > V_SCALE) scaled = V_SCALE;
        V[u] = (uint32_t)scaled;
        if (V[u] < Vmin) Vmin = V[u];
        if (V[u] > Vmax) Vmax = V[u];
    }
    v.clear(); v.shrink_to_fit();

    // Find exact ceiling P_L (with Q_L = 10^9) using __int128 across 4 threads!
    static constexpr int64_t Q_L = 1000000000LL;
    int64_t tmax_pl[NTHREADS] = {0};
    int64_t tmin_pl_np[NTHREADS] = {Q_L, Q_L, Q_L, Q_L};
    bool bad_den = false;
    {
        thread th[NTHREADS];
        for (int t = 0; t < NTHREADS; ++t) {
            size_t beg = (N * t) / NTHREADS, end = (N * (t + 1)) / NTHREADS;
            th[t] = thread([&, t, beg, end]() {
                int64_t lmax = 0;
                int64_t lmin = Q_L;
                for (size_t u = beg; u < end; ++u) {
                    uint64_t sumB = 0, sumC = 0;
                    for (uint32_t e = row_ptr[u]; e < row_ptr[u + 1]; ++e) {
                        uint32_t pe = edges[e];
                        uint32_t vj = V[pe & 0x7FFFFFFFu];
                        if (pe >> 31) sumC += vj; else sumB += vj;
                    }
                    __int128 den = (__int128)Q_Z * Q_Z * V[u] - (__int128)P_Z * Q_Z * sumB;
                    if (den <= 0) { bad_den = true; return; }
                    __int128 num = (__int128)P_Z * P_Z * sumC * Q_L;
                    // ceil(num / den)
                    int64_t req_hi = (int64_t)((num + den - 1) / den);
                    if (req_hi > lmax) lmax = req_hi;
                    if (is_nopad[u]) {
                        int64_t req_lo = (int64_t)(num / den);
                        if (req_lo < lmin) lmin = req_lo;
                    }
                }
                tmax_pl[t] = lmax;
                tmin_pl_np[t] = lmin;
            });
        }
        for (int t = 0; t < NTHREADS; ++t) th[t].join();
    }
    if (bad_den) {
        fprintf(stderr, "ERROR: denominator <= 0 at some state!\n");
        return 1;
    }
    int64_t P_L_cert = max({tmax_pl[0], tmax_pl[1], tmax_pl[2], tmax_pl[3]});
    int64_t P_L_lower = min({tmin_pl_np[0], tmin_pl_np[1], tmin_pl_np[2], tmin_pl_np[3]});

    // Double check exact __int128 inequality at P_L_cert across all N states
    size_t violations = 0;
    for (size_t u = 0; u < N; ++u) {
        uint64_t sumB = 0, sumC = 0;
        for (uint32_t e = row_ptr[u]; e < row_ptr[u + 1]; ++e) {
            uint32_t pe = edges[e];
            uint32_t vj = V[pe & 0x7FFFFFFFu];
            if (pe >> 31) sumC += vj; else sumB += vj;
        }
        __int128 lhs = (__int128)P_Z * Q_Z * P_L_cert * sumB + (__int128)P_Z * P_Z * Q_L * sumC;
        __int128 rhs = (__int128)Q_Z * Q_Z * P_L_cert * V[u];
        if (lhs > rhs) violations++;
    }

    double lam_cert = (double)P_L_cert / (double)Q_L;
    double lam_lo = (double)P_L_lower / (double)Q_L;
    double bound_approx = 2.0 * log(4.0 * z) / log(lam_cert);
    printf("EXACT __int128 CERT: V in [%u, %u], violations=%zu\n", Vmin, Vmax, violations);
    printf("  P_L_cert  = %lld / %lld (%.12f) -> approx bound = %.9f\n",
           (long long)P_L_cert, (long long)Q_L, lam_cert, bound_approx);
    printf("  P_L_lower = %lld / %lld (%.12f)\n",
           (long long)P_L_lower, (long long)Q_L, lam_lo);
    fflush(stdout);

    if (violations != 0) { fprintf(stderr, "CERTIFICATION FAILED!\n"); return 1; }

    // Free edges & row_ptr before loading keys to sort V into ascending canonical key order
    edges.clear(); edges.shrink_to_fit();
    row_ptr.clear(); row_ptr.shrink_to_fit();
    is_nopad.clear(); is_nopad.shrink_to_fit();

    if (!out_prefix.empty()) {
        auto ts0 = chrono::steady_clock::now();
        // Load keys, build (key, V[u]) pairs? Wait: 260M * 12 bytes = 3.1 GB! Fits trivially!
        vector<uint64_t> k_in(N);
        {
            FILE* fk = fopen(tmp_keys_path.c_str(), "rb");
            if (!fk) { perror("fopen read tmp_keys"); return 1; }
            size_t got = fread(k_in.data(), sizeof(uint64_t), N, fk);
            fclose(fk);
            if (got != N) { fprintf(stderr, "Short read on keys\n"); return 1; }
        }
        remove(tmp_keys_path.c_str());

        // Sort indices by key using index vector (N * 4 = 1.04 GB)
        vector<uint32_t> order(N);
        for (size_t i = 0; i < N; ++i) order[i] = (uint32_t)i;
        sort(order.begin(), order.end(), [&](uint32_t a, uint32_t b) { return k_in[a] < k_in[b]; });
        k_in.clear(); k_in.shrink_to_fit();

        vector<uint32_t> V_sorted(N);
        for (size_t i = 0; i < N; ++i) V_sorted[i] = V[order[i]];
        order.clear(); order.shrink_to_fit();
        V.clear(); V.shrink_to_fit();

        string w_path = out_prefix + "_witness.u32";
        FILE* fw = fopen(w_path.c_str(), "wb");
        if (!fw) { perror("fopen witness"); return 1; }
        fwrite(V_sorted.data(), sizeof(uint32_t), N, fw);
        fclose(fw);

        string w_base = w_path;
        auto slash = w_base.find_last_of('/');
        if (slash != string::npos) w_base = w_base.substr(slash + 1);

        struct rusage ru{};
        getrusage(RUSAGE_SELF, &ru);
        double peak_gb = (double)ru.ru_maxrss / (1024.0 * 1024.0 * 1024.0);

        string j_path = out_prefix + "_cert.json";
        FILE* fj = fopen(j_path.c_str(), "w");
        fprintf(fj, "{\n");
        fprintf(fj, "  \"automaton\": \"S_star_star_canonical_1step_mask_closed\",\n");
        fprintf(fj, "  \"k\": %d,\n", K_ALPHA);
        fprintf(fj, "  \"hx\": %d,\n", HX);
        fprintf(fj, "  \"hy\": %d,\n", HY);
        fprintf(fj, "  \"total_states\": %zu,\n", N);
        fprintf(fj, "  \"nopad_states\": %zu,\n", nopad_cnt);
        fprintf(fj, "  \"total_edges\": %llu,\n", (unsigned long long)total_edges);
        fprintf(fj, "  \"P_Z\": %lld,\n", (long long)P_Z);
        fprintf(fj, "  \"Q_Z\": %lld,\n", (long long)Q_Z);
        fprintf(fj, "  \"P_L_cert\": %lld,\n", (long long)P_L_cert);
        fprintf(fj, "  \"Q_L\": %lld,\n", (long long)Q_L);
        fprintf(fj, "  \"P_L_lower\": %lld,\n", (long long)P_L_lower);
        fprintf(fj, "  \"V_min\": %u,\n", Vmin);
        fprintf(fj, "  \"V_max\": %u,\n", Vmax);
        fprintf(fj, "  \"bound_approx\": %.12f,\n", bound_approx);
        fprintf(fj, "  \"witness_file\": \"%s\"\n", w_base.c_str());
        fprintf(fj, "}\n");
        fclose(fj);
        printf("Saved canonical-key-sorted witness (%s) and cert (%s) in %.2fs | Peak RSS = %.2f GB\n",
               w_path.c_str(), j_path.c_str(),
               chrono::duration<double>(chrono::steady_clock::now() - ts0).count(), peak_gb);
    }
    return 0;
}
