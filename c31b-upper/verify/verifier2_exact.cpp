/*
 * Independent Verifier 2 (Exact 128-bit Integer Arithmetic, ZERO floating-point in matrix check!)
 * Shares ZERO code or headers with solver_s2.cpp or verifier1_fe.c.
 *
 * Independently rebuilds S**_{hx, hy}, verifies the exact __int128 inequality:
 *   (P_Z * Q_Z * P_L) * sum_{t in B(u)} V[t] + (P_Z^2 * Q_L) * sum_{t in C(u)} V[t]
 *       <= (Q_Z^2 * P_L) * V[u]
 * at EVERY SINGLE STATE u in {0, ..., N-1}.
 * Also runs a 100,000-pair random string covering audit and optionally dumps a
 * deterministic sample of states + transitions for Python reference cross-checking.
 */

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <thread>
#include <vector>

namespace v2 {

static constexpr int K = 4;
static constexpr uint8_t PAD = 7;
static constexpr int NT = 4;
static int HX = 0, HY = 0;

struct Node {
    std::array<uint8_t, 8> x{}, y{}, dx{}, dy{};
    uint8_t vm = 0, um = 0;
};

static uint64_t to_key(const Node& s) {
    uint64_t k = 0;
    for (int i = 0; i < HX; ++i) k = (k << 3) | (s.x[i] & 7u);
    for (int i = 0; i < HY; ++i) k = (k << 3) | (s.y[i] & 7u);
    for (int i = 0; i < HX; ++i) k = (k << 1) | (s.dx[i] & 1u);
    for (int i = 0; i < HY; ++i) k = (k << 1) | (s.dy[i] & 1u);
    k = (k << 4) | (s.vm & 15u);
    k = (k << 4) | (s.um & 15u);
    return k;
}

static Node from_key(uint64_t k) {
    Node s{};
    s.um = k & 15u; k >>= 4;
    s.vm = k & 15u; k >>= 4;
    for (int i = HY - 1; i >= 0; --i) { s.dy[i] = k & 1u; k >>= 1; }
    for (int i = HX - 1; i >= 0; --i) { s.dx[i] = k & 1u; k >>= 1; }
    for (int i = HY - 1; i >= 0; --i) { s.y[i]  = k & 7u; k >>= 3; }
    for (int i = HX - 1; i >= 0; --i) { s.x[i]  = k & 7u; k >>= 3; }
    return s;
}

static void relabel_canon(Node& s) {
    int8_t m[8] = {-1,-1,-1,-1,-1,-1,-1,-1};
    uint8_t nxt = 0;
    for (int i = HX - 1; i >= 0; --i) {
        if (s.x[i] != PAD) {
            if (m[s.x[i]] < 0) m[s.x[i]] = (int8_t)nxt++;
            s.x[i] = (uint8_t)m[s.x[i]];
        }
    }
    for (int i = HY - 1; i >= 0; --i) {
        if (s.y[i] != PAD) {
            if (m[s.y[i]] < 0) m[s.y[i]] = (int8_t)nxt++;
            s.y[i] = (uint8_t)m[s.y[i]];
        }
    }
    uint8_t nv = 0, nu = 0;
    for (int c = 0; c < K; ++c) {
        if (s.vm & (1u << c)) {
            if (m[c] < 0) m[c] = (int8_t)nxt++;
            nv |= (uint8_t)(1u << m[c]);
        }
    }
    for (int c = 0; c < K; ++c) {
        if (s.um & (1u << c)) {
            if (m[c] < 0) m[c] = (int8_t)nxt++;
            nu |= (uint8_t)(1u << m[c]);
        }
    }
    s.vm = nv; s.um = nu;
}

static bool is_padded(const Node& s) {
    for (int i = 0; i < HX; ++i) if (s.x[i] == PAD) return true;
    for (int i = 0; i < HY; ++i) if (s.y[i] == PAD) return true;
    return false;
}

/* Compute exact single-step DP extension via boundary differences */
static void step_row_col(const Node& st, int r_out[4][9], int c_out[4][9], uint8_t& rf, uint8_t& cf) {
    int br[9], bc[9];
    br[HY] = 0; for (int j = HY; j >= 1; --j) br[j - 1] = br[j] - st.dy[j - 1];
    bc[HX] = 0; for (int i = HX; i >= 1; --i) bc[i - 1] = bc[i] - st.dx[i - 1];
    rf = 0; cf = 0;
    for (int ch = 0; ch < K; ++ch) {
        r_out[ch][0] = br[0];
        for (int j = 1; j <= HY; ++j) {
            if (st.y[j - 1] != PAD && st.y[j - 1] == ch) r_out[ch][j] = br[j - 1] + 1;
            else r_out[ch][j] = std::max(br[j], r_out[ch][j - 1]);
        }
        if (r_out[ch][HY] >= 1) rf |= (uint8_t)(1u << ch);

        c_out[ch][0] = bc[0];
        for (int i = 1; i <= HX; ++i) {
            if (st.x[i - 1] != PAD && st.x[i - 1] == ch) c_out[ch][i] = bc[i - 1] + 1;
            else c_out[ch][i] = std::max(bc[i], c_out[ch][i - 1]);
        }
        if (c_out[ch][HX] >= 1) cf |= (uint8_t)(1u << ch);
    }
}

static bool close_node_masks(Node& ns) {
    int r[4][9], c[4][9];
    uint8_t rf = 0, cf = 0;
    step_row_col(ns, r, c, rf, cf);
    ns.vm |= rf;
    if (ns.um != 0) ns.um |= cf;
    return ((ns.vm | ns.um | cf) != 0xFu);
}

static bool advance_unlabeled(const Node& st, int tp, int ch, Node& ns) {
    int rows[4][9], cols[4][9];
    uint8_t rf = 0, cf = 0;
    step_row_col(st, rows, cols, rf, cf);
    uint8_t ev = st.vm | rf;
    uint8_t eu = st.um;
    if (tp == 0) {
        if ((ev & (1u << ch)) || rows[ch][HY] != 0) return false;
        ns = st;
        for (int i = 0; i < HX - 1; ++i) { ns.x[i] = st.x[i + 1]; ns.dx[i] = st.dx[i + 1]; }
        ns.x[HX - 1] = (uint8_t)ch; ns.dx[HX - 1] = 0;
        for (int j = 1; j <= HY; ++j) ns.dy[j - 1] = (uint8_t)(rows[ch][j] - rows[ch][j - 1]);
        ns.vm = ev; ns.um = (uint8_t)(eu | cf | (1u << ch));
        return close_node_masks(ns);
    } else if (tp == 1) {
        if (eu != 0 || cols[ch][HX] != 0) return false;
        if (st.x[HX - 1] != PAD && cols[ch][HX - 1] >= 0) return false;
        ns = st;
        for (int j = 0; j < HY - 1; ++j) { ns.y[j] = st.y[j + 1]; ns.dy[j] = st.dy[j + 1]; }
        ns.y[HY - 1] = (uint8_t)ch; ns.dy[HY - 1] = 0;
        for (int i = 1; i <= HX; ++i) ns.dx[i - 1] = (uint8_t)(cols[ch][i] - cols[ch][i - 1]);
        ns.vm = (uint8_t)(ev | (1u << ch)); ns.um = 0;
        return close_node_masks(ns);
    } else {
        if (((ev | eu | cf) & (1u << ch)) || rows[ch][HY] != 0 || cols[ch][HX] != 0) return false;
        ns = Node{};
        for (int i = 0; i < HX - 1; ++i) ns.x[i] = st.x[i + 1];
        ns.x[HX - 1] = (uint8_t)ch;
        for (int j = 0; j < HY - 1; ++j) ns.y[j] = st.y[j + 1];
        ns.y[HY - 1] = (uint8_t)ch;
        for (int i = 2; i <= HX; ++i) ns.dx[i - 2] = (uint8_t)(cols[ch][i] - cols[ch][i - 1]);
        ns.dx[HX - 1] = 1;
        for (int j = 2; j <= HY; ++j) ns.dy[j - 2] = (uint8_t)(rows[ch][j] - rows[ch][j - 1]);
        ns.dy[HY - 1] = 1;
        ns.vm = 0; ns.um = 0;
        return close_node_masks(ns);
    }
}

struct EdgeOut { uint64_t key; uint8_t diag; };

static int expand_canon(const Node& st, EdgeOut out[16]) {
    int rows[4][9], cols[4][9];
    uint8_t rf = 0, cf = 0;
    step_row_col(st, rows, cols, rf, cf);
    uint8_t ev = st.vm | rf;
    uint8_t eu = st.um;
    int n = 0;

    for (int ch = 0; ch < K; ++ch) {
        if ((ev & (1u << ch)) || rows[ch][HY] != 0) continue;
        Node ns = st;
        for (int i = 0; i < HX - 1; ++i) { ns.x[i] = st.x[i + 1]; ns.dx[i] = st.dx[i + 1]; }
        ns.x[HX - 1] = (uint8_t)ch; ns.dx[HX - 1] = 0;
        for (int j = 1; j <= HY; ++j) ns.dy[j - 1] = (uint8_t)(rows[ch][j] - rows[ch][j - 1]);
        ns.vm = ev; ns.um = (uint8_t)(eu | cf | (1u << ch));
        if (close_node_masks(ns)) { relabel_canon(ns); out[n++] = {to_key(ns), 0}; }
    }
    if (eu == 0) {
        for (int ch = 0; ch < K; ++ch) {
            if (cols[ch][HX] != 0 || (st.x[HX - 1] != PAD && cols[ch][HX - 1] >= 0)) continue;
            Node ns = st;
            for (int j = 0; j < HY - 1; ++j) { ns.y[j] = st.y[j + 1]; ns.dy[j] = st.dy[j + 1]; }
            ns.y[HY - 1] = (uint8_t)ch; ns.dy[HY - 1] = 0;
            for (int i = 1; i <= HX; ++i) ns.dx[i - 1] = (uint8_t)(cols[ch][i] - cols[ch][i - 1]);
            ns.vm = (uint8_t)(ev | (1u << ch)); ns.um = 0;
            if (close_node_masks(ns)) { relabel_canon(ns); out[n++] = {to_key(ns), 0}; }
        }
    }
    for (int ch = 0; ch < K; ++ch) {
        if (((ev | eu | cf) & (1u << ch)) || rows[ch][HY] != 0 || cols[ch][HX] != 0) continue;
        Node ns{};
        for (int i = 0; i < HX - 1; ++i) ns.x[i] = st.x[i + 1];
        ns.x[HX - 1] = (uint8_t)ch;
        for (int j = 0; j < HY - 1; ++j) ns.y[j] = st.y[j + 1];
        ns.y[HY - 1] = (uint8_t)ch;
        for (int i = 2; i <= HX; ++i) ns.dx[i - 2] = (uint8_t)(cols[ch][i] - cols[ch][i - 1]);
        ns.dx[HX - 1] = 1;
        for (int j = 2; j <= HY; ++j) ns.dy[j - 2] = (uint8_t)(rows[ch][j] - rows[ch][j - 1]);
        ns.dy[HY - 1] = 1;
        ns.vm = 0; ns.um = 0;
        if (close_node_masks(ns)) { relabel_canon(ns); out[n++] = {to_key(ns), 1}; }
    }
    return n;
}

static bool covering_audit(int ntrials) {
    std::mt19937_64 rng(20261127ULL);
    static constexpr int LEN = 32;
    int dp[LEN + 1][LEN + 1];
    uint64_t total_matches = 0;
    for (int tr = 0; tr < ntrials; ++tr) {
        uint8_t X[LEN], Y[LEN];
        for (int i = 0; i < LEN; ++i) { X[i] = rng() & 3; Y[i] = rng() & 3; }
        for (int i = 0; i <= LEN; ++i) dp[i][0] = 0;
        for (int j = 0; j <= LEN; ++j) dp[0][j] = 0;
        for (int i = 1; i <= LEN; ++i)
            for (int j = 1; j <= LEN; ++j)
                dp[i][j] = (X[i-1] == Y[j-1]) ? (dp[i-1][j-1] + 1) : std::max(dp[i-1][j], dp[i][j-1]);
        std::vector<std::pair<int,int>> path;
        int i = LEN, j = LEN;
        while (i > 0 || j > 0) {
            if (i > 0 && dp[i][j] == dp[i-1][j]) { path.push_back({0, X[i-1]}); --i; }
            else if (j > 0 && dp[i][j] == dp[i][j-1]) { path.push_back({1, Y[j-1]}); --j; }
            else { path.push_back({2, X[i-1]}); --i; --j; }
        }
        std::reverse(path.begin(), path.end());
        while (!path.empty() && path.back().first != 2) path.pop_back();
        if (path.empty()) continue;

        Node cur{};
        for (int t = 0; t < HX; ++t) cur.x[t] = PAD;
        for (int t = 0; t < HY; ++t) cur.y[t] = PAD;
        for (auto [tp, ch] : path) {
            Node nxt{};
            if (!advance_unlabeled(cur, tp, ch, nxt)) return false;
            cur = nxt;
            if (tp == 2) total_matches++;
        }
    }
    printf("[Verifier 2 - Exact __int128] Covering audit PASSED: %d random pairs (%llu matches), 0 rejections.\n",
           ntrials, (unsigned long long)total_matches);
    return true;
}

struct HashSet64 {
    std::vector<uint64_t> tbl;
    uint64_t mask = 0;
    static constexpr uint64_t EMP = ~0ULL;
    void init(size_t pow2) { tbl.assign(pow2, EMP); mask = pow2 - 1; }
    static uint64_t h(uint64_t x) {
        /* Independent splitmix-like hash with different constants */
        x += 0x9e3779b97f4a7c15ULL;
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
    bool insert(uint64_t key) {
        uint64_t p = h(key) & mask;
        for (;;) {
            if (tbl[p] == EMP) { tbl[p] = key; return true; }
            if (tbl[p] == key) return false;
            p = (p + 1) & mask;
        }
    }
};

} // namespace v2

int main(int argc, char** argv) {
    if (argc < 9) {
        fprintf(stderr, "Usage: %s <hx> <hy> <hash_exp> <P_Z> <Q_Z> <P_L> <Q_L> <witness.u32> [--dump-sample file] [--corrupt-v idx val] [--corrupt-edge u]\n", argv[0]);
        return 2;
    }
    v2::HX = atoi(argv[1]);
    v2::HY = atoi(argv[2]);
    int hash_exp = atoi(argv[3]);
    int64_t P_Z = atoll(argv[4]);
    int64_t Q_Z = atoll(argv[5]);
    int64_t P_L = atoll(argv[6]);
    int64_t Q_L = atoll(argv[7]);
    const char* wpath = argv[8];

    const char* sample_path = nullptr;
    int64_t corrupt_v_idx = -1;
    uint32_t corrupt_v_val = 0;
    int64_t corrupt_edge_u = -1;
    for (int i = 9; i < argc; ++i) {
        if (strcmp(argv[i], "--dump-sample") == 0 && i + 1 < argc) sample_path = argv[++i];
        else if (strcmp(argv[i], "--corrupt-v") == 0 && i + 2 < argc) {
            corrupt_v_idx = atoll(argv[++i]);
            corrupt_v_val = (uint32_t)strtoul(argv[++i], nullptr, 10);
        } else if (strcmp(argv[i], "--corrupt-edge") == 0 && i + 1 < argc) {
            corrupt_edge_u = atoll(argv[++i]);
        }
    }

    if (P_Z <= 0 || Q_Z <= 0 || 4 * P_Z >= Q_Z) {
        fprintf(stderr, "REJECT: invalid z = %lld/%lld\n", (long long)P_Z, (long long)Q_Z);
        return 1;
    }
    if (P_L <= 0 || Q_L <= 0 || P_L >= Q_L) {
        fprintf(stderr, "REJECT: invalid lam = %lld/%lld\n", (long long)P_L, (long long)Q_L);
        return 1;
    }

    if (!v2::covering_audit(100000)) {
        fprintf(stderr, "REJECT: covering audit failed!\n");
        return 1;
    }

    printf("[Verifier 2 - Exact __int128] Rebuilding S**_(%d,%d) independently...\n", v2::HX, v2::HY);
    fflush(stdout);

    v2::HashSet64 hset;
    hset.init(1ULL << hash_exp);
    std::vector<uint64_t> keys;
    keys.reserve(1ULL << (hash_exp - 2));

    v2::Node start{};
    for (int i = 0; i < v2::HX; ++i) start.x[i] = v2::PAD;
    for (int i = 0; i < v2::HY; ++i) start.y[i] = v2::PAD;
    uint64_t skey = v2::to_key(start);
    hset.insert(skey);
    keys.push_back(skey);

    v2::EdgeOut eo[16];
    size_t nopad = 0;
    for (size_t u = 0; u < keys.size(); ++u) {
        v2::Node st = v2::from_key(keys[u]);
        if (!v2::is_padded(st)) nopad++;
        int nt = v2::expand_canon(st, eo);
        for (int j = 0; j < nt; ++j) {
            if (hset.insert(eo[j].key)) keys.push_back(eo[j].key);
        }
    }
    hset.tbl.clear(); hset.tbl.shrink_to_fit();

    std::sort(keys.begin(), keys.end());
    size_t N = keys.size();
    if (!std::binary_search(keys.begin(), keys.end(), skey)) {
        fprintf(stderr, "REJECT: start state missing!\n");
        return 1;
    }

    if (sample_path) {
        FILE* fs = fopen(sample_path, "w");
        if (!fs) { perror("fopen sample"); return 2; }
        std::mt19937_64 rng(123456789ULL);
        int nsamp = (int)std::min<size_t>(5000, N);
        fprintf(fs, "%d %d %d\n", v2::HX, v2::HY, nsamp);
        for (int s = 0; s < nsamp; ++s) {
            size_t idx = (nsamp == (int)N) ? (size_t)s : (rng() % N);
            v2::Node st = v2::from_key(keys[idx]);
            int nt = v2::expand_canon(st, eo);
            fprintf(fs, "%llu %d", (unsigned long long)keys[idx], nt);
            for (int j = 0; j < nt; ++j) {
                fprintf(fs, " %llu:%u", (unsigned long long)eo[j].key, (unsigned)eo[j].diag);
            }
            fprintf(fs, "\n");
        }
        fclose(fs);
        printf("[Verifier 2] Dumped %d sampled states to %s for Python cross-check.\n", nsamp, sample_path);
    }

    FILE* fw = fopen(wpath, "rb");
    if (!fw) { perror("REJECT: fopen witness"); return 1; }
    fseek(fw, 0, SEEK_END);
    long fsz = ftell(fw);
    fseek(fw, 0, SEEK_SET);
    if (fsz != (long)(N * sizeof(uint32_t))) {
        fprintf(stderr, "REJECT: witness size mismatch (%ld vs %zu)\n", fsz, N * sizeof(uint32_t));
        fclose(fw);
        return 1;
    }
    std::vector<uint32_t> V(N);
    if (fread(V.data(), sizeof(uint32_t), N, fw) != N) {
        fprintf(stderr, "REJECT: short read witness\n");
        fclose(fw);
        return 1;
    }
    fclose(fw);

    if (corrupt_v_idx >= 0 && (size_t)corrupt_v_idx < N) {
        printf("[Verifier 2] NEGATIVE CONTROL: corrupting V[%lld] from %u to %u\n",
               (long long)corrupt_v_idx, V[corrupt_v_idx], corrupt_v_val);
        V[corrupt_v_idx] = corrupt_v_val;
    }

    uint32_t vmin = ~0u, vmax = 0;
    for (size_t u = 0; u < N; ++u) {
        if (V[u] == 0 || V[u] > (1u << 31)) {
            fprintf(stderr, "REJECT: V[%zu] = %u out of valid positive range [1, 2^31]\n", u, V[u]);
            return 1;
        }
        if (V[u] < vmin) vmin = V[u];
        if (V[u] > vmax) vmax = V[u];
    }

    /* Exact __int128 coefficients (ZERO floating point!) */
    const __int128 cB   = (__int128)P_Z * Q_Z * P_L;
    const __int128 cC   = (__int128)P_Z * P_Z * Q_L;
    const __int128 cRHS = (__int128)Q_Z * Q_Z * P_L;

    std::thread th[v2::NT];
    size_t t_viol[v2::NT] = {0}, t_miss[v2::NT] = {0};
    uint64_t t_edges[v2::NT] = {0};
    int64_t t_min_pl_np[v2::NT] = {Q_L, Q_L, Q_L, Q_L};
    int64_t t_max_pl_all[v2::NT] = {0, 0, 0, 0};

    for (int t = 0; t < v2::NT; ++t) {
        size_t beg = (N * (size_t)t) / v2::NT;
        size_t end = (N * (size_t)(t + 1)) / v2::NT;
        th[t] = std::thread([&, t, beg, end]() {
            v2::EdgeOut leo[16];
            size_t viol = 0, miss = 0;
            uint64_t ec = 0;
            int64_t lmin = Q_L, lmax = 0;
            for (size_t u = beg; u < end; ++u) {
                v2::Node st = v2::from_key(keys[u]);
                int nt = v2::expand_canon(st, leo);
                ec += (uint64_t)nt;
                uint64_t sumB = 0, sumC = 0;
                for (int j = 0; j < nt; ++j) {
                    auto it = std::lower_bound(keys.begin(), keys.end(), leo[j].key);
                    if (it == keys.end() || *it != leo[j].key) { miss++; continue; }
                    uint32_t vj = V[(size_t)(it - keys.begin())];
                    if (leo[j].diag) sumC += vj; else sumB += vj;
                }
                if ((int64_t)u == corrupt_edge_u) {
                    sumC += V[u];
                }
                __int128 lhs = cB * (__int128)sumB + cC * (__int128)sumC;
                __int128 rhs = cRHS * (__int128)V[u];
                if (lhs > rhs) viol++;

                __int128 den = (__int128)Q_Z * Q_Z * V[u] - (__int128)P_Z * Q_Z * sumB;
                if (den > 0) {
                    __int128 num = (__int128)P_Z * P_Z * sumC * Q_L;
                    int64_t req_hi = (int64_t)((num + den - 1) / den);
                    if (req_hi > lmax) lmax = req_hi;
                    if (!v2::is_padded(st)) {
                        int64_t req_lo = (int64_t)(num / den);
                        if (req_lo < lmin) lmin = req_lo;
                    }
                } else {
                    viol++;
                }
            }
            t_viol[t] = viol; t_miss[t] = miss; t_edges[t] = ec;
            t_min_pl_np[t] = lmin; t_max_pl_all[t] = lmax;
        });
    }
    for (int t = 0; t < v2::NT; ++t) th[t].join();

    size_t total_viol = 0, total_miss = 0;
    uint64_t total_edges = 0;
    int64_t exact_pl_max = 0, exact_pl_min = Q_L;
    for (int t = 0; t < v2::NT; ++t) {
        total_viol += t_viol[t];
        total_miss += t_miss[t];
        total_edges += t_edges[t];
        if (t_max_pl_all[t] > exact_pl_max) exact_pl_max = t_max_pl_all[t];
        if (t_min_pl_np[t] < exact_pl_min) exact_pl_min = t_min_pl_np[t];
    }

    if (total_miss != 0) {
        fprintf(stderr, "REJECT: %zu missing transitions!\n", total_miss);
        return 1;
    }
    if (total_viol != 0) {
        fprintf(stderr, "REJECT: %zu states violated exact __int128 inequality (needed P_L >= %lld, got %lld)!\n",
                total_viol, (long long)exact_pl_max, (long long)P_L);
        return 1;
    }

    printf("[Verifier 2 - Exact __int128] CERTIFIED!\n");
    printf("  N=%zu (nopad=%zu) edges=%llu V in [%u, %u] violations=0\n",
           N, nopad, (unsigned long long)total_edges, vmin, vmax);
    printf("  Exact __int128 lambda bracket: [%lld/%lld, %lld/%lld] (verified at %lld/%lld)\n",
           (long long)exact_pl_min, (long long)Q_L,
           (long long)exact_pl_max, (long long)Q_L,
           (long long)P_L, (long long)Q_L);
    return 0;
}
