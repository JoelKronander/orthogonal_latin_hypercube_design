// Exhaustive exact verification that no OLH(12, 9) exists, proving k*(12) = 8
// (together with designs/olh12_8.txt).
//
// Mathematical reduction (2x-centred levels {-11, -9, ..., 9, 11}, column norm S = 572):
//   1. Let H = (3*(572 I_12 - X X^T) - 143 J_12) / 2.  Every entry of X is odd, so ||r_i||^2 == 1 (mod 8)
//      and r_i . r_j is odd, making H a rank-2 PSD integer matrix with H * 1 = 0, H^2 = 858 H,
//      H_{ii} == 5 (mod 12), H_{ii} <= 773 (from ||r_i||^2 >= 9), and H_{ij} == 2 (mod 3) for all i, j.
//   2. Writing H = V^T V (V in R^{2x12}, V V^T = 858 I_2), the columns of V generate a discrete rank-2
//      lattice L in R^2.  Choosing a Lagrange-Gauss reduced Z-basis B of L gives H = C^T G C with
//      C in Z^{2x12}, C*1 = 0, C*X = 0, G = g G_0 in Z^{2x2} positive definite, and C C^T = 858 G^{-1}.
//   3. From det([1, X, C^T])^2 = 12 * 572^9 * det(C C^T), sqfree(det G_0) = 429.  Since (g det G_0) | 858
//      and H_{ii} is odd, g = 1 and det G_0 = 429.
//   4. Of all 16 reduced primitive binary quadratic forms of determinant 429 (verified below), mod-4 and
//      mod-3 congruences leave only 2 forms up to GL_2(Z):
//        Form 1: G = [[5, 1], [1, 86]],   C C^T = [[172, -2], [-2, 10]]  -> 51 complement matrices C
//        Form 2: G = [[17, 8], [8, 29]],  C C^T = [[58, -16], [-16, 34]] -> 61 complement matrices C
//   5. For each of the 112 matrices C = [x; y], we enumerate ALL permutations c of {-11,-9,...,11}
//      (1 rep per {+c, -c}, c[0] > 0) satisfying c.x = 0, c.y = 0, and c[i]^2 <= R2[i] - 8 using exact
//      6+6 meet-in-the-middle.  We then apply lossless Aut(C) x {+1, -1} orbit reduction with exact
//      row-norm R2[i] cutoff and exact 64-bit bitset 8-clique search in every orbit neighborhood.
//      All 112 cases yield 0 solutions.
//
// Compile (Apple Silicon / ARMv8.2+):
//   c++ -O3 -std=c++17 -march=armv8.2-a+dotprod -pthread olh12_9_check.cpp -o olh12_9_check
// Compile (portable x86_64 / any architecture):
//   c++ -O3 -std=c++17 -pthread olh12_9_check.cpp -o olh12_9_check
// Usage:
//   ./olh12_9_check          (full 112-case proof, ~2.5 min on 12 ARM cores)
//   ./olh12_9_check --audit  (runs brute-force MITM check + positive-witness recovery of olh12_8.txt, ~3s)
//   ./olh12_9_check <idx>    (runs only case <idx> in 0..111)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <cassert>
#include <numeric>
#include <vector>
#include <array>
#include <set>
#include <algorithm>
#include <thread>
#include <atomic>
#include <chrono>
#if defined(__ARM_FEATURE_DOTPROD)
#include <arm_neon.h>
#endif
using namespace std;

struct CMat {
    int form;
    array<int, 12> x, y, r2, max_abs;
};

static int gcd_int(int a, int b) {
    a = abs(a); b = abs(b);
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}

static void verify_det429_forms() {
    const int D0 = 429;
    int total_forms = 0, valid_forms = 0;
    vector<array<int, 3>> valids;
    int pmax = (int)sqrt(4.0 * D0 / 3.0) + 2;
    for (int p = 1; p <= pmax; p++) {
        for (int q = -(p / 2); q <= p / 2; q++) {
            if ((D0 + q * q) % p != 0) continue;
            int r = (D0 + q * q) / p;
            if (r < p) continue;
            if (abs(2 * q) == p && q < 0) continue;
            if (p == r && q < 0) continue;
            if (gcd_int(gcd_int(p, q), r) != 1) continue;
            total_forms++;
            int ok4_nz = 0;
            for (int x = 0; x <= 1; x++)
                for (int y = 0; y <= 1; y++)
                    if ((x || y) && (((p * x * x + 2 * q * x * y + r * y * y) % 4 + 4) % 4 == 1))
                        ok4_nz++;
            bool hit2_mod3 = false;
            for (int x = 0; x < 3; x++)
                for (int y = 0; y < 3; y++)
                    if (((p * x * x + 2 * q * x * y + r * y * y) % 3 + 3) % 3 == 2)
                        hit2_mod3 = true;
            if (ok4_nz >= 2 && hit2_mod3) {
                valid_forms++;
                valids.push_back({p, q, r});
            }
        }
    }
    assert(total_forms == 16 && valid_forms == 4); // (5, +-1, 86) and (17, +-8, 29) -> 2 up to GL_2(Z)
    printf("Verified all %d reduced primitive forms of det 429: only 2 survive up to GL_2(Z): (5,1,86) and (17,8,29).\n",
           total_forms);
}

static vector<CMat> generate_all_112() {
    vector<CMat> out;
    auto finalize = [](CMat &cm) {
        for (int i = 0; i < 12; i++) {
            int H = (cm.form == 1)
                ? (5 * cm.x[i] * cm.x[i] + 2 * cm.x[i] * cm.y[i] + 86 * cm.y[i] * cm.y[i])
                : (17 * cm.x[i] * cm.x[i] + 16 * cm.x[i] * cm.y[i] + 29 * cm.y[i] * cm.y[i]);
            assert((2 * H + 143) % 3 == 0);
            int r2 = 572 - (2 * H + 143) / 3;
            assert(r2 >= 9);
            cm.r2[i] = r2;
            int ma = (int)sqrt((double)(r2 - 8));
            if (ma > 11) ma = 11;
            cm.max_abs[i] = ma;
        }
    };

    // Form 1: G = [[5, 1], [1, 86]], C C^T = [[172, -2], [-2, 10]], x_i odd, x_i - y_i == 1 (mod 3)
    set<array<int, 12>> all_ys;
    {
        array<int, 12> cur{};
        auto gen_y = [&](auto &&self, int idx, int rem_sq, int cur_sum, int max_v) -> void {
            if (idx == 12) {
                if (rem_sq == 0 && cur_sum == 0) {
                    all_ys.insert(cur);
                    array<int, 12> neg;
                    for (int i = 0; i < 12; i++) neg[i] = -cur[11 - i];
                    all_ys.insert(neg);
                }
                return;
            }
            int rem = 12 - idx;
            if (rem_sq < 0 || cur_sum * cur_sum > rem * rem_sq) return;
            int lim = (int)sqrt((double)rem_sq);
            for (int v = min(max_v, lim); v >= -lim; v--) {
                cur[idx] = v;
                self(self, idx + 1, rem_sq - v * v, cur_sum + v, v);
            }
        };
        gen_y(gen_y, 0, 10, 0, 3);
    }
    int cnt1 = 0;
    for (const auto &y : all_ys) {
        vector<int> allowed[12];
        for (int i = 0; i < 12; i++) {
            for (int x = -15; x <= 15; x += 2) {
                if (((x - y[i]) % 3 + 3) % 3 != 1) continue;
                if (5 * x * x + 2 * x * y[i] + 86 * y[i] * y[i] <= 773) allowed[i].push_back(x);
            }
        }
        int min_sq[13] = {}, max_sq[13] = {}, min_s[13] = {}, max_s[13] = {}, min_d[13] = {}, max_d[13] = {};
        bool ok = true;
        for (int i = 11; i >= 0; i--) {
            if (allowed[i].empty()) { ok = false; break; }
            int nsq = 1e9, xsq = -1e9, ns = 1e9, xs = -1e9, nd = 1e9, xd = -1e9;
            for (int x : allowed[i]) {
                nsq = min(nsq, x * x); xsq = max(xsq, x * x);
                ns = min(ns, x); xs = max(xs, x);
                nd = min(nd, x * y[i]); xd = max(xd, x * y[i]);
            }
            min_sq[i] = min_sq[i + 1] + nsq; max_sq[i] = max_sq[i + 1] + xsq;
            min_s[i] = min_s[i + 1] + ns; max_s[i] = max_s[i + 1] + xs;
            min_d[i] = min_d[i + 1] + nd; max_d[i] = max_d[i + 1] + xd;
        }
        if (!ok) continue;
        array<int, 12> cur{};
        auto dfs = [&](auto &&self, int i, int sq, int s, int d) -> void {
            if (sq + min_sq[i] > 172 || sq + max_sq[i] < 172) return;
            if (s + min_s[i] > 0 || s + max_s[i] < 0) return;
            if (d + min_d[i] > -2 || d + max_d[i] < -2) return;
            if (i == 12) {
                CMat cm{1, cur, y, {}, {}};
                finalize(cm);
                out.push_back(cm);
                cnt1++;
                return;
            }
            for (int x : allowed[i]) {
                if (i > 0 && y[i] == y[i - 1] && x > cur[i - 1]) continue;
                cur[i] = x;
                self(self, i + 1, sq + x * x, s + x, d + x * y[i]);
            }
        };
        dfs(dfs, 0, 0, 0, 0);
    }

    // Form 2: G = [[17, 8], [8, 29]], C C^T = [[58, -16], [-16, 34]], unique z = x + y = (-5, -5, 1^10)
    int cnt2 = 0;
    const int Z[12] = {-5, -5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
    for (int y0 = -6; y0 <= 6; y0++) {
        int y1 = -3 - y0;
        if (y1 < y0) continue;
        int rem_sq = 34 - y0 * y0 - y1 * y1;
        if (rem_sq < 0) continue;
        int x0 = -5 - y0, x1 = -5 - y1;
        if (17 * x0 * x0 + 16 * x0 * y0 + 29 * y0 * y0 > 773) continue;
        if (17 * x1 * x1 + 16 * x1 * y1 + 29 * y1 * y1 > 773) continue;
        array<int, 12> y{};
        y[0] = y0; y[1] = y1;
        auto gen_tail = [&](auto &&self, int idx, int rsq, int rsum, int max_v) -> void {
            if (idx == 12) {
                if (rsq == 0 && rsum == 0) {
                    array<int, 12> x{};
                    for (int i = 0; i < 12; i++) {
                        x[i] = Z[i] - y[i];
                        if (17 * x[i] * x[i] + 16 * x[i] * y[i] + 29 * y[i] * y[i] > 773) return;
                    }
                    CMat cm{2, x, y, {}, {}};
                    finalize(cm);
                    out.push_back(cm);
                    cnt2++;
                }
                return;
            }
            int rem = 12 - idx;
            if (rsq < 0 || rsum * rsum > rem * rsq) return;
            int lim = (int)sqrt((double)rsq);
            for (int v = min(max_v, lim); v >= -lim; v--) {
                y[idx] = v;
                self(self, idx + 1, rsq - v * v, rsum - v, v);
            }
        };
        gen_tail(gen_tail, 2, rem_sq, 3, 6);
    }
    assert(cnt1 == 51 && cnt2 == 61);
    return out;
}

struct alignas(16) Col {
    int8_t v[16];
    bool operator<(const Col &o) const { return memcmp(v, o.v, 12) < 0; }
    bool operator==(const Col &o) const { return memcmp(v, o.v, 12) == 0; }
};

static inline bool is_orth_scalar(const Col &a, const Col &b) {
    int s = (int)a.v[0]*b.v[0] + (int)a.v[1]*b.v[1] + (int)a.v[2]*b.v[2] + (int)a.v[3]*b.v[3]
          + (int)a.v[4]*b.v[4] + (int)a.v[5]*b.v[5] + (int)a.v[6]*b.v[6] + (int)a.v[7]*b.v[7]
          + (int)a.v[8]*b.v[8] + (int)a.v[9]*b.v[9] + (int)a.v[10]*b.v[10] + (int)a.v[11]*b.v[11];
    return s == 0;
}

#if defined(__ARM_FEATURE_DOTPROD)
static inline uint32_t orth4_mask(const Col &a, const Col *b) {
    int8x16_t va = vld1q_s8(a.v);
    int32x4_t z = vdupq_n_s32(0);
    int32x4_t d0 = vdotq_s32(z, va, vld1q_s8(b[0].v));
    int32x4_t d1 = vdotq_s32(z, va, vld1q_s8(b[1].v));
    int32x4_t d2 = vdotq_s32(z, va, vld1q_s8(b[2].v));
    int32x4_t d3 = vdotq_s32(z, va, vld1q_s8(b[3].v));
    int32x4_t sums = vpaddq_s32(vpaddq_s32(d0, d1), vpaddq_s32(d2, d3));
    uint32x4_t eq = vceqzq_s32(sums);
    static const uint32_t bitw[4] = {1, 2, 4, 8};
    return vaddvq_u32(vandq_u32(eq, vld1q_u32(bitw)));
}
static inline bool is_orth_one(const Col &a, const Col &b) {
    return vaddvq_s32(vdotq_s32(vdupq_n_s32(0), vld1q_s8(a.v), vld1q_s8(b.v))) == 0;
}
#else
static inline uint32_t orth4_mask(const Col &a, const Col *b) {
    return (uint32_t)is_orth_scalar(a, b[0])
         | ((uint32_t)is_orth_scalar(a, b[1]) << 1)
         | ((uint32_t)is_orth_scalar(a, b[2]) << 2)
         | ((uint32_t)is_orth_scalar(a, b[3]) << 3);
}
static inline bool is_orth_one(const Col &a, const Col &b) {
    return is_orth_scalar(a, b);
}
#endif

static vector<Col> enum_cols_mitm(const CMat &cm) {
    static const int LV[12] = {-11, -9, -7, -5, -3, -1, 1, 3, 5, 7, 9, 11};
    struct Half { uint64_t key; int8_t v[6]; };
    static int mask_to_id[4096];
    static vector<int> masks6;
    static bool inited = false;
    if (!inited) {
        inited = true;
        memset(mask_to_id, -1, sizeof(mask_to_id));
        for (int m = 0; m < 4096; m++)
            if (__builtin_popcount(m) == 6) { mask_to_id[m] = (int)masks6.size(); masks6.push_back(m); }
    }
    auto make_key = [](int dx, int dy) -> uint64_t {
        return ((uint64_t)(uint32_t)(dx + 32768) << 20) | (uint64_t)(uint32_t)(dy + 32768);
    };

    vector<vector<Half>> right(924);
    for (int id = 0; id < 924; id++) {
        int m = masks6[id], vals[6], p = 0;
        for (int b = 0; b < 12; b++) if ((m >> b) & 1) vals[p++] = LV[b];
        int perm[6] = {0, 1, 2, 3, 4, 5};
        do {
            bool ok = true; int dx = 0, dy = 0; Half h;
            for (int k = 0; k < 6; k++) {
                int z = vals[perm[k]];
                if (abs(z) > cm.max_abs[6 + k]) { ok = false; break; }
                h.v[k] = (int8_t)z; dx += z * cm.x[6 + k]; dy += z * cm.y[6 + k];
            }
            if (!ok) continue;
            h.key = make_key(dx, dy); right[id].push_back(h);
        } while (next_permutation(perm, perm + 6));
        sort(right[id].begin(), right[id].end(), [](const Half &a, const Half &b){ return a.key < b.key; });
    }

    vector<Col> out;
    for (int id = 0; id < 924; id++) {
        int m = masks6[id], rid = mask_to_id[4095 ^ m];
        const auto &rvec = right[rid]; if (rvec.empty()) continue;
        int vals[6], p = 0;
        for (int b = 0; b < 12; b++) if ((m >> b) & 1) vals[p++] = LV[b];
        int perm[6] = {0, 1, 2, 3, 4, 5};
        do {
            if (vals[perm[0]] < 0) continue;
            bool ok = true; int dx = 0, dy = 0;
            for (int k = 0; k < 6; k++) {
                int z = vals[perm[k]];
                if (abs(z) > cm.max_abs[k]) { ok = false; break; }
                dx += z * cm.x[k]; dy += z * cm.y[k];
            }
            if (!ok) continue;
            uint64_t need = make_key(-dx, -dy);
            auto it = lower_bound(rvec.begin(), rvec.end(), need, [](const Half &h, uint64_t val){ return h.key < val; });
            while (it != rvec.end() && it->key == need) {
                Col C{}; for (int k = 0; k < 6; k++) C.v[k] = (int8_t)vals[perm[k]];
                memcpy(C.v + 6, it->v, 6);
                out.push_back(C); ++it;
            }
        } while (next_permutation(perm, perm + 6));
    }
    return out;
}

static vector<vector<int>> get_all_row_groups(const CMat &cm) {
    vector<vector<int>> grps;
    bool vis[12] = {};
    for (int i = 0; i < 12; i++) {
        if (vis[i]) continue;
        vector<int> g;
        for (int j = i; j < 12; j++)
            if (cm.x[j] == cm.x[i] && cm.y[j] == cm.y[i]) { vis[j] = true; g.push_back(j); }
        grps.push_back(g);
    }
    return grps;
}

static Col canonicalize_col(const Col &c, const vector<vector<int>> &grps) {
    auto sort_g = [&](Col a) {
        for (const auto &g : grps) {
            if (g.size() <= 1) continue;
            int8_t tmp[12];
            int k = (int)g.size();
            for (int i = 0; i < k; i++) tmp[i] = a.v[g[i]];
            sort(tmp, tmp + k);
            for (int i = 0; i < k; i++) a.v[g[i]] = tmp[i];
        }
        return a;
    };
    Col neg{};
    for (int i = 0; i < 12; i++) neg.v[i] = -c.v[i];
    Col s1 = sort_g(c), s2 = sort_g(neg);
    return (s1 < s2) ? s1 : s2;
}

// Exact search for a `target_rem`-clique in `nb` whose squared entries sum to `rem_r2_init`.
static void search_clique_exact(const vector<Col> &nb, int target_rem,
                                const array<int, 12> &rem_r2_init, vector<vector<int>> &found) {
    int M = (int)nb.size();
    if (M < target_rem) return;
    int W = (M + 63) / 64;
    vector<uint64_t> cbits((size_t)M * W, 0);
    const Col *ptr = nb.data();

    for (int i = 0; i < M; i++) {
        uint64_t *bi = &cbits[(size_t)i * W];
        int j = i + 1;
        for (; j + 3 < M; j += 4) {
            uint32_t m = orth4_mask(ptr[i], ptr + j);
            if (m) {
                if (m & 1) bi[(j + 0) >> 6] |= (1ULL << ((j + 0) & 63));
                if (m & 2) bi[(j + 1) >> 6] |= (1ULL << ((j + 1) & 63));
                if (m & 4) bi[(j + 2) >> 6] |= (1ULL << ((j + 2) & 63));
                if (m & 8) bi[(j + 3) >> 6] |= (1ULL << ((j + 3) & 63));
            }
        }
        for (; j < M; j++)
            if (is_orth_one(ptr[i], ptr[j])) bi[j >> 6] |= (1ULL << (j & 63));
    }

    vector<array<uint8_t, 12>> csq(M);
    for (int i = 0; i < M; i++)
        for (int r = 0; r < 12; r++)
            csq[i][r] = (uint8_t)(ptr[i].v[r] * ptr[i].v[r]);

    int stk[12];
    vector<vector<uint64_t>> cand_buf(target_rem + 1, vector<uint64_t>(W));

    auto rec = [&](auto &&self, int depth, int n_cands, const array<int, 12> &rr2) -> void {
        if (depth == target_rem) {
            for (int r = 0; r < 12; r++) if (rr2[r] != 0) return;
            found.emplace_back(stk, stk + target_rem);
            return;
        }
        int need = target_rem - depth;
        if (n_cands < need) return;
        const auto &cur = cand_buf[depth];
        auto &nxt = cand_buf[depth + 1];
        int rem_av = n_cands;
        for (int w = 0; w < W; w++) {
            uint64_t word = cur[w];
            while (word) {
                if (rem_av < need) return;
                int b = __builtin_ctzll(word);
                word &= word - 1;
                rem_av--;
                int u = (w << 6) + b;

                array<int, 12> nr2;
                int la = need - 1;
                int max_rem = la * 121;
                bool rok = true;
                for (int r = 0; r < 12; r++) {
                    int v = rr2[r] - csq[u][r];
                    if (v < la || v > max_rem) { rok = false; break; }
                    nr2[r] = v;
                }
                if (!rok) continue;

                const uint64_t *bu = &cbits[(size_t)u * W];
                int cnt = 0;
                for (int k = w; k < W; k++) {
                    uint64_t inter = cur[k] & bu[k];
                    nxt[k] = inter;
                    cnt += __builtin_popcountll(inter);
                }
                for (int k = 0; k < w; k++) nxt[k] = 0;
                if (cnt >= la) {
                    stk[depth] = u;
                    self(self, depth + 1, cnt, nr2);
                }
            }
        }
    };

    for (int i = 0; i < M; i++) {
        const uint64_t *bi = &cbits[(size_t)i * W];
        int cnt = 0;
        for (int w = (i >> 6); w < W; w++) { cand_buf[1][w] = bi[w]; cnt += __builtin_popcountll(bi[w]); }
        if (cnt < target_rem - 1) continue;
        for (int w = 0; w < (i >> 6); w++) cand_buf[1][w] = 0;
        array<int, 12> nr2;
        bool rok = true;
        int la = target_rem - 1;
        for (int r = 0; r < 12; r++) {
            int v = rem_r2_init[r] - csq[i][r];
            if (v < la || v > la * 121) { rok = false; break; }
            nr2[r] = v;
        }
        if (rok) { stk[0] = i; rec(rec, 1, cnt, nr2); }
    }
}

static void run_audit(const vector<CMat> &cmats) {
    // Audit 1: Brute-force DFS (no MITM) vs MITM on idx=51
    const CMat &cm51 = cmats[51];
    auto cols51 = enum_cols_mitm(cm51);
    static const int LV[12] = {-11, -9, -7, -5, -3, -1, 1, 3, 5, 7, 9, 11};
    int rmx[13] = {}, rmy[13] = {};
    for (int i = 11; i >= 0; i--) {
        rmx[i] = rmx[i + 1] + 11 * abs(cm51.x[i]);
        rmy[i] = rmy[i + 1] + 11 * abs(cm51.y[i]);
    }
    size_t brute_cnt = 0;
    auto dfs = [&](auto &&self, int pos, int used, int dx, int dy) -> void {
        if (abs(dx) > rmx[pos] || abs(dy) > rmy[pos]) return;
        if (pos == 12) { if (dx == 0 && dy == 0) brute_cnt++; return; }
        for (int b = (pos == 0 ? 6 : 0); b < 12; b++) {
            if ((used >> b) & 1) continue;
            int z = LV[b];
            if (abs(z) > cm51.max_abs[pos]) continue;
            self(self, pos + 1, used | (1 << b), dx + z * cm51.x[pos], dy + z * cm51.y[pos]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    printf("Audit 1 (idx=51 zero-MITM DFS vs MITM): %zu == %zu\n", brute_cnt, cols51.size());
    assert(brute_cnt == cols51.size());

    // Audit 2: End-to-end positive witness recovery of designs/olh12_8.txt from a 2D slice of its complement
    CMat cw;
    cw.form = 0;
    cw.x = {-3, -1, 3, 6, -3, 4, -4, -6, 1, 3, 0, 0};
    cw.y = {-4, 1, 2, 7, -5, 7, 0, -11, -1, 0, 0, 4};
    cw.r2 = {440, 392, 448, 208, 400, 416, 272, 240, 488, 368, 496, 408};
    for (int i = 0; i < 12; i++) cw.max_abs[i] = min(11, (int)sqrt((double)(cw.r2[i] - 7)));
    auto cols = enum_cols_mitm(cw);
    vector<Col> sc;
    int Ugood = 0;
    for (int pass = 0; pass < 2; pass++)
        for (const auto &c : cols)
            if ((abs((int)c.v[10]) >= 9) == (pass == 0)) { sc.push_back(c); if (pass == 0) Ugood++; }
    int found8 = 0;
    for (int oid = 0; oid < Ugood; oid++) {
        const Col &c0 = sc[oid];
        array<int, 12> rr2; int mc2[12]; bool ok0 = true;
        for (int r = 0; r < 12; r++) {
            int v = cw.r2[r] - (int)c0.v[r] * c0.v[r];
            if (v < 7 || v > 7 * 121) { ok0 = false; break; }
            rr2[r] = v; mc2[r] = v - 6;
        }
        if (!ok0) continue;
        vector<Col> nb;
        for (size_t i = oid + 1; i < sc.size(); i++) {
            if (!is_orth_one(c0, sc[i])) continue;
            bool rok = true;
            for (int r = 0; r < 12; r++) if ((int)sc[i].v[r] * sc[i].v[r] > mc2[r]) { rok = false; break; }
            if (rok) nb.push_back(sc[i]);
        }
        vector<vector<int>> f7;
        search_clique_exact(nb, 7, rr2, f7);
        found8 += (int)f7.size();
    }
    printf("Audit 2 (positive witness recovery of designs/olh12_8.txt): recovered %d exact OLH(12, 8)!\n", found8);
    assert(found8 >= 1);
    printf("ALL AUDITS PASSED.\n");
}

int main(int argc, char **argv) {
    auto t0 = chrono::steady_clock::now();
    verify_det429_forms();
    auto cmats = generate_all_112();
    int total = (int)cmats.size();

    if (argc > 1 && strcmp(argv[1], "--audit") == 0) {
        run_audit(cmats);
        return 0;
    }
    int only_idx = (argc > 1) ? atoi(argv[1]) : -1;
    printf("Loaded all %d complement matrices C (51 Form-1 + 61 Form-2). Running exact OLH(12, 9) search...\n", total);
    fflush(stdout);

    vector<int> tasks;
    if (only_idx >= 0) {
        tasks.push_back(only_idx);
    } else {
        for (int i = 0; i < total; i++) tasks.push_back(i);
        sort(tasks.begin(), tasks.end(), [&](int a, int b) {
            auto ga = get_all_row_groups(cmats[a]), gb = get_all_row_groups(cmats[b]);
            int64_t sa = 1, sb = 1;
            for (auto &g : ga) for (int k = 2; k <= (int)g.size(); k++) sa *= k;
            for (auto &g : gb) for (int k = 2; k <= (int)g.size(); k++) sb *= k;
            return sa < sb;
        });
    }

    atomic<int> next_pos{0}, done_cnt{0};
    atomic<int64_t> total_found{0};
    int nthreads = (only_idx >= 0) ? 1 : max(1u, thread::hardware_concurrency());

    vector<thread> ths;
    for (int tid = 0; tid < nthreads; tid++) {
        ths.emplace_back([&]() {
            while (true) {
                int pos = next_pos.fetch_add(1);
                if (pos >= (int)tasks.size()) break;
                int idx = tasks[pos];
                auto ts = chrono::steady_clock::now();
                const auto &cm = cmats[idx];
                auto cols = enum_cols_mitm(cm);
                int N = (int)cols.size();
                auto grps = get_all_row_groups(cm);

                struct Item { Col can; int col_idx; };
                vector<Item> items(N);
                for (int i = 0; i < N; i++) items[i] = {canonicalize_col(cols[i], grps), i};
                sort(items.begin(), items.end(), [](const Item &a, const Item &b){ return a.can < b.can; });

                vector<Col> raw_orbits;
                vector<pair<int, int>> raw_ranges;
                for (int i = 0; i < N; ) {
                    int j = i;
                    while (j < N && items[j].can == items[i].can) j++;
                    raw_orbits.push_back(items[i].can);
                    raw_ranges.push_back({i, j});
                    i = j;
                }
                int U = (int)raw_orbits.size();

                // Lossless forced-property predicate: place matching orbits first (0..best_U_good-1)
                vector<uint8_t> best_good(U, 1);
                int best_U_good = U;
                for (const auto &g : grps) {
                    int r2v = cm.r2[g[0]];
                    auto test_pred = [&](auto pred) {
                        vector<uint8_t> gd(U, 0); int cnt = 0;
                        for (int u = 0; u < U; u++) if (pred(raw_orbits[u], g)) { gd[u] = 1; cnt++; }
                        if (cnt < best_U_good) { best_U_good = cnt; best_good = std::move(gd); }
                    };
                    if (r2v > 441) test_pred([](const Col &c, const vector<int> &grp) {
                        for (int r : grp) if (abs((int)c.v[r]) >= 9) return true; return false;
                    });
                    if (r2v < 225) test_pred([](const Col &c, const vector<int> &grp) {
                        for (int r : grp) if (abs((int)c.v[r]) <= 3) return true; return false;
                    });
                    if (r2v < 81) test_pred([](const Col &c, const vector<int> &grp) {
                        for (int r : grp) if (abs((int)c.v[r]) == 1) return true; return false;
                    });
                }

                vector<Col> orbits, sorted_cols;
                vector<int> orb_start;
                orbits.reserve(U); orb_start.reserve(U); sorted_cols.reserve(N);
                for (int pass = 0; pass < 2; pass++) {
                    uint8_t want = (pass == 0) ? 1 : 0;
                    for (int u = 0; u < U; u++) {
                        if (best_good[u] != want) continue;
                        orb_start.push_back((int)sorted_cols.size());
                        orbits.push_back(raw_orbits[u]);
                        for (int k = raw_ranges[u].first; k < raw_ranges[u].second; k++)
                            sorted_cols.push_back(cols[items[k].col_idx]);
                    }
                }
                const Col *sptr = sorted_cols.data();
                int found_here = 0;
                vector<Col> nb; nb.reserve(4096);

                for (int oid = 0; oid < best_U_good; oid++) {
                    const Col &c0 = orbits[oid];
                    array<int, 12> rem_r2; int max_c2[12]; bool ok0 = true;
                    for (int r = 0; r < 12; r++) {
                        int v = cm.r2[r] - (int)c0.v[r] * c0.v[r];
                        if (v < 8 || v > 8 * 121) { ok0 = false; break; }
                        rem_r2[r] = v; max_c2[r] = v - 7;
                    }
                    if (!ok0) continue;

                    nb.clear();
                    int i = orb_start[oid];
                    auto push_if_ok = [&](const Col &c) {
                        for (int r = 0; r < 12; r++) if ((int)c.v[r] * c.v[r] > max_c2[r]) return;
                        nb.push_back(c);
                    };
                    for (; i + 3 < N; i += 4) {
                        uint32_t m = orth4_mask(c0, sptr + i);
                        if (m) {
                            if (m & 1) push_if_ok(sptr[i + 0]);
                            if (m & 2) push_if_ok(sptr[i + 1]);
                            if (m & 4) push_if_ok(sptr[i + 2]);
                            if (m & 8) push_if_ok(sptr[i + 3]);
                        }
                    }
                    for (; i < N; i++) if (is_orth_one(c0, sptr[i])) push_if_ok(sptr[i]);
                    if ((int)nb.size() < 8) continue;

                    vector<vector<int>> f8;
                    search_clique_exact(nb, 8, rem_r2, f8);
                    if (!f8.empty()) {
                        found_here += (int)f8.size();
                        total_found.fetch_add((int64_t)f8.size());
                    }
                }
                double sec = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
                int d = done_cnt.fetch_add(1) + 1;
                printf("[%3d/%zu] idx=%3d (F%d) | N=%6d U=%5d Ugood=%5d clq9=%d | %.2fs\n",
                       d, tasks.size(), idx, cm.form, N, U, best_U_good, found_here, sec);
                fflush(stdout);
            }
        });
    }
    for (auto &th : ths) th.join();

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("\nRESULT (%zu cases, %.2fs): total OLH(12, 9) found = %lld.\n",
           tasks.size(), dt, (long long)total_found.load());
    if (tasks.size() == 112) {
        assert(total_found.load() == 0);
        printf("PROVED: no OLH(12, 9) exists, hence k*(12) = 8.\n");
    }
    return 0;
}
