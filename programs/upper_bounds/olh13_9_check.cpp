// Mass-certified Orthogonal Grassmannian solver for OLH(13, 9) (settling k*(13) in {8, 9}).
//
// Mathematical reduction (centred levels {-6, -5, ..., 6}, column norm S = 182 = 2 * 7 * 13):
//   1. For any two non-proportional Latin columns c_a, c_b of length 13, Cauchy-Schwarz gives
//      |c_a . c_b| < 182.  In particular c_a . c_b = 0 implies c_a . c_b == 0 (mod 13).
//   2. Since every Latin column c satisfies c . 1 = 0 and c . c = 182 == 0 (mod 13), the columns
//      of any OLH(13, k) together with 1 span a totally isotropic subspace of F_13^13 containing 1,
//      which extends to a maximal 6-dimensional totally isotropic subspace U_13 <= F_13^13 (1 in U_13).
//   3. Modulo <1>, U_13 / <1> is a maximal 5D isotropic subspace of the 11D parabolic space Q(10, 13),
//      whose exact cardinality is given by the Orthogonal Grassmannian Mass Formula:
//        |OG(5, 11, F_13)| = (13+1)(13^2+1)(13^3+1)(13^4+1)(13^5+1) = 55,476,773,037,482,720.
//   4. Stage 1 (`--stage1 <out.bin>`) enumerates ALL S_13-orbits of U_13 (pre-seeding all 15
//      prime-order conjugacy classes of S_13 so every |Aut| > 1 orbit is captured immediately, then
//      running parallel Grassmannian BFS/sampling) until the exact orbit-stabilizer mass sum equals
//      MASS13 = 55,476,773,037,482,720, sorts orbits by Latin-line count descending (so enriched
//      orbits are checked first!), and writes a compact 32-byte/orbit binary table with header.
//   5. Stage 2 (`--stage2 <in.bin> --shard S/N --state <dir>`) checks every orbit idx == S (mod N)
//      using an exact lossless 9-clique solver (AVX-512 VNNI+VPOPCNTDQ on x86-64, NEON SMMLA+vcntq
//      on ARM64, portable scalar fallback otherwise), with atomic checkpointing, SIGTERM preemption
//      handling, independent OLH(13, 9) verification & dump if any solution is found, and exact
//      per-shard mass summation.
//
// Compile (ARM64 Apple M-series / Neoverse V2):
//   c++ -O3 -mcpu=native -std=c++17 -pthread olh13_9_check.cpp -o olh13_9_check
// Compile (x86-64 Intel Ice Lake / Zen 4+ AVX-512):
//   c++ -O3 -march=native -std=c++17 -pthread olh13_9_check.cpp -o olh13_9_check
//
// Usage:
//   ./olh13_9_check --audit
//   ./olh13_9_check --bench [N_ORBITS]
//   ./olh13_9_check --stage1 u13_orbits.bin [--threads T]
//   ./olh13_9_check --stage2 u13_orbits.bin --shard S/N --state state_S.txt [--threads T] [--stop-on-find]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <cassert>
#include <csignal>
#include <vector>
#include <array>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <thread>
#include <atomic>
#include <mutex>
#include <chrono>

#if defined(__aarch64__) && defined(__ARM_FEATURE_MATMUL_INT8)
#define USE_NEON_SMMLA 1
#include <arm_neon.h>
#elif defined(__x86_64__) && defined(__AVX512F__) && defined(__AVX512VNNI__) && defined(__AVX512VPOPCNTDQ__)
#define USE_AVX512_VNNI 1
#include <immintrin.h>
#else
#define USE_PORTABLE_FALLBACK 1
#endif

using namespace std;

static constexpr uint64_t FACT13 = 6227020800ULL;
static constexpr uint64_t MASS13 = 14ULL * 170ULL * 2198ULL * 28562ULL * 371294ULL; // 55,476,773,037,482,720
static constexpr uint64_t FILE_MAGIC = 0x313355484C4F5531ULL; // "1UOLHU31"
static int INV13[13];

static atomic<bool> g_stop{false};
static void handle_signal(int) { g_stop.store(true, memory_order_relaxed); }

struct RNG {
    uint64_t s;
    RNG(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next() { uint64_t x = s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return s = x; }
    inline int rint(int n) { return (int)(next() % (uint64_t)n); }
};

using Mat6x13 = array<int8_t, 78>;

// Compact 24-byte canonical key (13-bit pivot mask + 42 non-pivot nibbles in 21 bytes = 24 bytes!)
struct Key24 {
    uint64_t w[3];
    bool operator==(const Key24& o) const { return w[0]==o.w[0] && w[1]==o.w[1] && w[2]==o.w[2]; }
    bool operator<(const Key24& o) const {
        if (w[0] != o.w[0]) return w[0] < o.w[0];
        if (w[1] != o.w[1]) return w[1] < o.w[1];
        return w[2] < o.w[2];
    }
};

struct Key24Hash {
    size_t operator()(const Key24& k) const {
        uint64_t h = k.w[0] ^ (k.w[1] * 0x9e3779b97f4a7c15ULL) ^ (k.w[2] * 0xbf58476d1ce4e5b9ULL);
        h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ULL; h ^= h >> 27; h *= 0x94d049bb133111ebULL; h ^= h >> 31;
        return (size_t)h;
    }
};

// 32-byte on-disk record per canonical S_13-orbit!
struct OrbitRec {
    Key24 key;       // 24 bytes
    uint32_t aut;    // 4 bytes: |Aut_{S_13}(U_13)|
    uint16_t lines;  // 2 bytes: number of projective Latin lines (cols = 78 * lines)
    uint16_t pad;    // 2 bytes
};
static_assert(sizeof(OrbitRec) == 32, "OrbitRec must be 32 bytes");

struct FileHeader {
    uint64_t magic;
    uint64_t num_orbits;
    uint64_t total_mass;
    uint64_t reserved;
};

static Key24 pack_rref(const Mat6x13& m) {
    uint16_t pmask = 0;
    int pivs[6], np = 0;
    for (int r = 0; r < 6; r++) {
        for (int c = 0; c < 13; c++) if (m[r * 13 + c] != 0) { pivs[np++] = c; pmask |= (uint16_t)(1u << c); break; }
    }
    assert(np == 6);
    uint8_t bytes[24] = {};
    bytes[0] = (uint8_t)(pmask & 0xFF);
    bytes[1] = (uint8_t)(pmask >> 8);
    int nib = 0;
    for (int r = 0; r < 6; r++) {
        for (int c = 0; c < 13; c++) {
            if (pmask & (1u << c)) continue;
            uint8_t v = (uint8_t)m[r * 13 + c];
            assert(v < 13);
            int bi = 2 + (nib >> 1);
            if (nib & 1) bytes[bi] |= (uint8_t)(v << 4);
            else bytes[bi] = v;
            nib++;
        }
    }
    assert(nib == 42);
    Key24 k; memcpy(k.w, bytes, 24);
    return k;
}

static void unpack_rref(const Key24& k, int B[6][13]) {
    uint8_t bytes[24]; memcpy(bytes, k.w, 24);
    uint16_t pmask = (uint16_t)bytes[0] | ((uint16_t)bytes[1] << 8);
    memset(B, 0, 6 * 13 * sizeof(int));
    int piv_row = 0;
    for (int c = 0; c < 13; c++) if (pmask & (1u << c)) B[piv_row++][c] = 1;
    assert(piv_row == 6);
    int nib = 0;
    for (int r = 0; r < 6; r++) {
        for (int c = 0; c < 13; c++) {
            if (pmask & (1u << c)) continue;
            int bi = 2 + (nib >> 1);
            B[r][c] = (nib & 1) ? (bytes[bi] >> 4) : (bytes[bi] & 0xF);
            nib++;
        }
    }
}

static inline bool is_distinct13(const int8_t v[13]) {
    uint32_t m = 0; for (int i = 0; i < 13; i++) m |= (1u << v[i]); return m == 0x1FFFu;
}

static int rref13(int M[][13], int r, int piv_out[13] = nullptr) {
    int row = 0;
    for (int col = 0; col < 13 && row < r; col++) {
        int sel = -1; for (int i = row; i < r; i++) if (M[i][col] != 0) { sel = i; break; }
        if (sel == -1) continue;
        for (int j = 0; j < 13; j++) swap(M[row][j], M[sel][j]);
        int inv = INV13[M[row][col]];
        for (int j = 0; j < 13; j++) M[row][j] = M[row][j] * inv % 13;
        for (int i = 0; i < r; i++) if (i != row && M[i][col] != 0) {
            int f = M[i][col];
            for (int j = 0; j < 13; j++) M[i][j] = (M[i][j] - f * M[row][j] + 169) % 13;
        }
        if (piv_out) piv_out[row] = col;
        row++;
    }
    return row;
}

static int rref13_cols(int M[][13], int r, const int* col_ord, int ncol, int piv_out[6]) {
    int row = 0;
    for (int ci = 0; ci < ncol && row < r; ci++) {
        int col = col_ord[ci];
        int sel = -1; for (int i = row; i < r; i++) if (M[i][col] != 0) { sel = i; break; }
        if (sel == -1) continue;
        for (int j = 0; j < 13; j++) swap(M[row][j], M[sel][j]);
        int inv = INV13[M[row][col]];
        for (int j = 0; j < 13; j++) M[row][j] = M[row][j] * inv % 13;
        for (int i = 0; i < r; i++) if (i != row && M[i][col] != 0) {
            int f = M[i][col];
            for (int j = 0; j < 13; j++) M[i][j] = (M[i][j] - f * M[row][j] + 169) % 13;
        }
        piv_out[row] = col;
        row++;
    }
    return row;
}

static Mat6x13 to_rref_mat(const int B[6][13], const int perm[13]) {
    int M[6][13];
    for (int i = 0; i < 6; i++) for (int j = 0; j < 13; j++) M[i][j] = B[i][perm[j]];
    int rk = rref13(M, 6);
    assert(rk == 6);
    Mat6x13 out;
    for (int i = 0; i < 6; i++) for (int j = 0; j < 13; j++) out[i * 13 + j] = (int8_t)M[i][j];
    return out;
}

static int nullspace13(const int rows[][13], int r, int N[13][13]) {
    int M[13][13]; memcpy(M, rows, (size_t)r * 13 * sizeof(int));
    int piv[13]; int np = rref13(M, r, piv);
    bool is_piv[13] = {}; for (int i = 0; i < np; i++) is_piv[piv[i]] = true;
    int nf = 0;
    for (int c = 0; c < 13; c++) if (!is_piv[c]) {
        memset(N[nf], 0, 13 * sizeof(int)); N[nf][c] = 1;
        for (int i = 0; i < np; i++) N[nf][piv[i]] = (13 - M[i][c]) % 13;
        nf++;
    }
    return nf;
}

static bool is_valid_u13(const int B[6][13]) {
    int T[7][13]; memcpy(T, B, 6 * 13 * sizeof(int));
    for (int t = 0; t < 13; t++) T[6][t] = 1;
    if (rref13(T, 6) != 6) return false;
    memcpy(T, B, 6 * 13 * sizeof(int));
    for (int t = 0; t < 13; t++) T[6][t] = 1;
    if (rref13(T, 7) != 6) return false; // 1 must be in span(B)
    for (int i = 0; i < 6; i++)
        for (int j = i; j < 6; j++) {
            int s = 0; for (int t = 0; t < 13; t++) s += B[i][t] * B[j][t];
            if (s % 13 != 0) return false;
        }
    return true;
}

static bool complete_u13(RNG& rng, int B[6][13], int start_r) {
    for (int r = start_r; r <= 5; r++) {
        int N[13][13]; int nf = nullspace13(B, r, N);
        bool ok = false;
        for (int tr = 0; tr < 200; tr++) {
            int u[13] = {}, w[13] = {};
            for (int k = 0; k < nf; k++) {
                int a = rng.rint(13), b = rng.rint(13);
                for (int t = 0; t < 13; t++) { u[t] = (u[t]+a*N[k][t])%13; w[t] = (w[t]+b*N[k][t])%13; }
            }
            int uu=0, uw=0, ww=0;
            for (int t = 0; t < 13; t++) { uu=(uu+u[t]*u[t])%13; uw=(uw+u[t]*w[t])%13; ww=(ww+w[t]*w[t])%13; }
            int cand[13]; bool iso = false;
            if (uu == 0) { memcpy(cand, u, sizeof(cand)); iso = true; }
            else if (ww == 0) { memcpy(cand, w, sizeof(cand)); iso = true; }
            else {
                int disc = (uw*uw - uu*ww%13 + 13)%13, sq = -1;
                for (int x = 0; x < 13; x++) if (x*x%13 == disc) { sq = x; break; }
                if (sq >= 0) {
                    int tv = ((13-uw+sq)%13)*INV13[ww]%13;
                    for (int t = 0; t < 13; t++) cand[t] = (u[t]+tv*w[t])%13;
                    iso = true;
                }
            }
            if (!iso) continue;
            int T[6][13]; memcpy(T, B, (size_t)r*13*sizeof(int)); memcpy(T[r], cand, 13*sizeof(int));
            if (rref13(T, r+1) == r+1) { memcpy(B[r], cand, 13*sizeof(int)); ok = true; break; }
        }
        if (!ok) return false;
    }
    return true;
}

// All 14 maximal isotropic extensions of a 5D isotropic subspace V5 (containing 1) in F_13^13.
static vector<array<int, 13>> all_14_u13_ext(const int V5[5][13]) {
    int N[13][13]; int nf = nullspace13(V5, 5, N);
    assert(nf == 8);
    int basis[8][13]; memcpy(basis, V5, 5 * 13 * sizeof(int)); int nb = 5;
    int comp[3][13]; int nc = 0;
    for (int k = 0; k < nf && nc < 3; k++) {
        int T[8][13]; memcpy(T, basis, (size_t)nb * 13 * sizeof(int)); memcpy(T[nb], N[k], 13 * sizeof(int));
        if (rref13(T, nb + 1) == nb + 1) { memcpy(basis[nb++], N[k], 13 * sizeof(int)); memcpy(comp[nc++], N[k], 13 * sizeof(int)); }
    }
    assert(nc == 3);
    vector<array<int, 13>> out; out.reserve(14);
    auto chk = [&](const int v[13]) {
        int s = 0; for (int t = 0; t < 13; t++) s += v[t] * v[t];
        if (s % 13 == 0) { array<int, 13> a; memcpy(a.data(), v, 13 * sizeof(int)); out.push_back(a); }
    };
    chk(comp[2]);
    for (int c2 = 0; c2 < 13; c2++) {
        int v[13]; for (int t = 0; t < 13; t++) v[t] = (comp[1][t] + c2 * comp[2][t]) % 13;
        chk(v);
    }
    for (int c1 = 0; c1 < 13; c1++)
        for (int c2 = 0; c2 < 13; c2++) {
            int v[13]; for (int t = 0; t < 13; t++) v[t] = (comp[0][t] + c1 * comp[1][t] + c2 * comp[2][t]) % 13;
            chk(v);
        }
    assert(out.size() == 14);
    return out;
}

// =========================================================================
// Exact S_13 canonicalizer + |Aut_{S_13}(U_13)|
// =========================================================================
static pair<Mat6x13, uint64_t> canonicalize_u13(const int B_in[6][13]) {
    int G1[6][13]; memcpy(G1, B_in, sizeof(G1));
    int piv1[13]; int rk1 = rref13(G1, 6, piv1);
    assert(rk1 == 6);

    uint32_t mask1 = 0;
    for (int i = 0; i < 6; i++) mask1 |= (1u << piv1[i]);
    int rem_cols[7], nr = 0;
    for (int c = 0; c < 13; c++) if (!(mask1 & (1u << c))) rem_cols[nr++] = c;
    int G2[6][13]; memcpy(G2, G1, sizeof(G2));
    int piv2[6];
    int rk2 = rref13_cols(G2, 6, rem_cols, 7, piv2);

    int c_wt[13][8] = {};
    int pair_w6[13][13] = {};
    int pair_w7[13][13] = {};

    auto record = [&](const int8_t v[13], int w) {
        int zpos[13], nz = 0;
        for (int i = 0; i < 13; i++) if (v[i] == 0) zpos[nz++] = i;
        for (int a = 0; a < nz; a++) c_wt[zpos[a]][w]++;
        if (w <= 6) {
            for (int a = 0; a < nz; a++)
                for (int b = a + 1; b < nz; b++) { pair_w6[zpos[a]][zpos[b]]++; pair_w6[zpos[b]][zpos[a]]++; }
        } else {
            for (int a = 0; a < nz; a++)
                for (int b = a + 1; b < nz; b++) { pair_w7[zpos[a]][zpos[b]]++; pair_w7[zpos[b]][zpos[a]]++; }
        }
    };

    if (rk2 == 6) {
        auto scan_wt3 = [&](const int G[6][13], bool filter_p1) {
            int8_t b[6][13];
            for (int i = 0; i < 6; i++) for (int t = 0; t < 13; t++) b[i][t] = (int8_t)G[i][t];
            auto check = [&](const int8_t v[13]) {
                int w = 0; for (int t = 0; t < 13; t++) w += (v[t] != 0);
                if (w > 7) return;
                if (filter_p1) {
                    int w1 = 0; for (int k = 0; k < 6; k++) w1 += (v[piv1[k]] != 0);
                    if (w1 <= 3) return;
                }
                record(v, w);
            };
            for (int i = 0; i < 6; i++) check(b[i]);
            int8_t v1[13], v2[13];
            for (int i = 0; i < 6; i++)
                for (int j = i + 1; j < 6; j++)
                    for (int c1 = 1; c1 < 13; c1++) {
                        for (int t = 0; t < 13; t++) v1[t] = (int8_t)((b[i][t] + c1 * b[j][t]) % 13);
                        check(v1);
                    }
            for (int i = 0; i < 6; i++)
                for (int j = i + 1; j < 6; j++)
                    for (int c1 = 1; c1 < 13; c1++) {
                        for (int t = 0; t < 13; t++) v1[t] = (int8_t)((b[i][t] + c1 * b[j][t]) % 13);
                        for (int k = j + 1; k < 6; k++)
                            for (int c2 = 1; c2 < 13; c2++) {
                                int w = 0;
                                for (int t = 0; t < 13; t++) {
                                    int x = v1[t] + c2 * b[k][t];
                                    if (x >= 13) x %= 13;
                                    v2[t] = (int8_t)x;
                                    w += (x != 0);
                                }
                                if (w <= 7) {
                                    if (filter_p1) {
                                        int w1 = 0; for (int p = 0; p < 6; p++) w1 += (v2[piv1[p]] != 0);
                                        if (w1 <= 3) continue;
                                    }
                                    record(v2, w);
                                }
                            }
                    }
        };
        scan_wt3(G1, false);
        scan_wt3(G2, true);
    } else {
        int8_t b[6][13];
        for (int i = 0; i < 6; i++) for (int t = 0; t < 13; t++) b[i][t] = (int8_t)G1[i][t];
        auto chk = [&](const int8_t v[13]) {
            int w = 0; for (int t = 0; t < 13; t++) w += (v[t] != 0);
            if (w <= 7) record(v, w);
        };
        int8_t v1[13], v2[13], v3[13], v4[13], v5[13];
        chk(b[5]);
        for (int c5=0;c5<13;c5++) { for(int t=0;t<13;t++) v5[t]=(b[4][t]+c5*b[5][t])%13; chk(v5); }
        for (int c4=0;c4<13;c4++) { for(int t=0;t<13;t++) v4[t]=(b[3][t]+c4*b[4][t])%13;
          for (int c5=0;c5<13;c5++) { for(int t=0;t<13;t++) v5[t]=(v4[t]+c5*b[5][t])%13; chk(v5); } }
        for (int c3=0;c3<13;c3++) { for(int t=0;t<13;t++) v3[t]=(b[2][t]+c3*b[3][t])%13;
          for (int c4=0;c4<13;c4++) { for(int t=0;t<13;t++) v4[t]=(v3[t]+c4*b[4][t])%13;
            for (int c5=0;c5<13;c5++) { for(int t=0;t<13;t++) v5[t]=(v4[t]+c5*b[5][t])%13; chk(v5); } } }
        for (int c2=0;c2<13;c2++) { for(int t=0;t<13;t++) v2[t]=(b[1][t]+c2*b[2][t])%13;
          for (int c3=0;c3<13;c3++) { for(int t=0;t<13;t++) v3[t]=(v2[t]+c3*b[3][t])%13;
            for (int c4=0;c4<13;c4++) { for(int t=0;t<13;t++) v4[t]=(v3[t]+c4*b[4][t])%13;
              for (int c5=0;c5<13;c5++) { for(int t=0;t<13;t++) v5[t]=(v4[t]+c5*b[5][t])%13; chk(v5); } } } }
        for (int c1=0;c1<13;c1++) { for(int t=0;t<13;t++) v1[t]=(b[0][t]+c1*b[1][t])%13;
          for (int c2=0;c2<13;c2++) { for(int t=0;t<13;t++) v2[t]=(v1[t]+c2*b[2][t])%13;
            for (int c3=0;c3<13;c3++) { for(int t=0;t<13;t++) v3[t]=(v2[t]+c3*b[3][t])%13;
              for (int c4=0;c4<13;c4++) { for(int t=0;t<13;t++) v4[t]=(v3[t]+c4*b[4][t])%13;
                for (int c5=0;c5<13;c5++) { for(int t=0;t<13;t++) v5[t]=(v4[t]+c5*b[5][t])%13; chk(v5); } } } } }
    }

    int color[13];
    {
        pair<array<int, 5>, int> init[13];
        for (int i = 0; i < 13; i++) init[i] = {{c_wt[i][3], c_wt[i][4], c_wt[i][5], c_wt[i][6], c_wt[i][7]}, i};
        sort(init, init + 13);
        int cid = 0;
        for (int i = 0; i < 13; i++) {
            if (i > 0 && init[i].first != init[i - 1].first) cid++;
            color[init[i].second] = cid;
        }
    }
    for (int iter = 0; iter < 6; iter++) {
        int mx = 0; for (int i = 0; i < 13; i++) mx = max(mx, color[i]);
        if (mx == 12) break;
        pair<array<int, 13>, int> sigs[13];
        for (int i = 0; i < 13; i++) {
            sigs[i].second = i; sigs[i].first[0] = color[i];
            int nbr[12], k = 0;
            for (int j = 0; j < 13; j++) if (j != i)
                nbr[k++] = (color[j] << 22) ^ (pair_w6[i][j] << 11) ^ pair_w7[i][j];
            sort(nbr, nbr + 12);
            for (int t = 0; t < 12; t++) sigs[i].first[1 + t] = nbr[t];
        }
        sort(sigs, sigs + 13);
        int ncolor[13], cid = 0;
        for (int i = 0; i < 13; i++) {
            if (i > 0 && sigs[i].first != sigs[i - 1].first) cid++;
            ncolor[sigs[i].second] = cid;
        }
        if (memcmp(color, ncolor, sizeof(color)) == 0) break;
        memcpy(color, ncolor, sizeof(color));
    }

    int ncells = 0;
    for (int i = 0; i < 13; i++) ncells = max(ncells, color[i] + 1);
    if (ncells == 13) {
        int perm[13];
        for (int i = 0; i < 13; i++) perm[color[i]] = i;
        return {to_rref_mat(G1, perm), 1ULL};
    }

    vector<vector<int>> cells(ncells);
    for (int i = 0; i < 13; i++) cells[color[i]].push_back(i);
    uint64_t perm_prod = 1;
    for (auto& cell : cells)
        for (uint64_t k = 2; k <= cell.size() && perm_prod <= 100000; k++) perm_prod *= k;

    bool have_best = false;
    Mat6x13 best_mat{};
    uint64_t aut_cnt = 0;

    if (perm_prod <= 10000) {
        int perm[13];
        auto rec = [&](auto&& self, int ci, int off) -> void {
            if (ci == ncells) {
                Mat6x13 m = to_rref_mat(G1, perm);
                if (!have_best || m < best_mat) { have_best = true; best_mat = m; aut_cnt = 1; }
                else if (m == best_mat) aut_cnt++;
                return;
            }
            auto v = cells[ci]; sort(v.begin(), v.end());
            do {
                for (size_t k = 0; k < v.size(); k++) perm[off + k] = v[k];
                self(self, ci + 1, off + (int)v.size());
            } while (next_permutation(v.begin(), v.end()));
        };
        rec(rec, 0, 0);
    } else {
        // Exact lex-minimal (I_6 | R) over all full-rank 6-subsets S (only C(13,6) = 1716!)
        // with exact row-by-row lex pruning and exact |Aut| multiplicity counting (~500x faster than 1.23M pick6!).
        auto eval_R = [&](const int8_t R[6][7]) {
            int col_perm[7] = {0, 1, 2, 3, 4, 5, 6};
            uint8_t blk_end_init = (1u << 6); // bit j set iff j is the last index of a tie-block
            int8_t cur_rows[6][7];

            auto choose_row = [&](auto&& self, int d, int used_r, const int cp[7], uint8_t bend, bool eq_best) -> void {
                if (d == 6) {
                    uint64_t mult = 1;
                    int lo = 0;
                    for (int j = 0; j < 7; j++) {
                        if (bend & (1u << j)) {
                            int len = j - lo + 1;
                            for (int f = 2; f <= len; f++) mult *= (uint64_t)f;
                            lo = j + 1;
                        }
                    }
                    Mat6x13 m{};
                    for (int r = 0; r < 6; r++) {
                        m[r * 13 + r] = 1;
                        for (int j = 0; j < 7; j++) m[r * 13 + 6 + j] = cur_rows[r][j];
                    }
                    if (!have_best || m < best_mat) { have_best = true; best_mat = m; aut_cnt = mult; }
                    else if (m == best_mat) aut_cnt += mult;
                    return;
                }

                // Evaluate every unused row r: sort cp within each tie-block by R[r][col]
                int8_t cand_row[6][7];
                int cand_cp[6][7];
                uint8_t cand_bend[6];
                int best_r_list[6], nb_r = 0;
                int8_t min_row[7];

                for (int r = 0; r < 6; r++) {
                    if (used_r & (1 << r)) continue;
                    int ncp[7]; memcpy(ncp, cp, sizeof(ncp));
                    uint8_t nb = 0;
                    int lo = 0;
                    for (int j = 0; j < 7; j++) {
                        if (bend & (1u << j)) {
                            // Insertion sort ncp[lo..j] by R[r][col]
                            for (int a = lo + 1; a <= j; a++) {
                                int key = ncp[a]; int8_t kv = R[r][key];
                                int b = a - 1;
                                while (b >= lo && R[r][ncp[b]] > kv) { ncp[b + 1] = ncp[b]; b--; }
                                ncp[b + 1] = key;
                            }
                            for (int a = lo; a < j; a++)
                                if (R[r][ncp[a]] != R[r][ncp[a + 1]]) nb |= (uint8_t)(1u << a);
                            nb |= (uint8_t)(1u << j);
                            lo = j + 1;
                        }
                    }
                    int8_t rv[7];
                    for (int j = 0; j < 7; j++) rv[j] = R[r][ncp[j]];
                    if (nb_r == 0) {
                        memcpy(min_row, rv, 7);
                        best_r_list[nb_r++] = r;
                    } else {
                        int cmp = memcmp(rv, min_row, 7);
                        if (cmp < 0) { memcpy(min_row, rv, 7); nb_r = 0; best_r_list[nb_r++] = r; }
                        else if (cmp == 0) best_r_list[nb_r++] = r;
                    }
                    memcpy(cand_row[r], rv, 7);
                    memcpy(cand_cp[r], ncp, sizeof(ncp));
                    cand_bend[r] = nb;
                }

                // Prune against global best_mat if currently tied on rows 0..d-1
                bool next_eq = eq_best;
                if (have_best && eq_best) {
                    int cmp = memcmp(min_row, &best_mat[d * 13 + 6], 7);
                    if (cmp > 0) return;
                    if (cmp < 0) next_eq = false;
                }

                memcpy(cur_rows[d], min_row, 7);
                for (int idx = 0; idx < nb_r; idx++) {
                    int r = best_r_list[idx];
                    self(self, d + 1, used_r | (1 << r), cand_cp[r], cand_bend[r], next_eq);
                    // Note: if a sibling updated best_mat to something strictly smaller, next_eq might now be stale,
                    // so re-check against best_mat before continuing with remaining tied rows!
                    if (have_best && !next_eq) {
                        int cmp_full = 0;
                        for (int k = 0; k <= d && cmp_full == 0; k++)
                            cmp_full = memcmp(cur_rows[k], &best_mat[k * 13 + 6], 7);
                        if (cmp_full > 0) return;
                        if (cmp_full == 0) next_eq = true;
                    }
                }
            };
            choose_row(choose_row, 0, 0, col_perm, blk_end_init, true);
        };

        auto pick_subset = [&](auto&& self, int depth, int start_c, int used_mask, int curM[6][13]) -> void {
            if (depth == 6) {
                int8_t R[6][7];
                int nj = 0;
                for (int c = 0; c < 13; c++) if (!(used_mask & (1 << c))) {
                    for (int r = 0; r < 6; r++) R[r][nj] = (int8_t)curM[r][c];
                    nj++;
                }
                eval_R(R);
                return;
            }
            int limit = 13 - (6 - depth);
            for (int c = start_c; c <= limit; c++) {
                int sel = -1;
                for (int r = depth; r < 6; r++) if (curM[r][c] != 0) { sel = r; break; }
                if (sel == -1) continue;
                int nextM[6][13]; memcpy(nextM, curM, sizeof(nextM));
                if (sel != depth) for (int j = 0; j < 13; j++) swap(nextM[depth][j], nextM[sel][j]);
                int inv = INV13[nextM[depth][c]];
                for (int j = 0; j < 13; j++) nextM[depth][j] = nextM[depth][j] * inv % 13;
                for (int r = 0; r < 6; r++) if (r != depth && nextM[r][c] != 0) {
                    int f = nextM[r][c];
                    for (int j = 0; j < 13; j++) nextM[r][j] = (nextM[r][j] - f * nextM[depth][j] + 169) % 13;
                }
                self(self, depth + 1, c + 1, used_mask | (1 << c), nextM);
            }
        };
        pick_subset(pick_subset, 0, 0, 0, G1);
    }
    assert(have_best && aut_cnt >= 1 && (FACT13 % aut_cnt == 0));
    return {best_mat, aut_cnt};
}

// =========================================================================
// Exact Latin-line counter & enumerator for U_13
// =========================================================================
struct alignas(16) Col13 { int8_t v[16]; };

static int count_latin_lines(const int B13[6][13]) {
    int T[6][13];
    for (int i = 0; i < 6; i++) { int c0 = B13[i][0]; for (int t = 0; t < 13; t++) T[i][t] = (B13[i][t] - c0 + 13) % 13; }
    assert(rref13(T, 6) == 5);
    int8_t B0[5][13]; for (int i = 0; i < 5; i++) for (int t = 0; t < 13; t++) B0[i][t] = (int8_t)T[i][t];
    int8_t M4[13][13];
    for (int c4 = 0; c4 < 13; c4++) for (int t = 0; t < 13; t++) M4[c4][t] = (int8_t)((c4 * B0[4][t]) % 13);
    int cnt = 0;
    auto check_add = [&](const int8_t base[13]) {
        for (int c4 = 0; c4 < 13; c4++) {
            uint32_t m = 0; const int8_t* m4 = M4[c4];
            for (int t = 0; t < 13; t++) { int x = base[t] + m4[t]; if (x >= 13) x -= 13; m |= (1u << x); }
            if (m == 0x1FFFu) cnt++;
        }
    };
    if (is_distinct13(B0[4])) cnt++;
    check_add(B0[3]);
    int8_t v1[13], v2[13], v3[13];
    for (int c3 = 0; c3 < 13; c3++) {
        for (int t = 0; t < 13; t++) v1[t] = (B0[2][t] + c3 * B0[3][t]) % 13;
        check_add(v1);
    }
    for (int c2 = 0; c2 < 13; c2++) {
        for (int t = 0; t < 13; t++) v1[t] = (B0[1][t] + c2 * B0[2][t]) % 13;
        for (int c3 = 0; c3 < 13; c3++) {
            for (int t = 0; t < 13; t++) v2[t] = (v1[t] + c3 * B0[3][t]) % 13;
            check_add(v2);
        }
    }
    for (int c1 = 0; c1 < 13; c1++) {
        for (int t = 0; t < 13; t++) v1[t] = (B0[0][t] + c1 * B0[1][t]) % 13;
        for (int c2 = 0; c2 < 13; c2++) {
            for (int t = 0; t < 13; t++) v2[t] = (v1[t] + c2 * B0[2][t]) % 13;
            for (int c3 = 0; c3 < 13; c3++) {
                for (int t = 0; t < 13; t++) v3[t] = (v2[t] + c3 * B0[3][t]) % 13;
                check_add(v3);
            }
        }
    }
    return cnt;
}

static vector<Col13> enum_latin_u13(const int B13[6][13]) {
    int T[6][13];
    for (int i = 0; i < 6; i++) { int c0 = B13[i][0]; for (int t = 0; t < 13; t++) T[i][t] = (B13[i][t] - c0 + 13) % 13; }
    assert(rref13(T, 6) == 5);
    int8_t B0[5][13]; for (int i = 0; i < 5; i++) for (int t = 0; t < 13; t++) B0[i][t] = (int8_t)T[i][t];
    vector<array<int8_t, 13>> lines; lines.reserve(256);
    auto push = [&](const int8_t v[13]) { array<int8_t, 13> a; memcpy(a.data(), v, 13); lines.push_back(a); };
    int8_t v[13], v1[13], v2[13], v3[13];
    if (is_distinct13(B0[4])) push(B0[4]);
    for (int c4=0;c4<13;c4++) { for(int t=0;t<13;t++) v[t]=(B0[3][t]+c4*B0[4][t])%13; if(is_distinct13(v)) push(v); }
    for (int c3=0;c3<13;c3++) { for(int t=0;t<13;t++) v1[t]=(B0[2][t]+c3*B0[3][t])%13;
      for (int c4=0;c4<13;c4++) { for(int t=0;t<13;t++) v[t]=(v1[t]+c4*B0[4][t])%13; if(is_distinct13(v)) push(v); } }
    for (int c2=0;c2<13;c2++) { for(int t=0;t<13;t++) v1[t]=(B0[1][t]+c2*B0[2][t])%13;
      for (int c3=0;c3<13;c3++) { for(int t=0;t<13;t++) v2[t]=(v1[t]+c3*B0[3][t])%13;
        for (int c4=0;c4<13;c4++) { for(int t=0;t<13;t++) v[t]=(v2[t]+c4*B0[4][t])%13; if(is_distinct13(v)) push(v); } } }
    for (int c1=0;c1<13;c1++) { for(int t=0;t<13;t++) v1[t]=(B0[0][t]+c1*B0[1][t])%13;
      for (int c2=0;c2<13;c2++) { for(int t=0;t<13;t++) v2[t]=(v1[t]+c2*B0[2][t])%13;
        for (int c3=0;c3<13;c3++) { for(int t=0;t<13;t++) v3[t]=(v2[t]+c3*B0[3][t])%13;
          for (int c4=0;c4<13;c4++) { for(int t=0;t<13;t++) v[t]=(v3[t]+c4*B0[4][t])%13; if(is_distinct13(v)) push(v); } } } }
    vector<Col13> cols; cols.reserve(lines.size() * 78);
    for (const auto& ln : lines)
        for (int mult = 1; mult <= 6; mult++) {
            int8_t mv[13]; for (int t = 0; t < 13; t++) mv[t] = (ln[t] * mult) % 13;
            for (int sh = 0; sh < 13; sh++) {
                Col13 c{};
                for (int t = 0; t < 13; t++) { int x = mv[t] + sh; if (x >= 13) x -= 13; c.v[t] = (int8_t)((x > 6) ? (x - 13) : x); }
                cols.push_back(c);
            }
        }
    return cols;
}

// =========================================================================
// Independent exact verifier for a found OLH(13, K)
// =========================================================================
static bool verify_olh13(const vector<Col13>& cols, const int idx[], int K) {
    for (int c = 0; c < K; c++) {
        uint32_t mask = 0;
        for (int r = 0; r < 13; r++) {
            int val = cols[idx[c]].v[r];
            if (val < -6 || val > 6) return false;
            mask |= (1u << (val + 6));
        }
        if (mask != 0x1FFFu) return false;
    }
    for (int a = 0; a < K; a++)
        for (int b = a + 1; b < K; b++) {
            int s = 0;
            for (int r = 0; r < 13; r++) s += (int)cols[idx[a]].v[r] * (int)cols[idx[b]].v[r];
            if (s != 0) return false;
        }
    return true;
}

struct CliqueHit { int idx[10]; int K; };

// =========================================================================
// ARCHITECTURE-OPTIMIZED EXACT K-CLIQUE BACKENDS (ARM64 NEON SMMLA / x86-64 AVX-512 VNNI+VPOPCNTDQ)
// =========================================================================
#if defined(USE_NEON_SMMLA)

struct PackedPair { int8x16_t lo, hi; };

static inline void pack_4x8_step(
    int8x16_t a0_lo, int8x16_t a0_hi, int8x16_t a1_lo, int8x16_t a1_hi,
    const PackedPair* bp, int bit,
    uint64_t& w0, uint64_t& w1, uint64_t& w2, uint64_t& w3)
{
    const int32x4_t vzero = vdupq_n_s32(0);
    int32x4_t a00 = vmmlaq_s32(vmmlaq_s32(vzero, a0_lo, bp[0].lo), a0_hi, bp[0].hi);
    int32x4_t a01 = vmmlaq_s32(vmmlaq_s32(vzero, a0_lo, bp[1].lo), a0_hi, bp[1].hi);
    int32x4_t a10 = vmmlaq_s32(vmmlaq_s32(vzero, a1_lo, bp[0].lo), a1_hi, bp[0].hi);
    int32x4_t a11 = vmmlaq_s32(vmmlaq_s32(vzero, a1_lo, bp[1].lo), a1_hi, bp[1].hi);
    int32x4_t b00 = vmmlaq_s32(vmmlaq_s32(vzero, a0_lo, bp[2].lo), a0_hi, bp[2].hi);
    int32x4_t b01 = vmmlaq_s32(vmmlaq_s32(vzero, a0_lo, bp[3].lo), a0_hi, bp[3].hi);
    int32x4_t b10 = vmmlaq_s32(vmmlaq_s32(vzero, a1_lo, bp[2].lo), a1_hi, bp[2].hi);
    int32x4_t b11 = vmmlaq_s32(vmmlaq_s32(vzero, a1_lo, bp[3].lo), a1_hi, bp[3].hi);
    uint32x4_t r0a = vceqzq_s32(vreinterpretq_s32_u64(vuzp1q_u64(vreinterpretq_u64_s32(a00), vreinterpretq_u64_s32(a01))));
    uint32x4_t r0b = vceqzq_s32(vreinterpretq_s32_u64(vuzp1q_u64(vreinterpretq_u64_s32(b00), vreinterpretq_u64_s32(b01))));
    uint32x4_t r1a = vceqzq_s32(vreinterpretq_s32_u64(vuzp2q_u64(vreinterpretq_u64_s32(a00), vreinterpretq_u64_s32(a01))));
    uint32x4_t r1b = vceqzq_s32(vreinterpretq_s32_u64(vuzp2q_u64(vreinterpretq_u64_s32(b00), vreinterpretq_u64_s32(b01))));
    uint32x4_t r2a = vceqzq_s32(vreinterpretq_s32_u64(vuzp1q_u64(vreinterpretq_u64_s32(a10), vreinterpretq_u64_s32(a11))));
    uint32x4_t r2b = vceqzq_s32(vreinterpretq_s32_u64(vuzp1q_u64(vreinterpretq_u64_s32(b10), vreinterpretq_u64_s32(b11))));
    uint32x4_t r3a = vceqzq_s32(vreinterpretq_s32_u64(vuzp2q_u64(vreinterpretq_u64_s32(a10), vreinterpretq_u64_s32(a11))));
    uint32x4_t r3b = vceqzq_s32(vreinterpretq_s32_u64(vuzp2q_u64(vreinterpretq_u64_s32(b10), vreinterpretq_u64_s32(b11))));
    uint8x16_t z01 = vcombine_u8(vmovn_u16(vcombine_u16(vmovn_u32(r0a), vmovn_u32(r0b))), vmovn_u16(vcombine_u16(vmovn_u32(r1a), vmovn_u32(r1b))));
    uint8x16_t z23 = vcombine_u8(vmovn_u16(vcombine_u16(vmovn_u32(r2a), vmovn_u32(r2b))), vmovn_u16(vcombine_u16(vmovn_u32(r3a), vmovn_u32(r3b))));
    static const uint8_t wts[16] = {1,2,4,8,16,32,64,128, 1,2,4,8,16,32,64,128};
    uint8x16_t vw = vld1q_u8(wts);
    uint8x16_t p1 = vpaddq_u8(vandq_u8(z01, vw), vandq_u8(z23, vw));
    uint8x16_t p2 = vpaddq_u8(p1, p1);
    uint8x16_t p3 = vpaddq_u8(p2, p2);
    uint32_t bytes4 = vgetq_lane_u32(vreinterpretq_u32_u8(p3), 0);
    w0 |= (uint64_t)(bytes4 & 0xFFu) << bit;
    w1 |= (uint64_t)((bytes4 >> 8) & 0xFFu) << bit;
    w2 |= (uint64_t)((bytes4 >> 16) & 0xFFu) << bit;
    w3 |= (uint64_t)((bytes4 >> 24) & 0xFFu) << bit;
}

static void build_upper_fast(const Col13* cols, int m, int W_stride, uint64_t* adj) {
    int W_real = (m + 63) / 64;
    int np = (m + 1) >> 1;
    int np_lim = (np + 3) & ~3;
    int np_pad = max(W_real * 32, np_lim);
    vector<PackedPair> pp(np_pad);
    for (int p = 0; p < np; p++) {
        uint64_t l0, h0, l1 = 0, h1 = 0;
        memcpy(&l0, cols[2*p].v, 8); memcpy(&h0, cols[2*p].v + 8, 8);
        if (2*p + 1 < m) { memcpy(&l1, cols[2*p+1].v, 8); memcpy(&h1, cols[2*p+1].v + 8, 8); }
        pp[p].lo = vreinterpretq_s8_u64(vcombine_u64(vcreate_u64(l0), vcreate_u64(l1)));
        pp[p].hi = vreinterpretq_s8_u64(vcombine_u64(vcreate_u64(h0), vcreate_u64(h1)));
    }
    for (int p = np; p < np_pad; p++) { pp[p].lo = vdupq_n_s8(0); pp[p].hi = vdupq_n_s8(0); }

    const uint64_t last_tail = (m & 63) ? ((1ULL << (m & 63)) - 1ULL) : ~0ULL;
    for (int pi = 0; pi < np; pi += 2) {
        int i0 = 2 * pi;
        bool has_p1 = (pi + 1 < np);
        int8x16_t a0_lo = pp[pi].lo, a0_hi = pp[pi].hi;
        int8x16_t a1_lo = has_p1 ? pp[pi+1].lo : a0_lo;
        int8x16_t a1_hi = has_p1 ? pp[pi+1].hi : a0_hi;
        uint64_t* F0 = &adj[(size_t)(i0) * W_stride];
        uint64_t* F1 = (i0 + 1 < m) ? &adj[(size_t)(i0 + 1) * W_stride] : nullptr;
        uint64_t* F2 = (i0 + 2 < m) ? &adj[(size_t)(i0 + 2) * W_stride] : nullptr;
        uint64_t* F3 = (i0 + 3 < m) ? &adj[(size_t)(i0 + 3) * W_stride] : nullptr;
        int w_start = i0 >> 6;
        for (int w = 0; w < w_start; w++) { F0[w]=0; if(F1)F1[w]=0; if(F2)F2[w]=0; if(F3)F3[w]=0; }
        for (int w = w_start; w < W_real; w++) {
            uint64_t w0=0, w1=0, w2=0, w3=0;
            int pj_base = w * 32;
            int pj_start = (w == w_start) ? max(pj_base, pi & ~3) : pj_base;
            int pj_end = min(pj_base + 32, np_lim);
            for (int pj = pj_start; pj < pj_end; pj += 4)
                pack_4x8_step(a0_lo, a0_hi, a1_lo, a1_hi, &pp[pj], (pj - pj_base) * 2, w0, w1, w2, w3);
            uint64_t tm = (w == W_real - 1) ? last_tail : ~0ULL;
            if (w == w_start) {
                auto above = [](int row) -> uint64_t { int b = row & 63; return (b == 63) ? 0ULL : (~0ULL << (b + 1)); };
                F0[w] = w0 & above(i0) & tm;
                if (F1) F1[w] = w1 & above(i0 + 1) & tm;
                if (F2) F2[w] = w2 & above(i0 + 2) & tm;
                if (F3) F3[w] = w3 & above(i0 + 3) & tm;
            } else {
                F0[w] = w0 & tm; if (F1) F1[w] = w1 & tm; if (F2) F2[w] = w2 & tm; if (F3) F3[w] = w3 & tm;
            }
        }
        for (int w = W_real; w < W_stride; w++) { F0[w]=0; if(F1)F1[w]=0; if(F2)F2[w]=0; if(F3)F3[w]=0; }
    }
}

template<int NV>
static void dfs_fixed(const uint64_t* sub_u64, int d, int K, int u_root, const int* Lu, int& n_clq, vector<CliqueHit>& hits) {
    constexpr int WS = 2 * NV;
    alignas(16) uint64_t sb[10][WS];
    int path[10];
    path[0] = u_root;

    auto record_leaf = [&](const uint64_t* leaf_cand, int start_w, int depth_now) {
        if (hits.size() >= 8) return;
        for (int w = start_w; w < WS; w++) {
            uint64_t bts = leaf_cand[w];
            while (bts) {
                int b = __builtin_ctzll(bts); bts &= bts - 1;
                CliqueHit h; h.K = K;
                for (int t = 0; t < depth_now; t++) h.idx[t] = path[t];
                h.idx[depth_now] = Lu[(w << 6) + b];
                hits.push_back(h);
                if (hits.size() >= 8) return;
            }
        }
    };

    auto rec = [&](auto&& self, int depth, int rem, int start_w, int lb) -> void {
        const uint64_t* cand = sb[depth];
        const uint8x16_t* cand128 = (const uint8x16_t*)cand;
        uint8x16_t* nxt128 = (uint8x16_t*)sb[depth + 1];
        if (rem == 1) {
            uint8x16_t acc = vdupq_n_u8(0);
            for (int k = start_w >> 1; k < NV; k++) acc = vaddq_u8(acc, vcntq_u8(cand128[k]));
            int c = (int)vaddlvq_u8(acc);
            if (c > 0) { n_clq += c; record_leaf(cand, start_w, depth); }
            return;
        }
        int need_after = rem - 1, rl = lb;
        for (int w = start_w; w < WS; w++) {
            uint64_t bits = cand[w];
            int k0 = w >> 1;
            while (bits) {
                if (rl < rem) return;
                int b = __builtin_ctzll(bits); bits &= bits - 1; rl--;
                int vb = (w << 6) + b;
                const uint8x16_t* Sb128 = (const uint8x16_t*)&sub_u64[(size_t)vb * WS];
                uint8x16_t acc = vdupq_n_u8(0);
                for (int k = k0; k < NV; k++) acc = vaddq_u8(acc, vcntq_u8(vandq_u8(cand128[k], Sb128[k])));
                int nc = (int)vaddlvq_u8(acc);
                if (nc >= need_after) {
                    path[depth] = Lu[vb];
                    for (int k = k0; k < NV; k++) nxt128[k] = vandq_u8(cand128[k], Sb128[k]);
                    if (need_after == 1) { n_clq += nc; record_leaf(sb[depth + 1], w, depth + 1); }
                    else self(self, depth + 1, need_after, w, nc);
                }
            }
        }
    };

    int nd2 = K - 2, nd3 = K - 3;
    for (int a = 0; a <= d - (K - 1); a++) {
        const uint64_t* Sa = &sub_u64[(size_t)a * WS];
        const uint8x16_t* Sa128 = (const uint8x16_t*)Sa;
        int wa = a >> 6, ka = wa >> 1;
        uint8x16_t acc0 = vdupq_n_u8(0);
        for (int k = ka; k < NV; k++) acc0 = vaddq_u8(acc0, vcntq_u8(Sa128[k]));
        int nc = (int)vaddlvq_u8(acc0);
        if (nc < nd2) continue;
        path[1] = Lu[a];
        int rl = nc;
        uint8x16_t* nxt128 = (uint8x16_t*)sb[3];
        for (int w = wa; w < WS; w++) {
            uint64_t bits = Sa[w];
            int k0 = w >> 1;
            while (bits) {
                if (rl < nd2) goto next_a;
                int b = __builtin_ctzll(bits); bits &= bits - 1; rl--;
                int vb = (w << 6) + b;
                const uint8x16_t* Sb128 = (const uint8x16_t*)&sub_u64[(size_t)vb * WS];
                uint8x16_t acc = vdupq_n_u8(0);
                for (int k = k0; k < NV; k++) acc = vaddq_u8(acc, vcntq_u8(vandq_u8(Sa128[k], Sb128[k])));
                int nc3 = (int)vaddlvq_u8(acc);
                if (nc3 >= nd3) {
                    path[2] = Lu[vb];
                    for (int k = k0; k < NV; k++) nxt128[k] = vandq_u8(Sa128[k], Sb128[k]);
                    rec(rec, 3, nd3, w, nc3);
                }
            }
        }
        next_a:;
    }
}

static void dfs_scalar_fallback(const uint64_t* sub, int d, int Ws, int K, int u_root, const int* Lu, int& n_clq, vector<CliqueHit>& hits) {
    vector<vector<uint64_t>> sb(10, vector<uint64_t>(Ws, 0ULL));
    int path[10]; path[0] = u_root;
    auto rec = [&](auto&& self, int depth, int rem, int start_w, int lb) -> void {
        const auto& cand = sb[depth];
        auto& nxt = sb[depth + 1];
        int need = rem - 1, rl = lb;
        for (int w = start_w; w < Ws; w++) {
            uint64_t bits = cand[w];
            while (bits) {
                if (rl < rem) return;
                int b = __builtin_ctzll(bits); bits &= bits - 1; rl--;
                int vb = (w << 6) + b;
                const uint64_t* Sb = &sub[(size_t)vb * Ws];
                int nc = 0;
                for (int w2 = w; w2 < Ws; w2++) { uint64_t m2 = cand[w2] & Sb[w2]; nxt[w2] = m2; nc += __builtin_popcountll(m2); }
                if (nc >= need) {
                    path[depth] = Lu[vb];
                    if (need == 1) {
                        n_clq += nc;
                        if (hits.size() < 8) {
                            for (int w2 = w; w2 < Ws; w2++) {
                                uint64_t b2 = nxt[w2];
                                while (b2 && hits.size() < 8) {
                                    CliqueHit h; h.K = K;
                                    for (int t = 0; t <= depth; t++) h.idx[t] = path[t];
                                    h.idx[depth + 1] = Lu[(w2 << 6) + __builtin_ctzll(b2)];
                                    hits.push_back(h); b2 &= b2 - 1;
                                }
                            }
                        }
                    } else self(self, depth + 1, need, w, nc);
                }
            }
        }
    };
    for (int a = 0; a <= d - (K - 1); a++) {
        const uint64_t* Sa = &sub[(size_t)a * Ws];
        int nc = 0; for (int w = a >> 6; w < Ws; w++) { sb[2][w] = Sa[w]; nc += __builtin_popcountll(Sa[w]); }
        if (nc >= K - 2) { path[1] = Lu[a]; rec(rec, 2, K - 2, a >> 6, nc); }
    }
}

static int choose_sub_stride(int d) {
    int W_real = (d + 63) / 64;
    int NV = (W_real + 1) >> 1;
    if (NV > 10) NV = (NV <= 12) ? 12 : (NV <= 16) ? 16 : (NV <= 24) ? 24 : (NV <= 32) ? 32 : NV;
    return 2 * NV;
}

static void dispatch_dfs(const uint64_t* sub, int d, int Ws, int K, int u_root, const int* Lu, int& n_clq, vector<CliqueHit>& hits) {
    int NV = Ws >> 1;
    switch (NV) {
        case 1:  dfs_fixed<1>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 2:  dfs_fixed<2>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 3:  dfs_fixed<3>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 4:  dfs_fixed<4>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 5:  dfs_fixed<5>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 6:  dfs_fixed<6>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 7:  dfs_fixed<7>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 8:  dfs_fixed<8>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 9:  dfs_fixed<9>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 10: dfs_fixed<10>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 12: dfs_fixed<12>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 16: dfs_fixed<16>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 24: dfs_fixed<24>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 32: dfs_fixed<32>(sub, d, K, u_root, Lu, n_clq, hits); break;
        default: dfs_scalar_fallback(sub, d, Ws, K, u_root, Lu, n_clq, hits); break;
    }
}

#elif defined(USE_AVX512_VNNI)

// Intel Ice Lake / Zen 4+ AVX-512 VNNI (VPDPBUSD) + VPOPCNTDQ backend!
// Identity: sum_{t=0}^{12} (a[t] + 6) * b[t] == sum_{t=0}^{12} a[t] * b[t] since sum(b) == 0!
// Pack 16 columns into 4 __m512i registers (each lane l in 0..15 holds 4 signed bytes b[l][4k..4k+3]).
struct Packed16 { __m512i s[4]; };

static void build_upper_fast(const Col13* cols, int m, int W_stride, uint64_t* adj) {
    int W_real = (m + 63) / 64;
    int nb = (m + 15) / 16;
    int nb_pad = max(W_real * 4, nb);
    // Unsigned shifted u[i][0..3] (packed as 4 uint32_t words: bytes 0..12 shifted +6, bytes 13..15 = 0!)
    vector<array<uint32_t, 4>> u32(m + 4);
    for (int i = 0; i < m; i++) {
        uint8_t tmp[16] = {};
        for (int t = 0; t < 13; t++) tmp[t] = (uint8_t)(cols[i].v[t] + 6);
        memcpy(u32[i].data(), tmp, 16);
    }
    for (int i = m; i < m + 4; i++) u32[i] = {0, 0, 0, 0};

    // Pack signed columns into blocks of 16
    vector<Packed16> pb(nb_pad);
    for (int blk = 0; blk < nb_pad; blk++) {
        alignas(64) int32_t lane[4][16] = {};
        for (int l = 0; l < 16; l++) {
            int idx = blk * 16 + l;
            if (idx < m) {
                int32_t chunks[4];
                memcpy(chunks, cols[idx].v, 16);
                for (int k = 0; k < 4; k++) lane[k][l] = chunks[k];
            }
        }
        for (int k = 0; k < 4; k++) pb[blk].s[k] = _mm512_load_si512(lane[k]);
    }

    const __m512i vzero = _mm512_setzero_si512();
    const uint64_t last_tail = (m & 63) ? ((1ULL << (m & 63)) - 1ULL) : ~0ULL;

    for (int i0 = 0; i0 < m; i0 += 4) {
        uint64_t* F0 = &adj[(size_t)(i0) * W_stride];
        uint64_t* F1 = (i0 + 1 < m) ? &adj[(size_t)(i0 + 1) * W_stride] : nullptr;
        uint64_t* F2 = (i0 + 2 < m) ? &adj[(size_t)(i0 + 2) * W_stride] : nullptr;
        uint64_t* F3 = (i0 + 3 < m) ? &adj[(size_t)(i0 + 3) * W_stride] : nullptr;
        __m512i a0[4], a1[4], a2[4], a3[4];
        for (int k = 0; k < 4; k++) {
            a0[k] = _mm512_set1_epi32((int)u32[i0][k]);
            a1[k] = _mm512_set1_epi32((int)u32[i0 + 1][k]);
            a2[k] = _mm512_set1_epi32((int)u32[i0 + 2][k]);
            a3[k] = _mm512_set1_epi32((int)u32[i0 + 3][k]);
        }
        int w_start = i0 >> 6;
        for (int w = 0; w < w_start; w++) { F0[w]=0; if(F1)F1[w]=0; if(F2)F2[w]=0; if(F3)F3[w]=0; }
        for (int w = w_start; w < W_real; w++) {
            uint64_t w0 = 0, w1 = 0, w2 = 0, w3 = 0;
            int blk_base = w * 4;
            int q_start = (w == w_start) ? ((i0 & 63) >> 4) : 0;
            for (int q = q_start; q < 4; q++) {
                int blk = blk_base + q;
                if (blk >= nb) break;
                const __m512i* bs = pb[blk].s;
                __m512i d0 = _mm512_dpbusd_epi32(_mm512_dpbusd_epi32(_mm512_dpbusd_epi32(_mm512_dpbusd_epi32(vzero, a0[0], bs[0]), a0[1], bs[1]), a0[2], bs[2]), a0[3], bs[3]);
                __m512i d1 = _mm512_dpbusd_epi32(_mm512_dpbusd_epi32(_mm512_dpbusd_epi32(_mm512_dpbusd_epi32(vzero, a1[0], bs[0]), a1[1], bs[1]), a1[2], bs[2]), a1[3], bs[3]);
                __m512i d2 = _mm512_dpbusd_epi32(_mm512_dpbusd_epi32(_mm512_dpbusd_epi32(_mm512_dpbusd_epi32(vzero, a2[0], bs[0]), a2[1], bs[1]), a2[2], bs[2]), a2[3], bs[3]);
                __m512i d3 = _mm512_dpbusd_epi32(_mm512_dpbusd_epi32(_mm512_dpbusd_epi32(_mm512_dpbusd_epi32(vzero, a3[0], bs[0]), a3[1], bs[1]), a3[2], bs[2]), a3[3], bs[3]);
                int sh = q * 16;
                w0 |= (uint64_t)(uint16_t)_mm512_cmpeq_epi32_mask(d0, vzero) << sh;
                w1 |= (uint64_t)(uint16_t)_mm512_cmpeq_epi32_mask(d1, vzero) << sh;
                w2 |= (uint64_t)(uint16_t)_mm512_cmpeq_epi32_mask(d2, vzero) << sh;
                w3 |= (uint64_t)(uint16_t)_mm512_cmpeq_epi32_mask(d3, vzero) << sh;
            }
            uint64_t tm = (w == W_real - 1) ? last_tail : ~0ULL;
            if (w == w_start) {
                auto above = [](int row) -> uint64_t { int b = row & 63; return (b == 63) ? 0ULL : (~0ULL << (b + 1)); };
                F0[w] = w0 & above(i0) & tm;
                if (F1) F1[w] = w1 & above(i0 + 1) & tm;
                if (F2) F2[w] = w2 & above(i0 + 2) & tm;
                if (F3) F3[w] = w3 & above(i0 + 3) & tm;
            } else {
                F0[w] = w0 & tm; if (F1) F1[w] = w1 & tm; if (F2) F2[w] = w2 & tm; if (F3) F3[w] = w3 & tm;
            }
        }
        for (int w = W_real; w < W_stride; w++) { F0[w]=0; if(F1)F1[w]=0; if(F2)F2[w]=0; if(F3)F3[w]=0; }
    }
}

template<int NV>
static void dfs_fixed(const uint64_t* sub_u64, int d, int K, int u_root, const int* Lu, int& n_clq, vector<CliqueHit>& hits) {
    constexpr int WS = 8 * NV;
    alignas(64) uint64_t sb[10][WS];
    int path[10];
    path[0] = u_root;

    auto record_leaf = [&](const uint64_t* leaf_cand, int start_w, int depth_now) {
        if (hits.size() >= 8) return;
        for (int w = start_w; w < WS; w++) {
            uint64_t bts = leaf_cand[w];
            while (bts) {
                int b = __builtin_ctzll(bts); bts &= bts - 1;
                CliqueHit h; h.K = K;
                for (int t = 0; t < depth_now; t++) h.idx[t] = path[t];
                h.idx[depth_now] = Lu[(w << 6) + b];
                hits.push_back(h);
                if (hits.size() >= 8) return;
            }
        }
    };

    auto rec = [&](auto&& self, int depth, int rem, int start_w, int lb) -> void {
        const uint64_t* cand = sb[depth];
        const __m512i* cand512 = (const __m512i*)cand;
        __m512i* nxt512 = (__m512i*)sb[depth + 1];
        if (rem == 1) {
            __m512i acc = _mm512_setzero_si512();
            for (int k = start_w >> 3; k < NV; k++) acc = _mm512_add_epi64(acc, _mm512_popcnt_epi64(cand512[k]));
            int c = (int)_mm512_reduce_add_epi64(acc);
            if (c > 0) { n_clq += c; record_leaf(cand, start_w, depth); }
            return;
        }
        int need_after = rem - 1, rl = lb;
        for (int w = start_w; w < WS; w++) {
            uint64_t bits = cand[w];
            int k0 = w >> 3;
            while (bits) {
                if (rl < rem) return;
                int b = __builtin_ctzll(bits); bits &= bits - 1; rl--;
                int vb = (w << 6) + b;
                const __m512i* Sb512 = (const __m512i*)&sub_u64[(size_t)vb * WS];
                __m512i acc = _mm512_setzero_si512();
                for (int k = k0; k < NV; k++)
                    acc = _mm512_add_epi64(acc, _mm512_popcnt_epi64(_mm512_and_si512(cand512[k], Sb512[k])));
                int nc = (int)_mm512_reduce_add_epi64(acc);
                if (nc >= need_after) {
                    path[depth] = Lu[vb];
                    for (int k = k0; k < NV; k++) nxt512[k] = _mm512_and_si512(cand512[k], Sb512[k]);
                    if (need_after == 1) { n_clq += nc; record_leaf(sb[depth + 1], w, depth + 1); }
                    else self(self, depth + 1, need_after, w, nc);
                }
            }
        }
    };

    int nd2 = K - 2, nd3 = K - 3;
    for (int a = 0; a <= d - (K - 1); a++) {
        const uint64_t* Sa = &sub_u64[(size_t)a * WS];
        const __m512i* Sa512 = (const __m512i*)Sa;
        int wa = a >> 6, ka = wa >> 3;
        __m512i acc0 = _mm512_setzero_si512();
        for (int k = ka; k < NV; k++) acc0 = _mm512_add_epi64(acc0, _mm512_popcnt_epi64(Sa512[k]));
        int nc = (int)_mm512_reduce_add_epi64(acc0);
        if (nc < nd2) continue;
        path[1] = Lu[a];
        int rl = nc;
        __m512i* nxt512 = (__m512i*)sb[3];
        for (int w = wa; w < WS; w++) {
            uint64_t bits = Sa[w];
            int k0 = w >> 3;
            while (bits) {
                if (rl < nd2) goto next_a;
                int b = __builtin_ctzll(bits); bits &= bits - 1; rl--;
                int vb = (w << 6) + b;
                const __m512i* Sb512 = (const __m512i*)&sub_u64[(size_t)vb * WS];
                __m512i acc = _mm512_setzero_si512();
                for (int k = k0; k < NV; k++)
                    acc = _mm512_add_epi64(acc, _mm512_popcnt_epi64(_mm512_and_si512(Sa512[k], Sb512[k])));
                int nc3 = (int)_mm512_reduce_add_epi64(acc);
                if (nc3 >= nd3) {
                    path[2] = Lu[vb];
                    for (int k = k0; k < NV; k++) nxt512[k] = _mm512_and_si512(Sa512[k], Sb512[k]);
                    rec(rec, 3, nd3, w, nc3);
                }
            }
        }
        next_a:;
    }
}

static void dfs_scalar_fallback(const uint64_t* sub, int d, int Ws, int K, int u_root, const int* Lu, int& n_clq, vector<CliqueHit>& hits) {
    vector<vector<uint64_t>> sb(10, vector<uint64_t>(Ws, 0ULL));
    int path[10]; path[0] = u_root;
    auto rec = [&](auto&& self, int depth, int rem, int start_w, int lb) -> void {
        const auto& cand = sb[depth];
        auto& nxt = sb[depth + 1];
        int need = rem - 1, rl = lb;
        for (int w = start_w; w < Ws; w++) {
            uint64_t bits = cand[w];
            while (bits) {
                if (rl < rem) return;
                int b = __builtin_ctzll(bits); bits &= bits - 1; rl--;
                int vb = (w << 6) + b;
                const uint64_t* Sb = &sub[(size_t)vb * Ws];
                int nc = 0;
                for (int w2 = w; w2 < Ws; w2++) { uint64_t m2 = cand[w2] & Sb[w2]; nxt[w2] = m2; nc += __builtin_popcountll(m2); }
                if (nc >= need) {
                    path[depth] = Lu[vb];
                    if (need == 1) {
                        n_clq += nc;
                        if (hits.size() < 8) {
                            for (int w2 = w; w2 < Ws; w2++) {
                                uint64_t b2 = nxt[w2];
                                while (b2 && hits.size() < 8) {
                                    CliqueHit h; h.K = K;
                                    for (int t = 0; t <= depth; t++) h.idx[t] = path[t];
                                    h.idx[depth + 1] = Lu[(w2 << 6) + __builtin_ctzll(b2)];
                                    hits.push_back(h); b2 &= b2 - 1;
                                }
                            }
                        }
                    } else self(self, depth + 1, need, w, nc);
                }
            }
        }
    };
    for (int a = 0; a <= d - (K - 1); a++) {
        const uint64_t* Sa = &sub[(size_t)a * Ws];
        int nc = 0; for (int w = a >> 6; w < Ws; w++) { sb[2][w] = Sa[w]; nc += __builtin_popcountll(Sa[w]); }
        if (nc >= K - 2) { path[1] = Lu[a]; rec(rec, 2, K - 2, a >> 6, nc); }
    }
}

static int choose_sub_stride(int d) {
    int W_real = (d + 63) / 64;
    int NV = (W_real + 7) >> 3;
    if (NV > 4) NV = (NV <= 6) ? 6 : (NV <= 8) ? 8 : (NV <= 12) ? 12 : (NV <= 16) ? 16 : (NV <= 24) ? 24 : NV;
    return 8 * NV;
}

static void dispatch_dfs(const uint64_t* sub, int d, int Ws, int K, int u_root, const int* Lu, int& n_clq, vector<CliqueHit>& hits) {
    int NV = Ws >> 3;
    switch (NV) {
        case 1:  dfs_fixed<1>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 2:  dfs_fixed<2>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 3:  dfs_fixed<3>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 4:  dfs_fixed<4>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 6:  dfs_fixed<6>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 8:  dfs_fixed<8>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 12: dfs_fixed<12>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 16: dfs_fixed<16>(sub, d, K, u_root, Lu, n_clq, hits); break;
        case 24: dfs_fixed<24>(sub, d, K, u_root, Lu, n_clq, hits); break;
        default: dfs_scalar_fallback(sub, d, Ws, K, u_root, Lu, n_clq, hits); break;
    }
}

#else

static void build_upper_fast(const Col13* cols, int m, int W_stride, uint64_t* adj) {
    memset(adj, 0, (size_t)m * W_stride * sizeof(uint64_t));
    for (int i = 0; i < m; i++) {
        uint64_t* row = &adj[(size_t)i * W_stride];
        const int8_t* vi = cols[i].v;
        for (int j = i + 1; j < m; j++) {
            const int8_t* vj = cols[j].v;
            int s = 0; for (int t = 0; t < 13; t++) s += (int)vi[t] * (int)vj[t];
            if (s == 0) row[j >> 6] |= (1ULL << (j & 63));
        }
    }
}
static int choose_sub_stride(int d) { return (d + 63) / 64; }
static void dispatch_dfs(const uint64_t* sub, int d, int Ws, int K, int u_root, const int* Lu, int& n_clq, vector<CliqueHit>& hits) {
    vector<vector<uint64_t>> sb(10, vector<uint64_t>(Ws, 0ULL));
    int path[10]; path[0] = u_root;
    auto rec = [&](auto&& self, int depth, int rem, int start_w, int lb) -> void {
        const auto& cand = sb[depth];
        auto& nxt = sb[depth + 1];
        int need = rem - 1, rl = lb;
        for (int w = start_w; w < Ws; w++) {
            uint64_t bits = cand[w];
            while (bits) {
                if (rl < rem) return;
                int b = __builtin_ctzll(bits); bits &= bits - 1; rl--;
                int vb = (w << 6) + b;
                const uint64_t* Sb = &sub[(size_t)vb * Ws];
                int nc = 0;
                for (int w2 = w; w2 < Ws; w2++) { uint64_t m2 = cand[w2] & Sb[w2]; nxt[w2] = m2; nc += __builtin_popcountll(m2); }
                if (nc >= need) {
                    path[depth] = Lu[vb];
                    if (need == 1) {
                        n_clq += nc;
                        if (hits.size() < 8) {
                            for (int w2 = w; w2 < Ws; w2++) {
                                uint64_t b2 = nxt[w2];
                                while (b2 && hits.size() < 8) {
                                    CliqueHit h; h.K = K;
                                    for (int t = 0; t <= depth; t++) h.idx[t] = path[t];
                                    h.idx[depth + 1] = Lu[(w2 << 6) + __builtin_ctzll(b2)];
                                    hits.push_back(h); b2 &= b2 - 1;
                                }
                            }
                        }
                    } else self(self, depth + 1, need, w, nc);
                }
            }
        }
    };
    for (int a = 0; a <= d - (K - 1); a++) {
        const uint64_t* Sa = &sub[(size_t)a * Ws];
        int nc = 0; for (int w = a >> 6; w < Ws; w++) { sb[2][w] = Sa[w]; nc += __builtin_popcountll(Sa[w]); }
        if (nc >= K - 2) { path[1] = Lu[a]; rec(rec, 2, K - 2, a >> 6, nc); }
    }
}
#endif

// Thread-local reusable workspace for zero-allocation per-orbit Stage 2 solving
struct SolveWS {
    vector<Col13> cols;
    vector<uint64_t> fwd_adj;
    vector<int> deg, ord, Lu;
    vector<Col13> sub_cols;
    vector<uint64_t> sub_buf; // aligned via posix_memalign / aligned_alloc or padded vector
    uint64_t* sub_aligned = nullptr;
    size_t sub_cap = 0;
    ~SolveWS() { if (sub_aligned) free(sub_aligned); }
    uint64_t* get_sub(size_t n_u64) {
        if (n_u64 > sub_cap) {
            if (sub_aligned) free(sub_aligned);
            sub_cap = max(n_u64, (size_t)65536);
            void* ptr = nullptr;
            int rc = posix_memalign(&ptr, 64, sub_cap * sizeof(uint64_t));
            assert(rc == 0 && ptr != nullptr);
            sub_aligned = (uint64_t*)ptr;
        }
        return sub_aligned;
    }
};

static int solve_orbit_K(const vector<Col13>& cols_in, int K, SolveWS& ws, vector<Col13>& sorted_out, vector<CliqueHit>& hits) {
    int m = (int)cols_in.size();
    if (m < K) return 0;
    int W = (m + 63) / 64;
    ws.cols = cols_in;
    ws.fwd_adj.resize((size_t)m * W);
    build_upper_fast(ws.cols.data(), m, W, ws.fwd_adj.data());

    // Ascending-degree ordering (minimizes forward neighborhood sizes!)
    ws.deg.assign(m, 0);
    for (int i = 0; i < m; i++) {
        const uint64_t* Fi = &ws.fwd_adj[(size_t)i * W];
        int d = 0;
        for (int w = i >> 6; w < W; w++) {
            uint64_t bits = Fi[w];
            d += __builtin_popcountll(bits);
            while (bits) { ws.deg[(w << 6) + __builtin_ctzll(bits)]++; bits &= bits - 1; }
        }
        ws.deg[i] += d;
    }
    ws.ord.resize(m); for (int i = 0; i < m; i++) ws.ord[i] = i;
    sort(ws.ord.begin(), ws.ord.end(), [&](int a, int b) { return ws.deg[a] < ws.deg[b]; });
    sorted_out.resize(m);
    for (int i = 0; i < m; i++) sorted_out[i] = ws.cols[ws.ord[i]];
    build_upper_fast(sorted_out.data(), m, W, ws.fwd_adj.data());

    int n_clq = 0;
    ws.Lu.reserve(1024);
    ws.sub_cols.reserve(1024);
    for (int u = 0; u <= m - K; u++) {
        const uint64_t* Fu = &ws.fwd_adj[(size_t)u * W];
        ws.Lu.clear();
        for (int w = u >> 6; w < W; w++) {
            uint64_t bits = Fu[w];
            while (bits) { ws.Lu.push_back((w << 6) + __builtin_ctzll(bits)); bits &= bits - 1; }
        }
        int d = (int)ws.Lu.size();
        if (d < K - 1) continue;
        int Ws = choose_sub_stride(d);
        ws.sub_cols.resize(d);
        for (int i = 0; i < d; i++) ws.sub_cols[i] = sorted_out[ws.Lu[i]];
        uint64_t* sub_ptr = ws.get_sub((size_t)d * Ws);
        build_upper_fast(ws.sub_cols.data(), d, Ws, sub_ptr);
        dispatch_dfs(sub_ptr, d, Ws, K, u, ws.Lu.data(), n_clq, hits);
    }
    return n_clq;
}

// =========================================================================
// STAGE 1: Sharded Lock-Striped Mass-Certified Orbit Enumeration + Prime-Order Symmetry Seeding
// =========================================================================
static constexpr int NBUCKETS = 1024;
static constexpr size_t MAX_QUEUE = 10500000;
struct OrbitStore {
    unordered_map<Key24, uint32_t, Key24Hash> maps[NBUCKETS];
    mutex mtx[NBUCKETS];
    vector<Key24> queue;
    vector<Key24> sym_queue;
    mutex qmtx, smtx;
    atomic<size_t> q_size{0}, sym_size{0};
    atomic<uint64_t> cur_mass{0};
    atomic<uint64_t> n_orbits{0};
    atomic<uint64_t> n_aut_gt1{0};

    OrbitStore() {
        for (int i = 0; i < NBUCKETS; i++) maps[i].reserve(10000);
        queue.resize(MAX_QUEUE);
        sym_queue.resize(500000);
    }

    bool insert_u13(const int B[6][13], uint64_t* aut_out = nullptr) {
        auto [mat, aut] = canonicalize_u13(B);
        if (aut_out) *aut_out = aut;
        Key24 k = pack_rref(mat);
        size_t bi = Key24Hash{}(k) & (NBUCKETS - 1);
        {
            lock_guard<mutex> lk(mtx[bi]);
            auto it = maps[bi].find(k);
            if (it != maps[bi].end()) return false;
            maps[bi].emplace(k, (uint32_t)aut);
        }
        cur_mass.fetch_add(FACT13 / aut, memory_order_relaxed);
        n_orbits.fetch_add(1, memory_order_relaxed);
        if (aut > 1) {
            n_aut_gt1.fetch_add(1, memory_order_relaxed);
            lock_guard<mutex> slk(smtx);
            size_t sp = sym_size.load(memory_order_relaxed);
            if (sp < sym_queue.size()) {
                sym_queue[sp] = k;
                sym_size.store(sp + 1, memory_order_release);
            }
        }
        {
            lock_guard<mutex> qlk(qmtx);
            size_t qp = q_size.load(memory_order_relaxed);
            assert(qp < MAX_QUEUE);
            queue[qp] = k;
            q_size.store(qp + 1, memory_order_release);
        }
        return true;
    }
};

// Enumerate ALL maximal isotropic subspaces of a small space V_sub (over F_13, dim <= 11) invariant under perm sigma!
// Wait: for prime-order sigma in S_13 (15 conjugacy classes), we simply sample / exhaust sigma-invariant subspaces
// by decomposing F_13^13 into irreducible sigma-modules!
// Specifically:
//   - For p = 13 (13-cycle): ALL invariant subspaces are cyclic codes (polynomials dividing x^13 - 1 = (x-1)^13)!
//     The UNIQUE 6D isotropic one is <(x-1)^7> (actually RS(13,6) is 1-dim of each deg 0..5, unique cyclic 6D code)!
//   - For p = 11, 7, 5, 3, 2: split coordinates into fixed coords + p-cycles.
//     Over F_13:
//       * p = 2: x^2 - 1 = (x-1)(x+1) splits completely (+1 and -1 eigenspaces)!
//         Every sigma-invariant U_13 is U_+ (+) U_- where U_+ <= V_+ (contains 1) and U_- <= V_- are BOTH isotropic!
//         For k 2-cycles (k = 1..6) and f = 13 - 2k fixed coords:
//           dim(V_+) = f + k (contains 1), dim(V_-) = k.
//           Max isotropic dims: (d_+ in 1..floor((f+k)/2), d_- in 0..floor(k/2)) with d_+ + d_- = 6!
//           Since (f+k) + k = 13, floor((f+k-1)/2) + floor(k/2) = 5 (for k even) or 5 (for k odd)!
//           We can enumerate/heavily sample ALL (U_+, U_-) directly!
//       * p = 3: 3 | 12 so F_13 has primitive 3rd roots of unity (omega = 3, omega^2 = 9)!
//         Every 3-cycle splits into 3 1D eigenspaces (1, 3, 9), with V_3 and V_9 paired dual isotropic!
//         So U = U_1 (+) U_3 (+) U_9 where U_1 isotropic in V_1, and U_9 <= U_3^perp in V_9!
//       * p = 5, 7, 11: minimal polynomial of primitive p-th root over F_13 has degree:
//           p=5: ord_5(13)=4 -> 1 irreduc 4D block per 5-cycle!
//           p=7: ord_7(13)=2 -> three 2D blocks per 7-cycle!
//           p=11: ord_11(13)=10 -> one 10D block per 11-cycle!
// Let's write a clean, general sigma-invariant random + exact seeder for ALL 15 prime-order cycle types!
static void seed_symmetric_orbits(OrbitStore& store, int nthreads) {
    auto t0 = chrono::steady_clock::now();
    vector<array<int, 78>> cands;
    unordered_set<Key24, Key24Hash> raw_seen;
    auto push_cand = [&](const int B[6][13]) {
        if (!is_valid_u13(B)) return;
        int T[6][13]; memcpy(T, B, sizeof(T));
        rref13(T, 6);
        Mat6x13 m; for (int r = 0; r < 6; r++) for (int c = 0; c < 13; c++) m[r * 13 + c] = (int8_t)T[r][c];
        Key24 k = pack_rref(m);
        if (!raw_seen.insert(k).second) return;
        array<int, 78> a;
        memcpy(a.data(), T, sizeof(T));
        cands.push_back(a);
    };

    // 1. RS(13, 6) (order 13, |Aut| = 156!)
    {
        int B_rs[6][13];
        for (int d = 0; d < 6; d++)
            for (int x = 0; x < 13; x++) { int p = 1; for (int k = 0; k < d; k++) p = p * x % 13; B_rs[d][x] = p; }
        push_cand(B_rs);
    }
    // 1b. S_6 paired zero-sum spaces {(w, c*w, 0) : sum(w)=0} + <1> for c in {5, 8} (|Aut| = 720!)
    for (int cmul : {5, 8}) {
        int B[6][13] = {};
        for (int t = 0; t < 13; t++) B[0][t] = 1;
        for (int j = 0; j < 5; j++) {
            B[1 + j][0] = 12; B[1 + j][j + 1] = 1;
            B[1 + j][6] = (12 * cmul) % 13; B[1 + j][6 + j + 1] = cmul;
        }
        push_cand(B);
    }

    // Helper: complete a sigma-invariant isotropic subspace given an eigenspace decomposition
    // For p = 2 (k = 1..6 2-cycles): V_+ has dim 13-k (basis: 1 on each fixed, (1,1) on each pair),
    // V_- has dim k (basis: (1,-1) on each pair). Note V_+ perp V_-!
    // Complete random isotropic U_+ in V_+ (containing 1, dim d_+) and U_- in V_- (dim d_-) with d_+ + d_- = 6!
    auto complete_in_subspace = [](RNG& rng, const vector<array<int, 13>>& V, int target_dim,
                                   const vector<array<int, 13>>& init_rows, int out[][13]) -> bool {
        int r = (int)init_rows.size();
        for (int i = 0; i < r; i++) memcpy(out[i], init_rows[i].data(), 13 * sizeof(int));
        int dimV = (int)V.size();
        for (; r < target_dim; r++) {
            // Find vectors in V orthogonal to out[0..r-1]
            // Build r x dimV system A[i][j] = out[i] . V[j] (mod 13)
            int A[13][13] = {};
            for (int i = 0; i < r; i++)
                for (int j = 0; j < dimV; j++) {
                    int s = 0; for (int t = 0; t < 13; t++) s += out[i][t] * V[j][t];
                    A[i][j] = s % 13;
                }
            // RREF on A (r x dimV)
            int piv[13]; int row = 0;
            for (int col = 0; col < dimV && row < r; col++) {
                int sel = -1; for (int i = row; i < r; i++) if (A[i][col] != 0) { sel = i; break; }
                if (sel == -1) continue;
                for (int j = 0; j < dimV; j++) swap(A[row][j], A[sel][j]);
                int inv = INV13[A[row][col]];
                for (int j = 0; j < dimV; j++) A[row][j] = A[row][j] * inv % 13;
                for (int i = 0; i < r; i++) if (i != row && A[i][col] != 0) {
                    int f = A[i][col];
                    for (int j = 0; j < dimV; j++) A[i][j] = (A[i][j] - f * A[row][j] + 169) % 13;
                }
                piv[row++] = col;
            }
            bool is_p[13] = {}; for (int i = 0; i < row; i++) is_p[piv[i]] = true;
            vector<array<int, 13>> N;
            for (int c = 0; c < dimV; c++) if (!is_p[c]) {
                array<int, 13> vec{};
                for (int t = 0; t < 13; t++) vec[t] = V[c][t];
                for (int i = 0; i < row; i++) {
                    int coef = (13 - A[i][c]) % 13;
                    if (coef) for (int t = 0; t < 13; t++) vec[t] = (vec[t] + coef * V[piv[i]][t]) % 13;
                }
                N.push_back(vec);
            }
            int nf = (int)N.size();
            if (nf == 0) return false;
            bool ok = false;
            for (int tr = 0; tr < 120; tr++) {
                int u[13] = {}, w[13] = {};
                for (int k = 0; k < nf; k++) {
                    int a = rng.rint(13), b = rng.rint(13);
                    for (int t = 0; t < 13; t++) { u[t] = (u[t]+a*N[k][t])%13; w[t] = (w[t]+b*N[k][t])%13; }
                }
                int uu=0, uw=0, ww=0;
                for (int t = 0; t < 13; t++) { uu=(uu+u[t]*u[t])%13; uw=(uw+u[t]*w[t])%13; ww=(ww+w[t]*w[t])%13; }
                int cand[13]; bool iso = false;
                if (uu == 0) { memcpy(cand, u, sizeof(cand)); iso = true; }
                else if (ww == 0) { memcpy(cand, w, sizeof(cand)); iso = true; }
                else {
                    int disc = (uw*uw - uu*ww%13 + 13)%13, sq = -1;
                    for (int x = 0; x < 13; x++) if (x*x%13 == disc) { sq = x; break; }
                    if (sq >= 0) {
                        int tv = ((13-uw+sq)%13)*INV13[ww]%13;
                        for (int t = 0; t < 13; t++) cand[t] = (u[t]+tv*w[t])%13;
                        iso = true;
                    }
                }
                if (!iso) continue;
                int T[13][13]; memcpy(T, out, (size_t)r*13*sizeof(int)); memcpy(T[r], cand, 13*sizeof(int));
                if (rref13(T, r+1) == r+1) { memcpy(out[r], cand, 13*sizeof(int)); ok = true; break; }
            }
            if (!ok) return false;
        }
        return true;
    };

    RNG rng(0x5EED1313ULL);
    // 2. Order-2 (k = 1..6 transpositions)
    for (int k = 1; k <= 6; k++) {
        vector<array<int, 13>> Vp, Vm;
        for (int i = 0; i < k; i++) {
            array<int, 13> p{}, m{};
            p[2*i] = 1; p[2*i+1] = 1; Vp.push_back(p);
            m[2*i] = 1; m[2*i+1] = 12; Vm.push_back(m);
        }
        for (int i = 2*k; i < 13; i++) { array<int, 13> p{}; p[i] = 1; Vp.push_back(p); }
        array<int, 13> ones; ones.fill(1);
        for (int dm = 0; dm <= k / 2; dm++) {
            int dp = 6 - dm;
            if (dp < 1 || dp > (int)Vp.size() / 2 + 1) continue;
            int trials = (k >= 4) ? 8000 : 1500;
            for (int tr = 0; tr < trials; tr++) {
                int Bp[6][13], Bm[6][13], B[6][13];
                if (!complete_in_subspace(rng, Vp, dp, {ones}, Bp)) continue;
                if (dm > 0 && !complete_in_subspace(rng, Vm, dm, {}, Bm)) continue;
                for (int i = 0; i < dp; i++) memcpy(B[i], Bp[i], 13*sizeof(int));
                for (int i = 0; i < dm; i++) memcpy(B[dp+i], Bm[i], 13*sizeof(int));
                push_cand(B);
            }
        }
    }

    // 3. Order-3 (k = 1..4 3-cycles, primitive 3rd root w = 3, w^2 = 9 mod 13!)
    // Note: V_3 and V_9 are ALREADY totally isotropic (1 + 3^2 + 9^2 = 1+9+81 = 91 == 0 mod 13!),
    // and V_3 . V_9 is non-degenerate! So for ANY subspace U_3 <= V_3 of dim d3, U_9 = U_3^perp cap V_9 has dim k - d3!
    // And U_1 <= V_1 (dim 13 - 2k, containing 1) is isotropic of dim d1 = 6 - k!
    for (int k = 1; k <= 4; k++) {
        vector<array<int, 13>> V1, V3, V9;
        for (int i = 0; i < k; i++) {
            array<int, 13> e1{}, e3{}, e9{};
            e1[3*i]=1; e1[3*i+1]=1; e1[3*i+2]=1; V1.push_back(e1);
            e3[3*i]=1; e3[3*i+1]=3; e3[3*i+2]=9; V3.push_back(e3);
            e9[3*i]=1; e9[3*i+1]=9; e9[3*i+2]=3; V9.push_back(e9);
        }
        for (int i = 3*k; i < 13; i++) { array<int, 13> e1{}; e1[i]=1; V1.push_back(e1); }
        int d1 = 6 - k;
        array<int, 13> ones; ones.fill(1);
        for (int d3 = 0; d3 <= k; d3++) {
            int d9 = k - d3;
            int trials = (k >= 3) ? 4000 : 1000;
            for (int tr = 0; tr < trials; tr++) {
                int B1[6][13], B[6][13];
                if (!complete_in_subspace(rng, V1, d1, {ones}, B1)) continue;
                // Pick random d3-dim subspace U3 of V3 (basis rows in F_13^k)
                int U3c[4][13] = {};
                if (d3 > 0) {
                    int tries = 0;
                    while (tries++ < 50) {
                        for (int r = 0; r < d3; r++) for (int c = 0; c < k; c++) U3c[r][c] = rng.rint(13);
                        int T[4][13]; memcpy(T, U3c, sizeof(T));
                        if (rref13(T, d3) == d3) break;
                    }
                }
                // U9 is orthogonal complement of U3c in F_13^k (under standard dot since e3[i] . e9[j] = 3*delta_ij!)
                int U9c[13][13] = {};
                int nf9 = (d3 == 0) ? k : 0;
                if (d3 == 0) { for (int i = 0; i < k; i++) U9c[i][i] = 1; }
                else {
                    // Nullspace of U3c (d3 x k)
                    int T[4][13]; memcpy(T, U3c, sizeof(T));
                    int piv[13]; int np = rref13(T, d3, piv);
                    bool isp[13] = {}; for (int i = 0; i < np; i++) isp[piv[i]] = true;
                    for (int c = 0; c < k; c++) if (!isp[c]) {
                        U9c[nf9][c] = 1;
                        for (int i = 0; i < np; i++) U9c[nf9][piv[i]] = (13 - T[i][c]) % 13;
                        nf9++;
                    }
                }
                if (nf9 != d9) continue;
                int row = 0;
                for (int i = 0; i < d1; i++) memcpy(B[row++], B1[i], 13*sizeof(int));
                for (int i = 0; i < d3; i++) {
                    memset(B[row], 0, 13*sizeof(int));
                    for (int j = 0; j < k; j++) if (U3c[i][j])
                        for (int t = 0; t < 13; t++) B[row][t] = (B[row][t] + U3c[i][j] * V3[j][t]) % 13;
                    row++;
                }
                for (int i = 0; i < d9; i++) {
                    memset(B[row], 0, 13*sizeof(int));
                    for (int j = 0; j < k; j++) if (U9c[i][j])
                        for (int t = 0; t < 13; t++) B[row][t] = (B[row][t] + U9c[i][j] * V9[j][t]) % 13;
                    row++;
                }
                if (row == 6) push_cand(B);
            }
        }
    }

    // 4. Order-4 (1..3 4-cycles, i=5 mod 13!)
    for (int k = 1; k <= 3; k++) {
        vector<array<int, 13>> V1, Vm, V5, V8;
        for (int i = 0; i < k; i++) {
            array<int, 13> e1{}, em{}, e5{}, e8{};
            e1[4*i]=1; e1[4*i+1]=1;  e1[4*i+2]=1;  e1[4*i+3]=1;  V1.push_back(e1);
            em[4*i]=1; em[4*i+1]=12; em[4*i+2]=1;  em[4*i+3]=12; Vm.push_back(em);
            e5[4*i]=1; e5[4*i+1]=5;  e5[4*i+2]=12; e5[4*i+3]=8;  V5.push_back(e5);
            e8[4*i]=1; e8[4*i+1]=8;  e8[4*i+2]=12; e8[4*i+3]=5;  V8.push_back(e8);
        }
        for (int i = 4*k; i < 13; i++) { array<int, 13> e1{}; e1[i]=1; V1.push_back(e1); }
        array<int, 13> ones; ones.fill(1);
        for (int dm = 0; dm <= k / 2; dm++) {
            int d1 = 6 - k - dm;
            if (d1 < 1) continue;
            for (int d5 = 0; d5 <= k; d5++) {
                int d8 = k - d5;
                for (int tr = 0; tr < 1000; tr++) {
                    int B1[6][13], Bm[6][13], B[6][13];
                    if (!complete_in_subspace(rng, V1, d1, {ones}, B1)) continue;
                    if (dm > 0 && !complete_in_subspace(rng, Vm, dm, {}, Bm)) continue;
                    int U5c[4][13] = {}, U8c[13][13] = {};
                    if (d5 > 0) {
                        for (int tries = 0; tries < 50; tries++) {
                            for (int r = 0; r < d5; r++) for (int c = 0; c < k; c++) U5c[r][c] = rng.rint(13);
                            int T[4][13]; memcpy(T, U5c, sizeof(T));
                            if (rref13(T, d5) == d5) break;
                        }
                    }
                    int nf8 = (d5 == 0) ? k : 0;
                    if (d5 == 0) { for (int i = 0; i < k; i++) U8c[i][i] = 1; }
                    else {
                        int T[4][13]; memcpy(T, U5c, sizeof(T));
                        int piv[13]; int np = rref13(T, d5, piv);
                        bool isp[13] = {}; for (int i = 0; i < np; i++) isp[piv[i]] = true;
                        for (int c = 0; c < k; c++) if (!isp[c]) {
                            U8c[nf8][c] = 1;
                            for (int i = 0; i < np; i++) U8c[nf8][piv[i]] = (13 - T[i][c]) % 13;
                            nf8++;
                        }
                    }
                    if (nf8 != d8) continue;
                    int row = 0;
                    for (int i = 0; i < d1; i++) memcpy(B[row++], B1[i], 13*sizeof(int));
                    for (int i = 0; i < dm; i++) memcpy(B[row++], Bm[i], 13*sizeof(int));
                    for (int i = 0; i < d5; i++) {
                        memset(B[row], 0, 13*sizeof(int));
                        for (int j = 0; j < k; j++) if (U5c[i][j])
                            for (int t = 0; t < 13; t++) B[row][t] = (B[row][t] + U5c[i][j] * V5[j][t]) % 13;
                        row++;
                    }
                    for (int i = 0; i < d8; i++) {
                        memset(B[row], 0, 13*sizeof(int));
                        for (int j = 0; j < k; j++) if (U8c[i][j])
                            for (int t = 0; t < 13; t++) B[row][t] = (B[row][t] + U8c[i][j] * V8[j][t]) % 13;
                        row++;
                    }
                    if (row == 6) push_cand(B);
                }
            }
        }
    }

    // 5. Order-5 (two 5-cycles + 3 fixed): (w, 5w) and (w, 8w) paired 4D isotropic + 2D in V_1
    {
        vector<array<int, 13>> V1;
        {
            array<int, 13> a{}, b{}, c{}, d{}, e{};
            for (int t = 0; t < 5; t++) a[t] = 1;
            for (int t = 5; t < 10; t++) b[t] = 1;
            c[10] = 1; d[11] = 1; e[12] = 1;
            V1 = {a, b, c, d, e};
        }
        array<int, 13> ones; ones.fill(1);
        for (int cmul : {5, 8}) {
            for (int sh = 0; sh < 5; sh++) {
                for (int tr = 0; tr < 300; tr++) {
                    int B1[6][13], B[6][13];
                    if (!complete_in_subspace(rng, V1, 2, {ones}, B1)) continue;
                    memcpy(B[0], B1[0], 13*sizeof(int));
                    memcpy(B[1], B1[1], 13*sizeof(int));
                    for (int j = 0; j < 4; j++) {
                        memset(B[2 + j], 0, 13*sizeof(int));
                        B[2 + j][0] = 12; B[2 + j][j + 1] = 1;
                        B[2 + j][5 + (0 + sh) % 5] = (12 * cmul) % 13;
                        B[2 + j][5 + (j + 1 + sh) % 5] = cmul;
                    }
                    push_cand(B);
                }
            }
        }
    }

    // Parallel canonicalization + insertion across all threads!
    atomic<size_t> nxt{0};
    vector<thread> sths;
    for (int tid = 0; tid < nthreads; tid++) {
        sths.emplace_back([&]() {
            while (true) {
                size_t idx = nxt.fetch_add(16);
                if (idx >= cands.size()) break;
                size_t end = min(cands.size(), idx + 16);
                for (size_t i = idx; i < end; i++) {
                    int B[6][13];
                    memcpy(B, cands[i].data(), sizeof(B));
                    store.insert_u13(B);
                }
            }
        });
    }
    for (auto& th : sths) th.join();

    printf("Pre-seeded %llu symmetric orbits (from %zu unique RREFs, |Aut|>1: %llu) in %.2fs, mass=%.6f%%\n",
           (unsigned long long)store.n_orbits.load(), cands.size(),
           (unsigned long long)store.n_aut_gt1.load(),
           chrono::duration<double>(chrono::steady_clock::now() - t0).count(),
           100.0 * (double)store.cur_mass.load() / (double)MASS13);
    fflush(stdout);
}

static void run_stage1(const string& out_path, int nthreads) {
    auto t0 = chrono::steady_clock::now();
    OrbitStore store;
    seed_symmetric_orbits(store, nthreads);

    // Parallel BFS + neighbor expansion from queue + random sampling fallback until cur_mass == MASS13!
    // Wait: during the first phase (cur_mass < 99.9% MASS13), threads pick a random orbit from the queue,
    // drop a random hyperplane V5, and insert all 14 isotropic extensions!
    // Also: whenever ANY orbit with |Aut| >= 4 is found, expand extra hyperplanes around it to catch nearby high-|Aut| orbits!
    atomic<uint64_t> tot_canons{0};
    atomic<bool> done{false};

    vector<thread> ths;
    for (int tid = 0; tid < nthreads; tid++) {
        ths.emplace_back([&, tid]() {
            RNG rng(0x13131313ULL ^ ((uint64_t)(tid + 1) * 0x9e3779b97f4a7c15ULL));
            while (!done.load(memory_order_relaxed) && !g_stop.load(memory_order_relaxed)) {
                uint64_t cm = store.cur_mass.load(memory_order_relaxed);
                if (cm >= MASS13) { done.store(true); break; }
                uint64_t rem_mass = MASS13 - cm;
                int B[6][13];
                bool tail_sym = (rem_mass < 500ULL * FACT13) && ((rem_mass % FACT13) != 0) && (rng.rint(2) == 0);
                bool use_bfs = tail_sym || (rng.rint(20) != 0);
                if (use_bfs) {
                    Key24 k;
                    if (tail_sym) {
                        size_t ssz = store.sym_size.load(memory_order_acquire);
                        if (ssz == 0) continue;
                        k = store.sym_queue[(size_t)(rng.next() % ssz)];
                    } else {
                        size_t qsz = store.q_size.load(memory_order_acquire);
                        if (qsz == 0) continue;
                        k = store.queue[(size_t)(rng.next() % qsz)];
                    }
                    unpack_rref(k, B);
                    // Normalize col0 = 0 to drop 1 of 5 basis vectors + random mix
                    int T[6][13];
                    for (int i = 0; i < 6; i++) { int c0 = B[i][0]; for (int t = 0; t < 13; t++) T[i][t] = (B[i][t] - c0 + 13) % 13; }
                    rref13(T, 6);
                    int mix[5][13]; for (int i = 0; i < 5; i++) memcpy(mix[i], T[i], 13*sizeof(int));
                    int drop = rng.rint(5);
                    if (drop != 4) for (int t = 0; t < 13; t++) swap(mix[drop][t], mix[4][t]);
                    int V5[5][13]; for (int t = 0; t < 13; t++) V5[0][t] = 1;
                    for (int j = 0; j < 4; j++) {
                        int a = rng.rint(13);
                        if (a) for (int t = 0; t < 13; t++) mix[j][t] = (mix[j][t] + a * mix[4][t]) % 13;
                        memcpy(V5[j + 1], mix[j], 13*sizeof(int));
                    }
                    auto exts = all_14_u13_ext(V5);
                    for (const auto& ext : exts) {
                        if (store.cur_mass.load(memory_order_relaxed) >= MASS13) { done.store(true); break; }
                        int Bn[6][13]; memcpy(Bn, V5, 5*13*sizeof(int)); memcpy(Bn[5], ext.data(), 13*sizeof(int));
                        store.insert_u13(Bn);
                        tot_canons.fetch_add(1, memory_order_relaxed);
                    }
                } else {
                    for (int t = 0; t < 13; t++) B[0][t] = 1;
                    if (!complete_u13(rng, B, 1)) continue;
                    store.insert_u13(B);
                    tot_canons.fetch_add(1, memory_order_relaxed);
                }
            }
        });
    }

    // Progress reporter on main thread
    while (!done.load(memory_order_relaxed) && !g_stop.load(memory_order_relaxed)) {
        this_thread::sleep_for(chrono::seconds(5));
        uint64_t cm = store.cur_mass.load(memory_order_relaxed);
        uint64_t no = store.n_orbits.load(memory_order_relaxed);
        uint64_t tc = tot_canons.load(memory_order_relaxed);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        uint64_t rem_mass = (cm <= MASS13) ? (MASS13 - cm) : 0;
        uint64_t aut_den = 1;
        if (rem_mass > 0 && (rem_mass % FACT13) != 0) {
            uint64_t a = rem_mass, b = FACT13;
            while (b) { uint64_t t = a % b; a = b; b = t; }
            aut_den = FACT13 / a;
        }
        printf("[Stage1 t=%6.1fs] orbits=%8llu (|Aut|>1: %6llu) | mass=%.6f%% (rem=%llu = %.4f unit, den=%llu) | %.1fk canons/s\n",
               dt, (unsigned long long)no, (unsigned long long)store.n_aut_gt1.load(),
               100.0 * (double)cm / (double)MASS13, (unsigned long long)rem_mass,
               (double)rem_mass / (double)FACT13, (unsigned long long)aut_den, tc / dt / 1000.0);
        fflush(stdout);
        if (cm >= MASS13) done.store(true);
    }
    for (auto& th : ths) th.join();

    if (g_stop.load()) { printf("Interrupted during Stage 1.\n"); exit(1); }
    assert(store.cur_mass.load() == MASS13);
    double dt_enum = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("STAGE 1 MASS VERIFIED EXACTLY! %llu S_13-orbits, mass = %llu == MASS13 (%.1fs)\n",
           (unsigned long long)store.n_orbits.load(), (unsigned long long)store.cur_mass.load(), dt_enum);

    // Compute exact Latin-line count L(U_13) for every orbit in parallel, then sort descending by L!
    auto t1 = chrono::steady_clock::now();
    vector<OrbitRec> recs;
    recs.reserve((size_t)store.n_orbits.load());
    for (int bi = 0; bi < NBUCKETS; bi++)
        for (const auto& kv : store.maps[bi])
            recs.push_back({kv.first, kv.second, 0, 0});
    assert(recs.size() == store.n_orbits.load());

    atomic<size_t> nxt{0};
    vector<thread> lths;
    for (int tid = 0; tid < nthreads; tid++) {
        lths.emplace_back([&]() {
            while (true) {
                size_t start = nxt.fetch_add(1024);
                if (start >= recs.size()) break;
                size_t end = min(recs.size(), start + 1024);
                for (size_t i = start; i < end; i++) {
                    int B[6][13]; unpack_rref(recs[i].key, B);
                    recs[i].lines = (uint16_t)count_latin_lines(B);
                }
            }
        });
    }
    for (auto& th : lths) th.join();

    // Sort descending by (lines, key) so highest-L enriched orbits are ALWAYS searched first AND order is deterministic!
    sort(recs.begin(), recs.end(), [](const OrbitRec& a, const OrbitRec& b) {
        if (a.lines != b.lines) return a.lines > b.lines;
        return a.key < b.key;
    });

    // Double-check exact mass sum across sorted vector!
    uint64_t check_mass = 0;
    for (const auto& r : recs) check_mass += FACT13 / r.aut;
    assert(check_mass == MASS13);

    FILE* f = fopen(out_path.c_str(), "wb");
    assert(f != nullptr);
    FileHeader hdr{FILE_MAGIC, (uint64_t)recs.size(), check_mass, 0};
    assert(fwrite(&hdr, sizeof(hdr), 1, f) == 1);
    assert(fwrite(recs.data(), sizeof(OrbitRec), recs.size(), f) == recs.size());
    fclose(f);
    double dt_sort = chrono::duration<double>(chrono::steady_clock::now() - t1).count();
    printf("Wrote %s (%zu orbits, %.1f MB, max L=%u, med L=%u, min L=%u) in %.1fs (total %.1fs)\n",
           out_path.c_str(), recs.size(), (double)(sizeof(hdr) + recs.size()*sizeof(OrbitRec)) / (1024.0*1024.0),
           recs.front().lines, recs[recs.size()/2].lines, recs.back().lines, dt_sort, dt_enum + dt_sort);
}

// =========================================================================
// STAGE 2: Sharded Checkpointed Exact 9-Clique Search
// =========================================================================
static void write_state_atomic(const string& path, uint64_t next_k, uint64_t done_cnt, uint64_t done_mass, uint64_t found9, double secs) {
    string tmp = path + ".tmp";
    FILE* f = fopen(tmp.c_str(), "w");
    if (!f) return;
    fprintf(f, "next_k=%llu\ndone_cnt=%llu\ndone_mass=%llu\nfound9=%llu\nsecs=%.2f\n",
            (unsigned long long)next_k, (unsigned long long)done_cnt, (unsigned long long)done_mass,
            (unsigned long long)found9, secs);
    fflush(f);
    fclose(f);
    rename(tmp.c_str(), path.c_str());
}

static bool read_state(const string& path, uint64_t& next_k, uint64_t& done_cnt, uint64_t& done_mass, uint64_t& found9, double& secs) {
    FILE* f = fopen(path.c_str(), "r");
    if (!f) return false;
    unsigned long long a=0, b=0, c=0, d=0; double e=0;
    int r = fscanf(f, "next_k=%llu\ndone_cnt=%llu\ndone_mass=%llu\nfound9=%llu\nsecs=%lf\n", &a, &b, &c, &d, &e);
    fclose(f);
    if (r == 5) { next_k = a; done_cnt = b; done_mass = c; found9 = d; secs = e; return true; }
    return false;
}

static int run_stage2(const string& bin_path, int shard_id, int num_shards, const string& state_path, int nthreads, bool stop_on_find) {
    FILE* f = fopen(bin_path.c_str(), "rb");
    assert(f != nullptr);
    FileHeader hdr;
    assert(fread(&hdr, sizeof(hdr), 1, f) == 1);
    assert(hdr.magic == FILE_MAGIC && hdr.total_mass == MASS13);
    size_t N = (size_t)hdr.num_orbits;
    vector<OrbitRec> recs(N);
    assert(fread(recs.data(), sizeof(OrbitRec), N, f) == N);
    fclose(f);

    // Verify full file mass integrity before trusting it!
    uint64_t full_mass = 0;
    for (size_t i = 0; i < N; i++) full_mass += FACT13 / recs[i].aut;
    assert(full_mass == MASS13);

    // Build this shard's orbit index list: i = shard_id, shard_id + num_shards, ...
    vector<size_t> my_idx;
    my_idx.reserve(N / num_shards + 2);
    uint64_t shard_total_mass = 0;
    for (size_t i = (size_t)shard_id; i < N; i += (size_t)num_shards) {
        my_idx.push_back(i);
        shard_total_mass += FACT13 / recs[i].aut;
    }
    size_t M = my_idx.size();

    uint64_t resume_k = 0, prev_done = 0, prev_mass = 0, prev_found = 0;
    double prev_secs = 0.0;
    if (!state_path.empty() && read_state(state_path, resume_k, prev_done, prev_mass, prev_found, prev_secs)) {
        printf("Resuming shard %d/%d from k=%llu/%zu (prev_done=%llu, prev_found=%llu, prev_secs=%.1fs)\n",
               shard_id, num_shards, (unsigned long long)resume_k, M,
               (unsigned long long)prev_done, (unsigned long long)prev_found, prev_secs);
    } else {
        printf("Starting shard %d/%d: %zu / %zu orbits, shard_mass=%llu, %d threads\n",
               shard_id, num_shards, M, N, (unsigned long long)shard_total_mass, nthreads);
    }
    fflush(stdout);

    // Process in chunks of CHUNK=256 so checkpoint resume_k is exact with zero skipped or double-counted orbits,
    // and every chunk finishes well within GCP's 30s Spot preemption window even at top-tail L!
    const size_t CHUNK = 256;
    auto t0 = chrono::steady_clock::now();
    uint64_t cur_k = resume_k;
    uint64_t done_cnt = prev_done;
    uint64_t done_mass = prev_mass;
    uint64_t found9 = prev_found;
    mutex out_mtx;

    while (cur_k < M && !g_stop.load(memory_order_relaxed)) {
        size_t chunk_end = min(M, (size_t)cur_k + CHUNK);
        atomic<size_t> nxt{(size_t)cur_k};
        atomic<uint64_t> chunk_found{0}, chunk_mass{0}, chunk_done{0};

        vector<thread> ths;
        for (int tid = 0; tid < nthreads; tid++) {
            ths.emplace_back([&]() {
                SolveWS ws;
                vector<Col13> sc;
                vector<CliqueHit> hits;
                while (true) {
                    size_t k = nxt.fetch_add(1);
                    if (k >= chunk_end) break;
                    size_t oi = my_idx[k];
                    int B[6][13]; unpack_rref(recs[oi].key, B);
                    auto cols = enum_latin_u13(B);
                    hits.clear();
                    int n9 = solve_orbit_K(cols, 9, ws, sc, hits);
                    chunk_done.fetch_add(1, memory_order_relaxed);
                    chunk_mass.fetch_add(FACT13 / recs[oi].aut, memory_order_relaxed);
                    if (n9 > 0) {
                        chunk_found.fetch_add((uint64_t)n9);
                        lock_guard<mutex> lk(out_mtx);
                        printf("\n*** JACKPOT!! FOUND %d OLH(13, 9) IN ORBIT idx=%zu (L=%u, aut=%u)!! ***\n",
                               n9, oi, recs[oi].lines, recs[oi].aut);
                        for (const auto& h : hits) {
                            assert(verify_olh13(sc, h.idx, 9));
                            FILE* df = fopen("FOUND_OLH13_9.txt", "a");
                            for (int r = 0; r < 13; r++) {
                                for (int c = 0; c < 9; c++) {
                                    int val = (int)sc[h.idx[c]].v[r] * 2;
                                    printf("%3d%s", val, c == 8 ? "\n" : " ");
                                    if (df) fprintf(df, "%d%s", val, c == 8 ? "\n" : " ");
                                }
                            }
                            if (df) { fprintf(df, "\n"); fflush(df); fclose(df); }
                            printf("VERIFIED EXACT OLH(13, 9) AND SAVED TO FOUND_OLH13_9.txt!\n");
                        }
                        fflush(stdout);
                        if (stop_on_find) g_stop.store(true);
                    }
                }
            });
        }
        for (auto& th : ths) th.join();

        done_cnt += chunk_done.load();
        done_mass += chunk_mass.load();
        found9 += chunk_found.load();
        cur_k = chunk_end;
        double dt = prev_secs + chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (!state_path.empty()) write_state_atomic(state_path, cur_k, done_cnt, done_mass, found9, dt);

        double session_dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        double rate = (done_cnt - prev_done) / max(0.01, session_dt);
        double eta_h = (M - cur_k) / max(0.01, rate) / 3600.0;
        printf("[Shard %d/%d] %8llu/%zu (%.2f%%) | cur_L=%3u | rate=%5.1f orb/s | ETA=%5.2fh | found9=%llu\n",
               shard_id, num_shards, (unsigned long long)cur_k, M, 100.0 * cur_k / M,
               recs[my_idx[cur_k - 1]].lines, rate, eta_h, (unsigned long long)found9);
        fflush(stdout);
    }

    double tot_secs = prev_secs + chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (cur_k == M) {
        assert(done_cnt == M && done_mass == shard_total_mass);
        string done_path = "DONE_shard_" + to_string(shard_id) + ".txt";
        FILE* df = fopen(done_path.c_str(), "w");
        if (df) {
            fprintf(df, "shard=%d/%d\norbits=%llu\nmass=%llu\nfound9=%llu\nsecs=%.2f\n",
                    shard_id, num_shards, (unsigned long long)done_cnt, (unsigned long long)done_mass,
                    (unsigned long long)found9, tot_secs);
            fclose(df);
        }
        printf("SHARD %d/%d COMPLETE: %llu orbits, exact mass=%llu, found9=%llu, total %.1fs\n",
               shard_id, num_shards, (unsigned long long)done_cnt, (unsigned long long)done_mass,
               (unsigned long long)found9, tot_secs);
        return 0;
    } else if (stop_on_find && found9 > 0) {
        printf("SHARD %d/%d STOPPED ON FIND: %llu OLH(13,9) found at %llu/%zu (%.1fs)\n",
               shard_id, num_shards, (unsigned long long)found9, (unsigned long long)cur_k, M, tot_secs);
        return 0;
    } else {
        printf("SHARD %d/%d PAUSED cleanly at %llu/%zu (found9=%llu, %.1fs)\n",
               shard_id, num_shards, (unsigned long long)cur_k, M, (unsigned long long)found9, tot_secs);
        return 10;
    }
}

// =========================================================================
// AUDIT & BENCHMARK MODES
// =========================================================================
static void run_audit() {
    printf("=== FULL AUDIT OF olh13_9_check (%s) ===\n",
#if defined(USE_NEON_SMMLA)
           "ARM64 NEON SMMLA + vcntq_u8"
#elif defined(USE_AVX512_VNNI)
           "x86-64 AVX-512 VNNI (VPDPBUSD) + VPOPCNTDQ"
#else
           "Portable Scalar Fallback"
#endif
    );

    // 1. Canonicalizer & pack/unpack exactness on RS(13,6), S_6 paired, 4x(1,3,9), + 40 random U_13s x 5 perms
    RNG rng(0xABCD1313ULL);
    auto check_perm_inv = [&](const int B[6][13], const char* name, uint64_t expected_aut) {
        auto t0 = chrono::steady_clock::now();
        auto [c0, a0] = canonicalize_u13(B);
        double ms = chrono::duration<double, milli>(chrono::steady_clock::now() - t0).count();
        if (expected_aut > 0) assert(a0 == expected_aut);
        Key24 k0 = pack_rref(c0);
        int Bu[6][13]; unpack_rref(k0, Bu);
        for (int r = 0; r < 6; r++) for (int c = 0; c < 13; c++) assert(Bu[r][c] == c0[r * 13 + c]);
        for (int tr = 0; tr < 5; tr++) {
            int perm[13]; for (int t = 0; t < 13; t++) perm[t] = t;
            for (int t = 12; t > 0; t--) swap(perm[t], perm[rng.rint(t + 1)]);
            int Bp[6][13];
            for (int r = 0; r < 6; r++) for (int t = 0; t < 13; t++) Bp[r][t] = B[r][perm[t]];
            auto [cp, ap] = canonicalize_u13(Bp);
            assert(cp == c0 && ap == a0);
        }
        printf("  [OK] %s: |Aut| = %llu (%.2f ms, 5 random perms invariant)\n",
               name, (unsigned long long)a0, ms);
    };

    int B_rs[6][13];
    for (int d = 0; d < 6; d++)
        for (int x = 0; x < 13; x++) { int p = 1; for (int k = 0; k < d; k++) p = p * x % 13; B_rs[d][x] = p; }
    check_perm_inv(B_rs, "RS(13, 6)", 156);

    int B_s6[6][13] = {};
    for (int t = 0; t < 13; t++) B_s6[0][t] = 1;
    for (int j = 0; j < 5; j++) { B_s6[1+j][0] = 12; B_s6[1+j][j+1] = 1; B_s6[1+j][6] = 8; B_s6[1+j][6+j+1] = 5; }
    assert(is_valid_u13(B_s6));
    check_perm_inv(B_s6, "S_6 (w, 5w, 0)", 720);

    for (int i = 0; i < 40; i++) {
        int B[6][13]; for (int t = 0; t < 13; t++) B[0][t] = 1;
        assert(complete_u13(rng, B, 1));
        auto [c0, a0] = canonicalize_u13(B);
        Key24 k0 = pack_rref(c0);
        int Bx[6][13]; unpack_rref(k0, Bx);
        for (int r = 0; r < 6; r++) for (int c = 0; c < 13; c++) assert(Bx[r][c] == c0[r * 13 + c]);
        for (int tr = 0; tr < 5; tr++) {
            int perm[13]; for (int t = 0; t < 13; t++) perm[t] = t;
            for (int t = 12; t > 0; t--) swap(perm[t], perm[rng.rint(t + 1)]);
            int Bp[6][13];
            for (int r = 0; r < 6; r++) for (int t = 0; t < 13; t++) Bp[r][t] = B[r][perm[t]];
            auto [cp, ap] = canonicalize_u13(Bp);
            assert(cp == c0 && ap == a0);
        }
    }
    printf("  [OK] S_13 canonicalizer invariance passed (40 orbits x 5 random perms).\n");

    // 2. Lossless Stage 2 clique parity on olh13_8.txt (K=7->28, K=8->1, K=9->0) + witness verification!
    int B_olh8[6][13] = {
        {1,1,1,1,1,1,1,1,1,1,1,1,1},
        {0,1,0,0,0,0,2,12,5,5,10,5,12},
        {0,0,1,0,0,0,5,6,3,4,1,8,11},
        {0,0,0,1,0,0,8,0,10,4,1,6,9},
        {0,0,0,0,1,0,0,7,1,2,0,12,3},
        {0,0,0,0,0,1,7,4,3,3,12,3,6}
    };
    auto cols8 = enum_latin_u13(B_olh8);
    assert((int)cols8.size() == count_latin_lines(B_olh8) * 78);
    SolveWS ws;
    for (int K : {7, 8, 9}) {
        vector<Col13> sc; vector<CliqueHit> hits;
        auto t0 = chrono::steady_clock::now();
        int n = solve_orbit_K(cols8, K, ws, sc, hits);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("  [OK] olh13_8.txt U_13 (%zu cols) K=%d: clq=%d (%.3fs)\n", cols8.size(), K, n, dt);
        if (K == 7) { assert(n == 28 && !hits.empty() && verify_olh13(sc, hits[0].idx, 7)); }
        if (K == 8) { assert(n == 1 && hits.size() == 1 && verify_olh13(sc, hits[0].idx, 8)); }
        if (K == 9) { assert(n == 0); }
    }

    // 3. Cross-check SIMD build_upper_fast against exact scalar dot products on first 1,000 cols of olh13_8!
    {
        int m = min(1000, (int)cols8.size());
        int W = (m + 63) / 64;
        vector<uint64_t> simd_adj((size_t)m * W, 0ULL);
        build_upper_fast(cols8.data(), m, W, simd_adj.data());
        for (int i = 0; i < m; i++)
            for (int j = 0; j < m; j++) {
                bool got = (simd_adj[(size_t)i * W + (j >> 6)] >> (j & 63)) & 1ULL;
                int s = 0; for (int t = 0; t < 13; t++) s += (int)cols8[i].v[t] * (int)cols8[j].v[t];
                bool exp = (j > i && s == 0);
                assert(got == exp);
            }
        printf("  [OK] SIMD build_upper_fast bit-for-bit identical to scalar dot products (1000x1000).\n");
    }
    printf("ALL AUDITS PASSED!\n");
}

static void run_bench(int n_orb, int nthreads) {
    printf("=== BENCHMARK: %d random U_13 orbits on %d threads (%s) ===\n", n_orb, nthreads,
#if defined(USE_NEON_SMMLA)
           "ARM64 NEON SMMLA"
#elif defined(USE_AVX512_VNNI)
           "x86-64 AVX-512 VNNI+VPOPCNTDQ"
#else
           "Portable Scalar"
#endif
    );
    atomic<int> nxt{0}; atomic<int64_t> tot_clq{0};
    vector<double> times(n_orb, 0.0);
    auto t0 = chrono::steady_clock::now();
    vector<thread> ths;
    for (int tid = 0; tid < nthreads; tid++) {
        ths.emplace_back([&, tid]() {
            RNG rng(0x27182818ULL ^ ((uint64_t)(tid + 1) * 0x9e3779b97f4a7c15ULL));
            SolveWS ws; vector<Col13> sc; vector<CliqueHit> hits;
            while (true) {
                int id = nxt.fetch_add(1); if (id >= n_orb) break;
                int B[6][13]; for (int t = 0; t < 13; t++) B[0][t] = 1;
                if (!complete_u13(rng, B, 1)) continue;
                auto cols = enum_latin_u13(B);
                hits.clear();
                auto to0 = chrono::steady_clock::now();
                int n9 = solve_orbit_K(cols, 9, ws, sc, hits);
                times[id] = chrono::duration<double>(chrono::steady_clock::now() - to0).count();
                tot_clq.fetch_add(n9);
            }
        });
    }
    for (auto& th : ths) th.join();
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    double rate = n_orb / dt;
    double sum_t = 0; for (double x : times) sum_t += x;
    printf("  Solved %d orbits in %.2fs -> %.2f orbits/s (mean CPU=%.3fs/orb, clq9=%lld)\n",
           n_orb, dt, rate, sum_t / n_orb, (long long)tot_clq.load());
    printf("  Projected 8.91M orbits on 1 VM: %.1f hours | on 4 VMs: %.2f hours!\n",
           8910000.0 / rate / 3600.0, 8910000.0 / (4.0 * rate) / 3600.0);
}

int main(int argc, char** argv) {
    for (int a = 1; a < 13; a++) for (int b = 1; b < 13; b++) if (a * b % 13 == 1) INV13[a] = b;
    signal(SIGTERM, handle_signal);
    signal(SIGINT, handle_signal);

    int nthreads = max(1u, thread::hardware_concurrency());
    string mode, path, state_path;
    int shard_id = 0, num_shards = 1, bench_n = 180;
    bool stop_on_find = false;

    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--audit") mode = "audit";
        else if (a == "--bench") { mode = "bench"; if (i + 1 < argc && argv[i+1][0] != '-') bench_n = atoi(argv[++i]); }
        else if (a == "--stage1" && i + 1 < argc) { mode = "stage1"; path = argv[++i]; }
        else if (a == "--stage2" && i + 1 < argc) { mode = "stage2"; path = argv[++i]; }
        else if (a == "--shard" && i + 1 < argc) { assert(sscanf(argv[++i], "%d/%d", &shard_id, &num_shards) == 2); }
        else if (a == "--state" && i + 1 < argc) state_path = argv[++i];
        else if (a == "--threads" && i + 1 < argc) nthreads = atoi(argv[++i]);
        else if (a == "--stop-on-find") stop_on_find = true;
    }

    if (mode == "audit") { run_audit(); return 0; }
    if (mode == "bench") { run_bench(bench_n, nthreads); return 0; }
    if (mode == "stage1") { run_stage1(path, nthreads); return 0; }
    if (mode == "stage2") { return run_stage2(path, shard_id, num_shards, state_path, nthreads, stop_on_find); }

    printf("Usage:\n"
           "  %s --audit\n"
           "  %s --bench [N] [--threads T]\n"
           "  %s --stage1 <orbits.bin> [--threads T]\n"
           "  %s --stage2 <orbits.bin> --shard S/N --state <state.txt> [--threads T] [--stop-on-find]\n",
           argv[0], argv[0], argv[0], argv[0]);
    return 1;
}
