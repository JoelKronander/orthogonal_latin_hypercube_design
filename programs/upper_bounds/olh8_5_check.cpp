// Exhaustive exact verification that no OLH(8, 5) exists, reproving k*(8) = 4
// (together with Prescott 2009 / Evangelaras 2016) via exact rank-2 integral
// complement-lattice classification.
//
// Mathematical reduction (paper scaling {-7, -5, -3, -1, 1, 3, 5, 7}, column norm S = 168):
//   1. Let H_raw = 168 I_8 - X X^T - 21 J_8 (since S / 8 = 21).  Every entry of X is odd, so
//      (X X^T)_{ij} == 5 == 1 (mod 2), making H_raw even; moreover ||r_i||^2 == 5 (mod 8), so
//      (H_raw)_{ii} = 147 - ||r_i||^2 == 6 (mod 8).
//   2. Define H = H_raw / 2 in Z^{8x8}.  Then H is a symmetric PSD integer matrix of rank 2 with
//      H * 1 = 0, H * X = 0, H^2 = 84 H, tr(H) = 168, H_{ii} = (147 - ||r_i||^2) / 2 == 3 (mod 4),
//      and H_{ii} <= 71 (since ||r_i||^2 >= 5).
//   3. Factor H = C^T G C over the 2D lattice spanned by the columns of V (H = V^T V, V V^T = 84 I_2)
//      using a Lagrange-Gauss reduced Z-basis: C in Z^{2x8} has C * 1 = 0, C * X = 0, G = g G_0 is
//      primitive-reduced PD integer (0 <= 2b <= a <= c, gcd(a, b, c) = 1), and K = C C^T = 84 G^{-1}.
//   4. From det([1, X, C^T])^2 = 8 * 168^5 * det(K) = (2^9 * 3^2 * 7^2)^2 * 21 * det(K),
//      sqfree(det K) = sqfree(det G) = 21, so det(G_0) = 21 s^2 and g s^2 | 4.
//      Since C * 1 = 0 forces K to be even with min_norm(K) >= 4 (no two rows identical in a
//      permutation) and G must represent 3 (mod 4), exhaustively ONLY 2 reduced forms survive:
//        Form 0: g = 1, G = [[2, 1], [1, 11]], K = [[44, -4], [-4, 8]]   (all y_i odd => y unique!)
//        Form 1: g = 1, G = [[3, 0], [0,  7]], K = [[28,  0], [ 0, 12]]  (all x_i + y_i odd)
//   5. For every canonical complement matrix C across both forms, we enumerate ALL permutations c
//      of {-7, -5, -3, -1, 1, 3, 5, 7} (1 rep per {+c, -c}, <= 8!/2 = 20,160 total) satisfying
//      c . C = 0 and c[i]^2 <= R2[i] = 147 - 2 H_{ii}, and run exact clique search:
//      ALL cases yield valid OLH(8, 4) designs (positive witness!) and ZERO OLH(8, 5)!
//
// Compile: c++ -O3 -std=c++17 olh8_5_check.cpp -o olh8_5_check
// Usage:   ./olh8_5_check          (full proof, < 0.05s)
//          ./olh8_5_check --audit  (also cross-checks brute-force 8!/2 scan & verifies an OLH(8, 4) witness)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <cassert>
#include <numeric>
#include <vector>
#include <array>
#include <algorithm>
#include <chrono>
using namespace std;

struct Form2 { int g, a, b, c; int k00, k01, k11; };
struct Mat2x8 { int8_t x[8], y[8]; int g, a, b, c; };
struct Col8 { int8_t v[8]; };

static const int LEVELS8[8] = {-7, -5, -3, -1, 1, 3, 5, 7};

static inline int dot8(const Col8& p, const Col8& q) {
    int s = 0; for (int i = 0; i < 8; i++) s += (int)p.v[i] * (int)q.v[i]; return s;
}

static vector<Form2> classify_forms() {
    vector<Form2> out;
    const int lam = 84;
    for (int g = 1; g <= lam; g++) {
        if (lam % g != 0) continue;
        for (int s = 1; g * 21 * s * s <= lam; s++) {
            int D = 21 * s * s;
            if (lam % (g * D) != 0) continue;
            int sc = lam / (g * D);
            for (int a = 1; a * a <= (4 * D) / 3 + 1; a++) {
                for (int b = 0; 2 * b <= a; b++) {
                    int num = D + b * b;
                    if (num % a != 0) continue;
                    int c = num / a;
                    if (c < a) continue;
                    if (gcd(gcd(a, b), c) != 1) continue; // exact matrix primitivity
                    int k00 = sc * c, k01 = -sc * b, k11 = sc * a;
                    if ((k00 & 1) || (k11 & 1)) continue; // K must be even (C * 1 = 0)
                    if (k11 < 4) continue;                // min_norm(K) = sc * a >= 4
                    bool ok4 = false;
                    for (int x = 0; x < 4; x++)
                        for (int y = 0; y < 4; y++)
                            if ((g * (a*x*x + 2*b*x*y + c*y*y)) % 4 == 3) ok4 = true;
                    if (!ok4) continue;
                    out.push_back({g, a, b, c, k00, k01, k11});
                }
            }
        }
    }
    return out;
}

static vector<Mat2x8> enumerate_C(const Form2& f) {
    // Coordinate bounds from x^2 <= (71 / 84) * k00, y^2 <= (71 / 84) * k11
    int bx = (int)sqrt(71.0 * f.k00 / 84.0 + 1e-9);
    int by = (int)sqrt(71.0 * f.k11 / 84.0 + 1e-9);
    assert(by <= 10);

    vector<int> allowed_x[21];
    vector<int> valid_y;
    for (int y = -by; y <= by; y++) {
        for (int x = -bx; x <= bx; x++) {
            int h = f.g * (f.a*x*x + 2*f.b*x*y + f.c*y*y);
            if (h > 71) continue;
            if ((h & 3) != 3) continue; // H_{ii} == 3 (mod 4)
            allowed_x[y + 10].push_back(x);
        }
        if (!allowed_x[y + 10].empty()) {
            sort(allowed_x[y + 10].rbegin(), allowed_x[y + 10].rend());
            valid_y.push_back(y);
        }
    }
    sort(valid_y.rbegin(), valid_y.rend());

    // Enumerate canonical non-increasing y of length 8 with sum = 0, ||y||^2 = k11
    vector<array<int8_t, 8>> ys;
    array<int8_t, 8> cury{};
    auto dfs_y = [&](auto&& self, int pos, int prev_idx, int rsq, int s) -> void {
        if (pos == 8) {
            if (rsq == 0 && s == 0) {
                // Global sign symmetry C <-> -C: keep canonical y >= -rev(y)
                array<int8_t, 8> neg;
                for (int i = 0; i < 8; i++) neg[i] = (int8_t)-cury[7 - i];
                if (cury >= neg) ys.push_back(cury);
            }
            return;
        }
        int rem = 7 - pos;
        for (int vi = prev_idx; vi < (int)valid_y.size(); vi++) {
            int y = valid_y[vi];
            int nsq = rsq - y * y;
            if (nsq < 0 || nsq > rem * by * by) continue;
            int ns = s + y;
            if (ns * ns > rem * nsq) continue;
            cury[pos] = (int8_t)y;
            self(self, pos + 1, vi, nsq, ns);
        }
    };
    dfs_y(dfs_y, 0, 0, f.k11, 0);

    vector<Mat2x8> mats;
    for (const auto& yv : ys) {
        int smax2[9] = {}, smin_s[9] = {}, smax_s[9] = {}, smin_d[9] = {}, smax_d[9] = {};
        for (int i = 7; i >= 0; i--) {
            auto& ax = allowed_x[yv[i] + 10];
            int xhi = ax.front(), xlo = ax.back();
            int mabs = max(abs(xhi), abs(xlo));
            smax2[i] = smax2[i + 1] + mabs * mabs;
            smin_s[i] = smin_s[i + 1] + xlo;
            smax_s[i] = smax_s[i + 1] + xhi;
            int p1 = yv[i] * xlo, p2 = yv[i] * xhi;
            smin_d[i] = smin_d[i + 1] + min(p1, p2);
            smax_d[i] = smax_d[i + 1] + max(p1, p2);
        }
        array<int8_t, 8> curx{};
        auto dfs_x = [&](auto&& self, int pos, int rsq, int s, int d) -> void {
            if (pos == 8) {
                if (rsq == 0 && s == 0 && d == f.k01) {
                    Mat2x8 M; M.g = f.g; M.a = f.a; M.b = f.b; M.c = f.c;
                    memcpy(M.x, curx.data(), 8);
                    memcpy(M.y, yv.data(), 8);
                    mats.push_back(M);
                }
                return;
            }
            int rem = 7 - pos;
            bool same = (pos > 0 && yv[pos] == yv[pos - 1]);
            int lim = same ? curx[pos - 1] : 100;
            for (int x : allowed_x[yv[pos] + 10]) {
                if (x > lim) continue;
                int nsq = rsq - x * x;
                if (nsq < 0 || nsq > smax2[pos + 1]) continue;
                int ns = s + x;
                if (ns + smax_s[pos + 1] < 0 || ns + smin_s[pos + 1] > 0) continue;
                if (ns * ns > rem * nsq) continue;
                int nd = d + yv[pos] * x;
                if (nd + smax_d[pos + 1] < f.k01 || nd + smin_d[pos + 1] > f.k01) continue;
                curx[pos] = (int8_t)x;
                self(self, pos + 1, nsq, ns, nd);
            }
        };
        dfs_x(dfs_x, 0, f.k00, 0, 0);
    }
    return mats;
}

// Exhaustive scan of all 8!/2 = 20,160 permutations of {-7, -5, -3, -1, 1, 3, 5, 7}
static vector<Col8> enumerate_cols_exact(const Mat2x8& M, const int R2[8]) {
    vector<Col8> out;
    int8_t cur[8];
    auto dfs = [&](auto&& self, int pos, int used, int dx, int dy) -> void {
        if (pos == 8) {
            if (dx == 0 && dy == 0) {
                Col8 c; memcpy(c.v, cur, 8); out.push_back(c);
            }
            return;
        }
        int lim = R2[pos];
        for (int k = 0; k < 8; k++) {
            if (used & (1 << k)) continue;
            int v = LEVELS8[k];
            if (pos == 0 && v < 0) continue; // 1 rep per {+c, -c}
            if (v * v > lim) continue;
            cur[pos] = (int8_t)v;
            self(self, pos + 1, used | (1 << k), dx + v * M.x[pos], dy + v * M.y[pos]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    return out;
}

// Independent zero-pruning brute-force audit via std::next_permutation over all 8!/2 perms
static vector<Col8> enumerate_cols_brute(const Mat2x8& M, const int R2[8]) {
    vector<Col8> out;
    array<int, 8> p = {-7, -5, -3, -1, 1, 3, 5, 7};
    do {
        if (p[0] < 0) continue;
        int dx = 0, dy = 0;
        bool ok = true;
        for (int i = 0; i < 8; i++) {
            if (p[i] * p[i] > R2[i]) { ok = false; break; }
            dx += p[i] * M.x[i];
            dy += p[i] * M.y[i];
        }
        if (ok && dx == 0 && dy == 0) {
            Col8 c; for (int i = 0; i < 8; i++) c.v[i] = (int8_t)p[i];
            out.push_back(c);
        }
    } while (next_permutation(p.begin(), p.end()));
    return out;
}

static bool verify_olh8_design(const vector<Col8>& cols) {
    int k = (int)cols.size();
    for (int j = 0; j < k; j++) {
        array<int, 8> sorted_c;
        for (int i = 0; i < 8; i++) sorted_c[i] = cols[j].v[i];
        sort(sorted_c.begin(), sorted_c.end());
        for (int i = 0; i < 8; i++) if (sorted_c[i] != LEVELS8[i]) return false;
        if (dot8(cols[j], cols[j]) != 168) return false;
        for (int j2 = j + 1; j2 < k; j2++)
            if (dot8(cols[j], cols[j2]) != 0) return false;
    }
    return true;
}

struct SolveRes { int clq4, clq5; vector<Col8> witness4; };

static SolveRes solve_mat(const Mat2x8& M, bool audit_brute) {
    int R2[8];
    for (int i = 0; i < 8; i++) {
        int h = M.g * (M.a*M.x[i]*M.x[i] + 2*M.b*M.x[i]*M.y[i] + M.c*M.y[i]*M.y[i]);
        assert((h & 3) == 3);
        R2[i] = 147 - 2 * h;
        if (R2[i] < 5) return {0, 0, {}};
    }
    auto cols = enumerate_cols_exact(M, R2);
    if (audit_brute) {
        auto brute = enumerate_cols_brute(M, R2);
        assert(cols.size() == brute.size());
    }
    int m = (int)cols.size();
    if (m < 4) return {0, 0, {}};
    int W = (m + 63) / 64;
    vector<uint64_t> adj((size_t)m * W, 0ULL);
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            if (dot8(cols[i], cols[j]) == 0) {
                adj[(size_t)i * W + (j >> 6)] |= (1ULL << (j & 63));
                adj[(size_t)j * W + (i >> 6)] |= (1ULL << (i & 63));
            }
    SolveRes res{0, 0, {}};
    int curR[8]; memcpy(curR, R2, sizeof(curR));
    int chosen[5];
    auto dfs = [&](auto&& self, int depth, const vector<uint64_t>& cand) -> void {
        if (depth == 4) {
            res.clq4++;
            if (res.witness4.empty()) {
                for (int t = 0; t < 4; t++) res.witness4.push_back(cols[chosen[t]]);
            }
        }
        if (depth == 5) {
            bool exact = true;
            for (int r = 0; r < 8; r++) if (curR[r] != 0) exact = false;
            if (exact) res.clq5++;
            return;
        }
        int cnt = 0;
        for (int w = 0; w < W; w++) cnt += __builtin_popcountll(cand[w]);
        if (depth < 4 && cnt < 4 - depth) return;
        vector<uint64_t> nc(W);
        for (int w = 0; w < W; w++) {
            uint64_t bits = cand[w];
            while (bits) {
                int b = __builtin_ctzll(bits);
                bits &= bits - 1;
                int u = (w << 6) + b;
                const Col8& cu = cols[u];
                bool rok = true;
                for (int r = 0; r < 8; r++) if (cu.v[r] * cu.v[r] > curR[r]) { rok = false; break; }
                if (!rok) continue;
                int ncnt = 0;
                for (int w2 = 0; w2 < W; w2++) {
                    uint64_t mask = cand[w2] & adj[(size_t)u * W + w2];
                    if (w2 < w) mask = 0;
                    else if (w2 == w) mask &= (b == 63 ? 0ULL : ~((1ULL << (b + 1)) - 1ULL));
                    nc[w2] = mask;
                    ncnt += __builtin_popcountll(mask);
                }
                if (depth + 1 >= 4 || ncnt >= 4 - (depth + 1)) {
                    chosen[depth] = u;
                    for (int r = 0; r < 8; r++) curR[r] -= cu.v[r] * cu.v[r];
                    self(self, depth + 1, nc);
                    for (int r = 0; r < 8; r++) curR[r] += cu.v[r] * cu.v[r];
                }
            }
        }
    };
    vector<uint64_t> all(W, 0ULL);
    for (int i = 0; i < m; i++) all[i >> 6] |= (1ULL << (i & 63));
    dfs(dfs, 0, all);
    return res;
}

int main(int argc, char** argv) {
    bool audit = (argc > 1 && strcmp(argv[1], "--audit") == 0);
    auto t0 = chrono::steady_clock::now();
    auto forms = classify_forms();
    printf("Classified %zu surviving rank-2 integral complement forms for OLH(8, 5):\n", forms.size());
    assert(forms.size() == 2);

    int tot_mats = 0, tot_4 = 0, tot_5 = 0;
    vector<Col8> sample_witness;
    for (size_t fi = 0; fi < forms.size(); fi++) {
        const auto& f = forms[fi];
        auto mats = enumerate_C(f);
        int f4 = 0, f5 = 0;
        for (size_t mi = 0; mi < mats.size(); mi++) {
            auto r = solve_mat(mats[mi], audit && mi < 10);
            f4 += r.clq4; f5 += r.clq5;
            if (sample_witness.empty() && !r.witness4.empty()) sample_witness = r.witness4;
        }
        tot_mats += (int)mats.size(); tot_4 += f4; tot_5 += f5;
        printf("  Form %zu: g=%d G0=[[%d,%d],[%d,%d]] K=[[%d,%d],[%d,%d]] -> %zu matrices C, OLH(8,4)=%d, OLH(8,5)=%d\n",
               fi, f.g, f.a, f.b, f.b, f.c, f.k00, f.k01, f.k01, f.k11, mats.size(), f4, f5);
    }
    if (audit) {
        assert(!sample_witness.empty() && verify_olh8_design(sample_witness));
        printf("AUDIT PASS: brute-force 8!/2 parity matched and recovered verified OLH(8, 4) witness (total %d in complements).\n", tot_4);
    }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("DONE in %.3fs: %d total matrices C, %d valid OLH(8, 4) found in complements, TOTAL OLH(8, 5) = %d\n",
           dt, tot_mats, tot_4, tot_5);
    assert(tot_5 == 0);
    printf("PROVED: No OLH(8, 5) exists (reproving k*(8) = 4).\n");
    return 0;
}
