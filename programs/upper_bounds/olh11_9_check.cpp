// Exhaustive exact verification that no OLH(11, 9) exists, proving k*(11) = 8
// (together with designs/olh11_8.txt).
//
// Mathematical reduction (centred levels {-5, -4, ..., 5}, column norm S = 110):
//   1. Let primitive u in Z^11 span (span{1, X})^perp.  From det([1, X, u])^2 = 11 * 110^9 * ||u||^2
//      and integrality of X X^T = 110 I_11 - 10 J_11 - (11 / m^2) u u^T, we get m = 1, ||u||^2 = 10,
//      sum(u) = 0.  Exhaustively only 3 vectors u exist up to row permutation and negation:
//        Case A: u = (1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 0)
//        Case B: u = (2, -2, 1, -1, 0, 0, 0, 0, 0, 0, 0)
//        Case C: u = (2, 1, 1, -1, -1, -1, -1, 0, 0, 0, 0)
//   2. Length-9 Doubly-Even Binary Code Lemma (verified below): every doubly-even self-orthogonal
//      linear code in F_2^9 has support size <= 8 (at least one all-zero coordinate c*).
//   3. Case A: u.c = 0 forces c_11 even for all 9 columns; ||r_11||^2 = 100 with 9 even entries in
//      {-4, -2, 0, 2, 4} uniquely forces multiset (+-4^6, +-2^1, 0^2); then r_i . r_11 = -10 == 2 (mod 4)
//      forces 10 odd entries in the +-2 column (only 6 exist).  Impossible.
//   4. Case B: rows {1, 2, 5..11} mod 2 span a doubly-even code in F_2^9, giving a column c* with
//      <= 2 odd entries (rows 3, 4), contradicting 6 odd entries.  Impossible.
//   5. Case C: {v_1, v_8..v_11, v_3^v_2, ..., v_7^v_2} spans a doubly-even code in F_2^9, forcing a
//      column c* ("col8") with all 5 even entries in {1, 8..11} and all 6 odd entries in {2..7}.
//      Modulo S_2 x S_4 x S_4 x {+1, -1} there are exactly 7 canonical col8 vectors.
//      For each of the 7, we enumerate ALL permutations c of {-5..5} (1 rep per {+c, -c}) with
//      c.u = 0 and c.col8 = 0, and run exact clique enumeration: every graph has max clique 7
//      (yielding 25 valid OLH(11, 8) designs) and ZERO 8-cliques (= OLH(11, 9)).
//
// Compile: c++ -O3 -std=c++17 -pthread olh11_9_check.cpp -o olh11_9_check
// Usage:   ./olh11_9_check          (full proof, ~0.5s on 12 cores)
//          ./olh11_9_check --audit  (also verifies col8[0] count against brute-force 11! scan)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <cassert>
#include <vector>
#include <array>
#include <set>
#include <algorithm>
#include <thread>
#include <chrono>
using namespace std;

static const int U_CASE_C[11] = {2, 1, 1, -1, -1, -1, -1, 0, 0, 0, 0};

struct Col { int8_t v[11]; };

static void verify_u_cases_and_lemmas() {
    // 1. Exhaustively enumerate all u in Z^11 with sum(u) = 0, ||u||^2 = 10 up to perm & sign.
    set<array<int, 11>> sols;
    array<int, 11> cur{};
    auto gen_u = [&](auto &&self, int idx, int rsq, int rsum, int max_v) -> void {
        if (idx == 11) {
            if (rsq == 0 && rsum == 0) {
                array<int, 11> neg;
                for (int i = 0; i < 11; i++) neg[i] = -cur[10 - i];
                sols.insert(max(cur, neg));
            }
            return;
        }
        int rem = 11 - idx;
        if (rsq < 0 || rsum * rsum > rem * rsq) return;
        int lim = (int)sqrt((double)rsq);
        for (int v = min(max_v, lim); v >= -lim; v--) {
            cur[idx] = v;
            self(self, idx + 1, rsq - v * v, rsum + v, v);
        }
    };
    gen_u(gen_u, 0, 10, 0, 4);
    assert(sols.size() == 3);

    // 2. Exhaustively verify Length-9 Doubly-Even Binary Code Lemma: max support <= 8.
    vector<int> vecs;
    for (int m = 1; m < 512; m++) {
        int pc = __builtin_popcount(m);
        if (pc == 4 || pc == 8) vecs.push_back(m);
    }
    int max_sup = 0;
    auto dfs_code = [&](auto &&self, const vector<int> &cands, int cur_or) -> void {
        int pc = __builtin_popcount(cur_or);
        if (pc > max_sup) max_sup = pc;
        int rem_or = cur_or;
        for (int v : cands) rem_or |= v;
        if (__builtin_popcount(rem_or) <= max_sup) return;
        for (size_t i = 0; i < cands.size(); i++) {
            int u = cands[i];
            vector<int> nxt;
            for (size_t j = i + 1; j < cands.size(); j++)
                if ((__builtin_popcount(u & cands[j]) & 1) == 0) nxt.push_back(cands[j]);
            self(self, nxt, cur_or | u);
        }
    };
    dfs_code(dfs_code, vecs, 0);
    assert(max_sup == 8);

    // 3. Verify Case A row-11 multiset uniqueness: 16a + 4b = 100, a + b <= 9 => unique (a=6, b=1, c=2).
    int caseA_cnt = 0;
    for (int a = 0; a <= 9; a++)
        for (int b = 0; b <= 9 - a; b++)
            if (16 * a + 4 * b == 100) { assert(a == 6 && b == 1); caseA_cnt++; }
    assert(caseA_cnt == 1);

    printf("Verified finite lemmas: 3 complement vectors (A, B, C), max doubly-even support in F_2^9 = %d, Case A unique.\n",
           max_sup);
}

static vector<array<int, 11>> get_7_col8_and_verify() {
    int odds[6] = {-5, -3, -1, 1, 3, 5};
    int evens[5] = {-4, -2, 0, 2, 4};
    set<array<int, 11>> canon;
    auto canonicalize = [](array<int, 11> a) {
        auto norm_one = [](array<int, 11> x) {
            sort(x.begin() + 1, x.begin() + 3);
            sort(x.begin() + 3, x.begin() + 7);
            sort(x.begin() + 7, x.begin() + 11);
            return x;
        };
        array<int, 11> neg = a;
        for (int &z : neg) z = -z;
        return max(norm_one(a), norm_one(neg));
    };
    for (int c0 : evens) {
        for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) {
            int s2 = odds[i] + odds[j];
            int s4 = -s2;
            if (2 * c0 + s2 - s4 != 0) continue;
            array<int, 11> col{};
            col[0] = c0; col[1] = odds[i]; col[2] = odds[j];
            int idx = 3;
            for (int k = 0; k < 6; k++) if (k != i && k != j) col[idx++] = odds[k];
            for (int e : evens) if (e != c0) col[idx++] = e;
            canon.insert(canonicalize(col));
        }
    }
    assert(canon.size() == 7);
    return vector<array<int, 11>>(canon.begin(), canon.end());
}

static vector<Col> enum_cols(const array<int, 11> &col8) {
    vector<Col> out;
    int lv[11] = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5};
    struct Tail { int dot; int8_t t[4]; };
    vector<vector<Tail>> tails(1 << 11);
    int idx4[4];
    for (int mask = 0; mask < (1 << 11); mask++) {
        if (__builtin_popcount(mask) != 4) continue;
        int p = 0;
        for (int b = 0; b < 11; b++) if ((mask >> b) & 1) idx4[p++] = lv[b];
        int perm[4] = {0, 1, 2, 3};
        do {
            int d = idx4[perm[0]] * col8[7] + idx4[perm[1]] * col8[8]
                  + idx4[perm[2]] * col8[9] + idx4[perm[3]] * col8[10];
            tails[mask].push_back({d, {(int8_t)idx4[perm[0]], (int8_t)idx4[perm[1]],
                                       (int8_t)idx4[perm[2]], (int8_t)idx4[perm[3]]}});
        } while (next_permutation(perm, perm + 4));
        sort(tails[mask].begin(), tails[mask].end(), [](const Tail &a, const Tail &b){ return a.dot < b.dot; });
    }
    int8_t cur[11];
    int all_mask = (1 << 11) - 1;
    auto dfs = [&](auto &&self, int pos, int used_mask, int sum_u, int dot8) -> void {
        if (pos == 7) {
            if (sum_u != 0) return;
            int rem_mask = all_mask ^ used_mask;
            int need = -dot8;
            const auto &vec = tails[rem_mask];
            auto it = lower_bound(vec.begin(), vec.end(), need, [](const Tail &a, int val){ return a.dot < val; });
            while (it != vec.end() && it->dot == need) {
                Col C;
                memcpy(C.v, cur, 7);
                memcpy(C.v + 7, it->t, 4);
                out.push_back(C);
                ++it;
            }
            return;
        }
        int rem_slots = 7 - pos;
        if (abs(sum_u) > rem_slots * 5) return;
        int u_coef = U_CASE_C[pos], c8 = col8[pos];
        for (int b = 0; b < 11; b++) {
            if ((used_mask >> b) & 1) continue;
            int val = lv[b];
            if (pos == 0 && val < 0) continue;
            if (pos == 1 && cur[0] == 0 && val < 0) continue;
            cur[pos] = (int8_t)val;
            self(self, pos + 1, used_mask | (1 << b), sum_u + u_coef * val, dot8 + c8 * val);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    return out;
}

static inline bool is_orth(const Col &a, const Col &b) {
    int s = 0;
    for (int i = 0; i < 11; i++) s += (int)a.v[i] * (int)b.v[i];
    return s == 0;
}

static void audit_brute_11fact(const array<int, 11> &col8, size_t expected_N) {
    int p[11] = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5};
    size_t cnt = 0;
    do {
        if (p[0] < 0) continue;
        if (p[0] == 0 && p[1] < 0) continue;
        int du = 2*p[0] + p[1] + p[2] - p[3] - p[4] - p[5] - p[6];
        if (du != 0) continue;
        int d8 = 0;
        for (int i = 0; i < 11; i++) d8 += p[i] * col8[i];
        if (d8 == 0) cnt++;
    } while (next_permutation(p, p + 11));
    printf("Audit (brute-force 11! permutations for col8[0]): %zu == %zu\n", cnt, expected_N);
    assert(cnt == expected_N);
}

int main(int argc, char **argv) {
    bool do_audit = (argc > 1 && strcmp(argv[1], "--audit") == 0);
    int nthreads = max(1u, thread::hardware_concurrency());

    verify_u_cases_and_lemmas();
    auto col8s = get_7_col8_and_verify();
    printf("Verified exactly %zu canonical col8 vectors for Case C.\n", col8s.size());

    int global_max_clique = 0;
    int64_t total_7cliques = 0, total_8cliques = 0;

    for (size_t ci = 0; ci < col8s.size(); ci++) {
        auto t0 = chrono::steady_clock::now();
        auto cols = enum_cols(col8s[ci]);
        int N = (int)cols.size();
        if (do_audit && ci == 0) audit_brute_11fact(col8s[0], (size_t)N);

        vector<vector<int>> adj(N);
        {
            vector<thread> ths;
            for (int tid = 0; tid < nthreads; tid++) {
                ths.emplace_back([&, tid]() {
                    for (int i = tid; i < N; i += nthreads)
                        for (int j = i + 1; j < N; j++)
                            if (is_orth(cols[i], cols[j])) adj[i].push_back(j);
                });
            }
            for (auto &th : ths) th.join();
        }
        int64_t total_edges = 0;
        for (int i = 0; i < N; i++) total_edges += adj[i].size();

        struct ThreadRes {
            int64_t cnt[12] = {0};
            int max_clq = 1;
            vector<vector<int>> clq7, clq8;
        };
        vector<ThreadRes> tres(nthreads);
        {
            vector<thread> ths;
            for (int tid = 0; tid < nthreads; tid++) {
                ths.emplace_back([&, tid]() {
                    auto &R = tres[tid];
                    vector<int> stk; stk.reserve(12);
                    auto rec = [&](auto &&self, const vector<int> &cands, int depth) -> void {
                        if (depth > R.max_clq) R.max_clq = depth;
                        R.cnt[depth]++;
                        if (depth == 7) R.clq7.push_back(stk);
                        if (depth == 8) { R.clq8.push_back(stk); return; }
                        int sz = (int)cands.size();
                        for (int idx = 0; idx < sz; idx++) {
                            int u = cands[idx];
                            const auto &au = adj[u];
                            vector<int> nxt;
                            int p = idx + 1, q = 0, asz = (int)au.size();
                            while (p < sz && q < asz) {
                                if (cands[p] == au[q]) { nxt.push_back(cands[p]); p++; q++; }
                                else if (cands[p] < au[q]) p++;
                                else q++;
                            }
                            stk.push_back(u);
                            self(self, nxt, depth + 1);
                            stk.pop_back();
                        }
                    };
                    for (int v0 = tid; v0 < N; v0 += nthreads) {
                        stk.clear(); stk.push_back(v0);
                        rec(rec, adj[v0], 1);
                    }
                });
            }
            for (auto &th : ths) th.join();
        }
        int64_t cnt[12] = {0};
        int max_clq = 1;
        for (int tid = 0; tid < nthreads; tid++) {
            for (int k = 1; k < 12; k++) cnt[k] += tres[tid].cnt[k];
            max_clq = max(max_clq, tres[tid].max_clq);
            // Independently verify every 7-clique (+ col8) is a genuine OLH(11, 8)
            for (const auto &cl : tres[tid].clq7) {
                vector<array<int, 11>> mat = {col8s[ci]};
                for (int vid : cl) {
                    array<int, 11> c{};
                    for (int r = 0; r < 11; r++) c[r] = cols[vid].v[r];
                    mat.push_back(c);
                }
                for (size_t a = 0; a < mat.size(); a++) {
                    auto tmp = mat[a]; sort(tmp.begin(), tmp.end());
                    for (int r = 0; r < 11; r++) assert(tmp[r] == r - 5);
                    for (size_t b = a + 1; b < mat.size(); b++) {
                        int d = 0; for (int r = 0; r < 11; r++) d += mat[a][r] * mat[b][r];
                        assert(d == 0);
                    }
                }
            }
            total_8cliques += (int64_t)tres[tid].clq8.size();
        }
        total_7cliques += cnt[7];
        global_max_clique = max(global_max_clique, max_clq);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("col8[%zu] = [", ci);
        for (int i = 0; i < 11; i++) printf("%s%d", i?",":"", col8s[ci][i]);
        printf("] | N=%d E=%lld | max_clq=%d | clq7=%lld clq8=%lld | %.2fs\n",
               N, (long long)total_edges, max_clq, (long long)cnt[7], (long long)cnt[8], dt);
        fflush(stdout);
    }
    printf("\nRESULT: verified %lld OLH(11, 8) designs in Case C, global_max_clique = %d, total OLH(11, 9) = %lld.\n",
           (long long)total_7cliques, global_max_clique, (long long)total_8cliques);
    assert(total_7cliques == 25 && total_8cliques == 0);
    printf("PROVED: no OLH(11, 9) exists, hence k*(11) = 8.\n");
    return 0;
}
