// sieve3.c -- the search of sieve.c with classes modulo 27, for n up to 52 runs
//
// The problem is the one of sieve.c (Proposition 2 of the paper): first rows a, b of two circulant blocks of
// order q = (n - 2)/2, a = {-r} and (q-1)/2 pairs +-v, b = {u} and the other pairs, u^2 + r^2 = 2(n^2 - 1)/3, and
//        P_a(s) + P_b(s) = -(u^2 + r^2)   for s = 1, ..., h = (q-1)/2,                              (*)
// where P_x(s) = sum_t x[t] x[t+s].  The method is the same: meet in the middle inside a class.  For n = 52 a
// class modulo 9 holds 10^13 arrangements of each side, too many to store, so a class here fixes
//        P_a(s) modulo 27 for s = 1..j   and modulo 9 for s = j+1..h-1,
// and (*) then fixes the same for P_b.  Every solution lies in exactly one class, and a class is searched
// completely.  j is chosen so that a class fits in 1 GB per thread: for n = 52 that is j = 10, and a class
// holds about 2 * 10^8 arrangements of each side, of which 2 % are stored (see (5)).
//
// Listing a class costs about one step per member, because each digit in base 3 enters linearly:
//   write x[t] = y[t] + 3^k d[t] with y[t] = x[t] mod 3^k.  Then, modulo 3^(k+1),
//        P_x(s) = P_y(s) + 3^k sum_t d[t] (rho[t+s] + rho[t-s]),        rho[t] = x[t] mod 3.
//   (1) The patterns rho modulo 3 with one chosen value of (P_rho(s) mod 3)_s are listed once (one class modulo 3
//       out of 3^(h-1); a run stays inside it, so its 3^(h-1+j) classes are numbered 0, 1, 2, ...).
//   (2) For a pattern, the second digits solve linear equations over F_3.  They are permuted inside the three
//       groups of positions with the same rho; the contributions of the groups add up, so the solutions are found
//       by tabulating some groups and looking up the others.  This gives the patterns modulo 9.
//   (3) The same for the third digits, permuted inside the nine groups of positions with the same residue
//       modulo 9.  This gives the patterns modulo 27.
//   (4) Two values of one side with the same residue modulo 27 differ by 54, so they come in pairs (v, v - 54);
//       a pattern modulo 27 leaves 2^p arrangements, p the number of such pairs.  P is a quadratic function of the
//       p signs.  The hash of a key is linear in the key (sum_s K(s) c_s modulo 2^64, then mixed), so it is a
//       quadratic function of the signs as well.  The signs are run through in Gray code, one sign changing at
//       a time, so the hash of the next arrangement costs a few additions of 64-bit numbers; the keys
//       themselves are never formed.
//   An arrangement and its mirror image have the same P, so only arrangements with x[1] < x[q-1] are kept.
//   (5) Spectral test.  With w a q-th root of unity other than 1 and x(w) = sum_t x[t] w^t, (*) gives
//           |a(w)|^2 + |b(w)|^2 = n(n^2 - 1)/3,
//       so an arrangement with |x(w)|^2 > n(n^2 - 1)/3 for some w is in no solution and is dropped (99% of side a
//       and 87% of side b for n = 52).  x(w) is linear in the signs of (4).  It is kept in 16-bit integers,
//       64 x(w) rounded, which add without rounding and modulo 2^16: a value in the allowed range is never
//       lost, and the bound is raised by more than the rounding of the terms.  -p 0 switches the test off.
//   The hashes are stored and matched as in sieve.c; a hit is confirmed with exact integers.
//
// Build:  cc -O3 -DN=52 -o sieve52 sieve3.c -lpthread -lm      (add -march=native on Linux x86; -DCHECK tests
//         every arrangement against the definition, for small n)
// Run:    ./sieve52 -t <threads> [-B u,r -A v1,...,vh | -s seed] [-d class modulo 3] [-j lags] [-c first class]
//                   [-n classes] [-9 id] [-p 0] [-P file] [-e x] [-R file] [-x k] [-T seconds]
//                   [-m GB per thread] [-q]
//         -B and -A give the border and the values of a (b gets the others); without them -s chooses both as
//            sieve.c does.
//         -d is the class modulo 3 of a, a number below 3^(h-1) (digit s-1 in base 3 is P_a(s) mod 3).  Without
//            -d the program counts all classes modulo 3 and takes the one with the most arrangements on both
//            sides, and prints it; give it with -d the next time to save half of the set-up.
//         -c and -n choose the classes inside it; -9 id takes the class modulo 9 that sieve.c numbers id (its
//            "id" column), all 3^j classes of it.
//         -j fixes the third digits on that many lags; larger classes (smaller j) are a little faster and need
//            more memory.  -j 0 gives the classes of sieve.c.
//         -P file keeps the patterns modulo 3 of the chosen class in a file, and reads them from it the next time.
//         -R file keeps the place to continue in a file: written every 20 seconds and at the end, read at the
//            start.  With it the same command can be given again after any stop, also after a crash or a
//            machine that was taken away (then at most the last 20 seconds are done twice).
//         -x k stops after k solutions.  A signal (kill, Ctrl-C) or -T lets every thread finish its class and
//            stops; the exit status is then 10, and 0 if all classes asked for are done or -x was reached.
//         -e x passes over the second digits whose classes are smaller than x times the average (measured by
//            a b / (a + b) for the numbers a, b of patterns modulo 9).  The expected number of solutions of a
//            class grows with a b and the work with a + b, so larger classes give more per unit of work; the
//            sizes vary by about 5 % for n = 52.  The classes keep their numbers.
// Memory: 16 bytes for every arrangement of a class that passes the spectral test, with a margin; about 0.75 GB
//         per thread for n = 52 (a third of that with -j 11).
// Output: one line per class, and lines "SOLUTION n=.. u=.. r=.. a=[..] b=[..]", also added to solutions_n<N>.txt.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>
#include <signal.h>
#if defined(__x86_64__) && !defined(NO_STREAM)
#include <emmintrin.h>
#endif
#if defined(__AVX2__)
#include <immintrin.h>
#endif
#if defined(__linux__)
#include <sys/mman.h>
#endif

#ifndef N
#define N 52
#endif
#define Q ((N - 2) / 2)
#define H ((Q - 1) / 2)
#define NP (Q - 1)                  // free positions 1..Q-1
#define J (H - 1)                   // lags that define a class
#define LK (H - 1)                  // lags in a key
#define MAXP 16                     // pairs with the same residue modulo 27 on one side
#define FW (((H + 7) / 8) * 8)      // frequencies 1..H, padded
#ifndef PBMAX
#define PBMAX 12                    // at most 2^PBMAX buckets
#endif
#ifndef BKT
#define BKT 24000                   // buckets are not made smaller than this
#endif
_Static_assert(J >= 1 && J <= 15 && Q <= 31, "n is out of range");

static inline uint64_t mix(uint64_t z) {
    z += 0x9E3779B97F4A7C15ULL;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static inline int mod3(int v) { return ((v % 3) + 3) % 3; }
static inline int mod9(int v) { return ((v % 9) + 9) % 9; }
static inline int mod27(int v) { return ((v % 27) + 27) % 27; }

// vectors over F_3, one digit in four bits; digit s-1 belongs to lag s
typedef uint64_t f3v;
#define ONES 0x1111111111111111ULL
static inline f3v f3add(f3v a, f3v b) { const f3v t = a + b, m = ((t + ONES) >> 2) & ONES; return t - 3 * m; }
static inline f3v f3neg(f3v a) { return ((a << 1) & (2 * ONES)) | ((a >> 1) & ONES); }
static inline f3v f3sub(f3v a, f3v b) { return f3add(a, f3neg(b)); }
static inline int dig(f3v v, int s) { return (int)((v >> (4 * s)) & 15); }
static f3v unpack3(uint64_t idx, int n) { f3v v = 0; for (int s = 0; s < n; s++) { v |= (f3v)(idx % 3) << (4 * s); idx /= 3; } return v; }

static int pow3[J + 2];
static int jj = -1;                 // lags on which the third digit is fixed (-j; chosen by the memory if not given)
static f3v jmask, Jmask;
static uint64_t ncls;               // classes inside the class modulo 3: 3^J * 3^jj
static int U, R, Tneg;              // the border and -(u^2 + r^2)
static uint64_t hc[H + 8], hcd[H + 1], hT;  // hash multipliers: by lag - 1, by distance; hash of the constant -(u^2+r^2)
static int nb, bu[64], br[64];
static f3v trev[1 << J], tfwd[1 << J];
#define DM 27                       // two values with the same residue modulo 27 are m + 27 and m - 27
typedef struct __attribute__((aligned(64))) { int16_t v[2 * FW]; } spec_t;     // SC x(w^k), k = 1..H: re, im, re, im, ...
static int32_t Wi[Q][2 * FW];       // 2^14 w^(k t), rounded
static spec_t Dt[Q][Q];             // SC * 27 * (w^(k p) - w^(k q)), rounded
static int SC, SCsh, use_psd = 1;   // the scale and 14 - log2(SC)
static int32_t LIMI;                // bound for SC^2 |x(w)|^2
static double keep_lim;             // CHECK: what is kept is below this
static uint64_t Hd[Q][Q];           // hash multiplier of the lag between two positions
static uint32_t i8[8][256];
static inline uint32_t index3(f3v v) { uint32_t r = 0; for (int k = 0; k < (J + 1) / 2; k++) r += i8[k][(v >> (8 * k)) & 255]; return r; }

typedef struct { int nl, nr, nc, lg[9], rg[9], cg[9]; uint64_t pl, pr; } plan_t;
typedef struct {
    int isb, x0, vals[NP];
    int n3[3], m9[9];               // number of free values with each residue modulo 3 and modulo 9
    int cnt27[27], val27[27][2], npair;
    int narr2[3], narr3[9];         // the different orders of the second digits in a group modulo 3, of the third
    uint8_t *arr2[3], *lcp2[3], *arr3[9], *lcp3[9];     // digits in a group modulo 9; lcp: prefix shared with the one before
    plan_t plan2, plan3;
    double A2, A3;
    f3v d1;                         // the class modulo 3
    uint64_t *pat, npat;            // the patterns modulo 3 in that class
    uint32_t *cnt;                  // number of patterns in every class modulo 3
    double expect, keep;            // arrangements in a class, on average; the part that passes the spectral test, roughly
} side_t;
static side_t SA, SB;

// ---------- set-up ----------
static void setup_tables(void) {
    pow3[0] = 1; for (int i = 1; i <= J + 1; i++) pow3[i] = pow3[i - 1] * 3;
    for (int s = 0; s < H + 8; s++) hc[s] = mix(0xC0FFEEULL + 977 * s) | 1;
    for (int d = 0; d <= H; d++) hcd[d] = d >= 1 && d <= LK ? hc[d - 1] : 0;
    for (int w = 0; w < (1 << J); w++) {
        f3v a = 0, b = 0;
        for (int k = 0; k < J; k++) if (w >> k & 1) { a |= (f3v)1 << (4 * (J - 1 - k)); b |= (f3v)1 << (4 * k); }
        trev[w] = a; tfwd[w] = b;
    }
    for (int t = 0; t < Q; t++) for (int u = 0; u < Q; u++) { int d = t > u ? t - u : u - t; if (d > Q - d) d = Q - d; Hd[t][u] = hcd[d]; }
    uint32_t p9 = 1;
    for (int k = 0; k < 8; k++) { for (int b = 0; b < 256; b++) i8[k][b] = ((b & 15) % 3 + 3 * ((b >> 4) % 3)) * p9; p9 *= 9; }
    int T = 2 * (N * N - 1) / 3;
    if (2 * (N * N - 1) % 3) { fprintf(stderr, "n = %d: 2(n^2-1)/3 is not an integer\n", N); exit(1); }
    if (!(Q & 1)) { fprintf(stderr, "q = %d is even\n", Q); exit(1); }      // q need not be prime: nothing here uses it
    nb = 0;
    for (int u = 1; u < N; u += 2) for (int r = -(N - 1); r < N; r += 2)
        if (u * u + r * r == T) { bu[nb] = u; br[nb] = r; nb++; }
    if (!nb) { fprintf(stderr, "n = %d: no border, u^2 + r^2 = %d has no solution\n", N, T); exit(1); }
}

// The tables of the spectral test.  The scale SC is the largest power of two for which SC |x(w)| stays below
// 2^16 minus the allowed range, whatever the arrangement: then a 16-bit value in the allowed range is the true one.
static void setup_spec(int maxsum) {
    const double S = (double)N * ((double)N * N - 1) / 3, pi = acos(-1.0);
    SC = 128; while (SC > 1 && SC * (maxsum + sqrt(S) + 2) >= 65536.0) SC /= 2;
    SCsh = 14; for (int c = SC; c > 1; c /= 2) SCsh--;
    // rounding: at most (MAXP + 1) / 2 units in each part from the terms, and maxsum / 2^15 from the 2^14 table
    const double eps = (0.5 * (MAXP + 1) + SC * maxsum / 32768.0) * sqrt(2.0) / SC;
    LIMI = (int32_t)((SC * (sqrt(S) + eps) + 1) * (SC * (sqrt(S) + eps) + 1));
    keep_lim = (sqrt(S) + 2 * eps + 0.1) * (sqrt(S) + 2 * eps + 0.1);
    memset(Wi, 0, sizeof Wi); memset(Dt, 0, sizeof Dt);
    for (int t = 0; t < Q; t++) for (int k = 1; k <= H; k++) {
        const double an = 2 * pi * (double)((k * t) % Q) / Q;
        Wi[t][2 * k - 2] = (int32_t)lrint(16384 * cos(an)); Wi[t][2 * k - 1] = (int32_t)lrint(16384 * sin(an));
    }
    for (int p = 0; p < Q; p++) for (int q = 0; q < Q; q++) for (int k = 1; k <= H; k++) {
        const double a = 2 * pi * (double)((k * p) % Q) / Q, b = 2 * pi * (double)((k * q) % Q) / Q;
        Dt[p][q].v[2 * k - 2] = (int16_t)lrint(SC * DM * (cos(a) - cos(b))); Dt[p][q].v[2 * k - 1] = (int16_t)lrint(SC * DM * (sin(a) - sin(b)));
    }
}

// the border and the split of the remaining values, from the seed (the rule of sieve.c)
static void make_split(uint64_t seed) {
    uint64_t s = mix(seed ^ 0x51ED27ULL);
    int i = (int)(s % (uint64_t)nb); s = mix(s);
    int vals[Q + 1], m = 0;
    U = bu[i]; R = br[i]; Tneg = -(U * U + R * R);
    for (int v = 1; v < N; v += 2) if (v != U && v != abs(R)) vals[m++] = v;     // m = Q - 1
    for (int k = m - 1; k > 0; k--) { s = mix(s); int j = (int)(s % (uint64_t)(k + 1)); int t = vals[k]; vals[k] = vals[j]; vals[j] = t; }
    SA.isb = 0; SA.x0 = -R; SB.isb = 1; SB.x0 = U;
    for (int k = 0; k < H; k++) {
        SA.vals[2 * k] = vals[k];     SA.vals[2 * k + 1] = -vals[k];
        SB.vals[2 * k] = vals[H + k]; SB.vals[2 * k + 1] = -vals[H + k];
    }
}
// the border and the values of a, given
static void given_split(const char *border, const char *avals) {
    int u, r, used[N + 1]; memset(used, 0, sizeof used);
    if (!border || sscanf(border, "%d,%d", &u, &r) != 2 || u < 1 || u * u + r * r != 2 * (N * N - 1) / 3 || !(u & 1)) {
        fprintf(stderr, "-A needs -B u,r with u > 0 odd and u^2 + r^2 = %d\n", 2 * (N * N - 1) / 3); exit(1);
    }
    U = u; R = r; Tneg = -(U * U + R * R);
    used[U] = used[abs(R)] = 1;
    SA.isb = 0; SA.x0 = -R; SB.isb = 1; SB.x0 = U;
    int k = 0;
    for (const char *p = avals; *p; ) {
        char *e; long v = strtol(p, &e, 10);
        if (e == p || v < 1 || v >= N || !(v & 1) || used[v] || k >= H) { fprintf(stderr, "-A: %d different odd values below %d, not %d or %d\n", H, N, U, abs(R)); exit(1); }
        used[v] = 1; SA.vals[2 * k] = (int)v; SA.vals[2 * k + 1] = -(int)v; k++;
        p = e; while (*p == ',' || *p == ' ') p++;
    }
    if (k != H) { fprintf(stderr, "-A: %d values are needed, %d given\n", H, k); exit(1); }
    k = 0;
    for (int v = 1; v < N; v += 2) if (!used[v]) { SB.vals[2 * k] = v; SB.vals[2 * k + 1] = -v; k++; }
}

static int next_perm(uint8_t *p, int m) {       // next arrangement of a multiset in lexicographic order
    int i = m - 2; while (i >= 0 && p[i] >= p[i + 1]) i--;
    if (i < 0) return 0;
    int j = m - 1; while (p[j] <= p[i]) j--;
    uint8_t t = p[i]; p[i] = p[j]; p[j] = t;
    for (int a = i + 1, b = m - 1; a < b; a++, b--) { t = p[a]; p[a] = p[b]; p[b] = t; }
    return 1;
}
static void make_arr(const uint8_t *sorted, int m, uint8_t **arr, uint8_t **lcp, int *n) {
    uint8_t z[NP + 1]; memcpy(z, sorted, m);
    int cap = 64, k = 0; const int mm = m ? m : 1;
    uint8_t *a = malloc((size_t)cap * mm), *l = malloc(cap);
    do {
        if (k == cap) { cap *= 2; a = realloc(a, (size_t)cap * mm); l = realloc(l, cap); }
        memcpy(a + (size_t)k * m, z, m);
        int c = 0; if (k) while (c < m && a[(size_t)(k - 1) * m + c] == z[c]) c++;
        l[k] = (uint8_t)c; k++;
    } while (m && next_perm(z, m));
    *arr = a; *lcp = l; *n = k;
}
// which groups are put in a table (L) and which are looped over (R): the smallest sum of the two products
static void make_plan(plan_t *p, const int *n, int G) {
    int id[9], g = 0; memset(p, 0, sizeof *p); p->pl = p->pr = 1;
    for (int i = 0; i < G; i++) if (n[i] > 1) id[g++] = i; else p->cg[p->nc++] = i;
    if (!g) return;
    double best = 1e300; int bm = 1;
    for (int m = 1; m < (1 << g); m++) {
        double a = 1, b = 1; for (int i = 0; i < g; i++) if (m >> i & 1) a *= n[id[i]]; else b *= n[id[i]];
        if (a > 3e7) continue;
        if (a + b < best) { best = a + b; bm = m; }
    }
    if (best > 1e299) { fprintf(stderr, "the groups of this split are too large\n"); exit(1); }
    for (int i = 0; i < g; i++) if (bm >> i & 1) { p->lg[p->nl++] = id[i]; p->pl *= n[id[i]]; } else { p->rg[p->nr++] = id[i]; p->pr *= n[id[i]]; }
    for (int i = 1; i < p->nl; i++) for (int k = i; k > 0 && n[p->lg[k]] > n[p->lg[k - 1]]; k--) { int t = p->lg[k]; p->lg[k] = p->lg[k - 1]; p->lg[k - 1] = t; }
    for (int i = 1; i < p->nr; i++) for (int k = i; k > 0 && n[p->rg[k]] > n[p->rg[k - 1]]; k--) { int t = p->rg[k]; p->rg[k] = p->rg[k - 1]; p->rg[k - 1] = t; }
}
static void setup_side(side_t *S) {
    memset(S->n3, 0, sizeof S->n3); memset(S->m9, 0, sizeof S->m9); memset(S->cnt27, 0, sizeof S->cnt27);
    for (int i = 0; i < NP; i++) {
        const int v = S->vals[i], r = mod27(v);
        S->n3[mod3(v)]++; S->m9[mod9(v)]++;
        if (S->cnt27[r] == 2) { fprintf(stderr, "three values with the same residue modulo 27: n is too large for this program\n"); exit(1); }
        S->val27[r][S->cnt27[r]++] = v;
    }
    S->npair = 0; for (int r = 0; r < 27; r++) if (S->cnt27[r] == 2) S->npair++;
    if (S->npair > MAXP) { fprintf(stderr, "more than %d pairs modulo 27\n", MAXP); exit(1); }
    S->A2 = S->A3 = 1;
    for (int c = 0; c < 3; c++) {                       // orders of the second digits in the group rho = c
        uint8_t z[NP + 1]; int m = 0;
        for (int d = 0; d < 3; d++) for (int k = 0; k < S->m9[c + 3 * d]; k++) z[m++] = (uint8_t)d;
        make_arr(z, m, &S->arr2[c], &S->lcp2[c], &S->narr2[c]); S->A2 *= S->narr2[c];
    }
    for (int r = 0; r < 9; r++) {                       // orders of the third digits in the group with residue r
        uint8_t z[NP + 1]; int m = 0;
        for (int d = 0; d < 3; d++) for (int k = 0; k < S->cnt27[r + 9 * d]; k++) z[m++] = (uint8_t)d;
        make_arr(z, m, &S->arr3[r], &S->lcp3[r], &S->narr3[r]); S->A3 *= S->narr3[r];
    }
    make_plan(&S->plan2, S->narr2, 3); make_plan(&S->plan3, S->narr3, 9);
}

// ---------- the patterns modulo 3 ----------
// Positions 1, 2, ... get their residue in turn; P_rho mod 3 is kept up to date: position t adds rho[t] times the
// residues already placed at distance s, for every lag s.  Those are read off two bit masks with two tables.
typedef struct { uint32_t M1, M2; f3v P; uint64_t code; int left[3]; } task_t;
typedef struct { uint32_t *cnt; uint64_t *out, nout, cap; } dth_t;
static task_t *tasks; static int ntask, taskcap, DT; static atomic_int tnext;
static int dcollect; static f3v dwant;

static inline f3v nbvec(uint32_t M1, uint32_t M2, int t) {
    const uint32_t JM = (1u << J) - 1;
    uint32_t l1, l2;
    if (t >= J) { l1 = M1 >> (t - J); l2 = M2 >> (t - J); } else { l1 = M1 << (J - t); l2 = M2 << (J - t); }
    f3v a = trev[l1 & JM] + 2 * trev[l2 & JM];                    // positions t - s
    if (t + J >= Q) {                                             // positions t + s - Q
        const int sh = Q - t - 1;
        a = f3add(a, tfwd[(M1 << sh) & JM] + 2 * tfwd[(M2 << sh) & JM]);
    }
    return a;
}
static void dfs(dth_t *D, int t, uint32_t M1, uint32_t M2, f3v P, uint64_t code, int *left) {
    if (t == Q) {
        D->cnt[index3(P)]++;
        if (dcollect && P == dwant) {
            if (D->nout == D->cap) { D->cap = D->cap * 2 + 1024; D->out = realloc(D->out, D->cap * 8); }
            D->out[D->nout++] = code;
        }
        return;
    }
    const f3v nv = nbvec(M1, M2, t);
    if (left[0]) { left[0]--; dfs(D, t + 1, M1, M2, P, code, left); left[0]++; }
    if (left[1]) { left[1]--; dfs(D, t + 1, M1 | 1u << t, M2, f3add(P, nv), code | (uint64_t)1 << (2 * (t - 1)), left); left[1]++; }
    if (left[2]) { left[2]--; dfs(D, t + 1, M1, M2 | 1u << t, f3add(P, f3neg(nv)), code | (uint64_t)2 << (2 * (t - 1)), left); left[2]++; }
}
static void gen_tasks(int t, uint32_t M1, uint32_t M2, f3v P, uint64_t code, int *left) {
    if (t == DT) {
        if (ntask == taskcap) { taskcap = taskcap * 2 + 256; tasks = realloc(tasks, (size_t)taskcap * sizeof *tasks); }
        task_t *T = &tasks[ntask++]; T->M1 = M1; T->M2 = M2; T->P = P; T->code = code; memcpy(T->left, left, sizeof T->left);
        return;
    }
    const f3v nv = nbvec(M1, M2, t);
    if (left[0]) { left[0]--; gen_tasks(t + 1, M1, M2, P, code, left); left[0]++; }
    if (left[1]) { left[1]--; gen_tasks(t + 1, M1 | 1u << t, M2, f3add(P, nv), code | (uint64_t)1 << (2 * (t - 1)), left); left[1]++; }
    if (left[2]) { left[2]--; gen_tasks(t + 1, M1, M2 | 1u << t, f3add(P, f3neg(nv)), code | (uint64_t)2 << (2 * (t - 1)), left); left[2]++; }
}
static void *dfs_worker(void *arg) {
    dth_t *D = arg;
    for (;;) {
        int i = atomic_fetch_add(&tnext, 1); if (i >= ntask) break;
        task_t T = tasks[i]; dfs(D, DT, T.M1, T.M2, T.P, T.code, T.left);
    }
    return NULL;
}
static int cmp_u64(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y; }
// count the patterns of every class modulo 3; with collect, keep those of class S->d1
static void enum_patterns(side_t *S, int collect, int nthreads) {
    int left[3]; memcpy(left, S->n3, sizeof left);
    const int r0 = mod3(S->x0);
    ntask = 0; DT = Q < 7 ? Q : 7; dcollect = collect; dwant = S->d1;
    gen_tasks(1, r0 == 1, r0 == 2 ? 1 : 0, 0, 0, left);
    atomic_store(&tnext, 0);
    pthread_t th[1024]; dth_t D[1024]; memset(D, 0, sizeof(dth_t) * (size_t)nthreads);
    for (int i = 0; i < nthreads; i++) { D[i].cnt = calloc((size_t)pow3[J], 4); pthread_create(&th[i], NULL, dfs_worker, &D[i]); }
    for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);
    if (!S->cnt) S->cnt = malloc((size_t)pow3[J] * 4);
    memset(S->cnt, 0, (size_t)pow3[J] * 4);
    uint64_t tot = 0;
    for (int i = 0; i < nthreads; i++) { for (int d = 0; d < pow3[J]; d++) S->cnt[d] += D[i].cnt[d]; tot += D[i].nout; free(D[i].cnt); }
    if (collect) {
        free(S->pat); S->pat = malloc((tot + 1) * 8); S->npat = 0;
        for (int i = 0; i < nthreads; i++) { if (D[i].nout) memcpy(S->pat + S->npat, D[i].out, D[i].nout * 8); S->npat += D[i].nout; free(D[i].out); }
        qsort(S->pat, S->npat, 8, cmp_u64);
    }
}

// ---------- one thread ----------
// The key of an arrangement is K(s) = P_a(s) for a and -(u^2+r^2) - P_b(s) for b, for s = 1..H-1 (the last lag
// follows from the others).
typedef struct { uint8_t res[Q]; f3v lam[Q]; int32_t py[J]; } p9_t;     // a pattern modulo 9
typedef struct {
    int tid;
    int pb; uint32_t nbk; uint64_t bcap;        // 2^pb buckets of bcap hashes for each side
    uint64_t *buf[2]; uint32_t *bcnt[2];        // the hashes of a and of b, sorted into buckets by their top bits
    uint64_t *wc; uint32_t *jt;                 // write buffers (8 hashes per bucket); table for one bucket
    const side_t *S; int mode;                  // 0: store a, 1: look up b, 2 and 3: find the a and the b of a hit again
    int sign;                                   // +1 for a, -1 for b
    uint32_t npass, npass0, pass; int overflow;
    uint64_t cnt;
    int nhit, hcap; uint64_t *hh;                               // hashes that were found in the table
    int nfound[2], fcap[2]; uint64_t *fh[2]; int8_t (*fs[2])[Q];        // arrangements with such a hash, a and b
    const int *tgt;                             // residues modulo 27 that P must have, tgt[1..J]
    uint64_t nsol, nfalse;
    // patterns modulo 9 of the two sides for the second digits cur_c2
    uint64_t cur_c2; p9_t *p9[2]; uint64_t n9[2], cap9[2]; int skip;
    // the groups of the pattern at hand, and the contributions of their orders
    int gm[9], gp[9][NP]; f3v *tab[9]; f3v lam[Q];
    // table of sums
    int hbits; uint32_t hgen; uint64_t *hhead; int32_t *hnext; f3v *hkey, *ntab;
    // a pattern modulo 27
    int np, mlev, i1, i2, f1, f2, a1[2], a2[2];
    int pp[MAXP], pq[MAXP], pv[MAXP], pw[MAXP]; int8_t pe[MAXP];
    int32_t xb[Q];
    uint64_t Qm[MAXP][MAXP], Fs[MAXP + 1][MAXP];
    spec_t D[MAXP], Es[MAXP + 1], C8[8];        // C8: the eight sums +-D[2] +-D[1] +-D[0]
} ctx_t;

static pthread_mutex_t outmx = PTHREAD_MUTEX_INITIALIZER;
static atomic_ullong g_sol;

static void report(ctx_t *X, const int8_t *a, const int8_t *b) {       // confirm a hit with exact integers
    int aa[Q + H], bb[Q + H];
    for (int i = 0; i < Q + H; i++) { aa[i] = a[i % Q]; bb[i] = b[i % Q]; }
    for (int s = 1; s <= H; s++) {
        int pa = 0, pb = 0;
        for (int t = 0; t < Q; t++) { pa += aa[t] * aa[t + s]; pb += bb[t] * bb[t + s]; }
        if (pa + pb != Tneg) { X->nfalse++; return; }
    }
    X->nsol++; atomic_fetch_add(&g_sol, 1);
    pthread_mutex_lock(&outmx);
    char name[64]; snprintf(name, sizeof name, "solutions_n%d.txt", N);
    FILE *fo = fopen(name, "a");
    for (int k = 0; k < 2; k++) {
        FILE *f = k ? fo : stdout; if (!f) continue;
        fprintf(f, "SOLUTION n=%d u=%d r=%d a=[", N, U, R);
        for (int i = 0; i < Q; i++) fprintf(f, "%d%s", a[i], i < Q - 1 ? "," : "] b=[");
        for (int i = 0; i < Q; i++) fprintf(f, "%d%s", b[i], i < Q - 1 ? "," : "]\n");
        fflush(f);
    }
    if (fo) fclose(fo);
    pthread_mutex_unlock(&outmx);
}

// after both sides are in the buckets: match them bucket by bucket, in a table that fits in the cache.
// The table holds 32 bits of each hash of a; a hit is followed up with the whole hash and then with exact integers.
static void join(ctx_t *X) {
    X->cnt = 0;
    for (uint32_t k = 0; k < X->nbk; k++) {
        const uint64_t *pa = X->buf[0] + (uint64_t)k * X->bcap, *pb_ = X->buf[1] + (uint64_t)k * X->bcap;
        const uint32_t na = X->bcnt[0][k], nbb = X->bcnt[1][k];
        uint32_t ts = 16; while (ts < 4 * na) ts *= 2;
        const uint32_t tm = ts - 1;
        uint32_t *jt = X->jt;
        memset(jt, 0, (size_t)ts * 4);
        X->cnt += na;
        for (uint32_t i = 0; i < na; i++) {
            const uint64_t h = pa[i]; uint32_t j = (uint32_t)(h >> 32) & tm, tag = (uint32_t)h | 1;
            while (jt[j]) j = (j + 1) & tm;
            jt[j] = tag;
        }
        for (uint32_t i = 0; i < nbb; i++) {
            const uint64_t h = pb_[i]; uint32_t j = (uint32_t)(h >> 32) & tm, tag = (uint32_t)h | 1;
            while (jt[j]) {
                if (jt[j] == tag) {
                    if (X->nhit == X->hcap) { X->hcap = X->hcap * 2 + 16; X->hh = realloc(X->hh, (size_t)X->hcap * 8); }
                    X->hh[X->nhit++] = h;
                    break;
                }
                j = (j + 1) & tm;
            }
        }
    }
}
// move 8 hashes (one cache line) from a write buffer to its bucket
static inline void put_line(uint64_t *dst, const uint64_t *src) {
#if defined(__x86_64__) && !defined(NO_STREAM)
    for (int i = 0; i < 8; i++) _mm_stream_si64((long long *)dst + i, (long long)src[i]);      // no read of the target line
#else
    memcpy(dst, src, 64);
#endif
}
static void flush_side(ctx_t *X, int sd) {
    for (uint32_t k = 0; k < X->nbk; k++) {
        uint32_t c = X->bcnt[sd][k], r = c & 7;
        if (r && c <= X->bcap) memcpy(X->buf[sd] + (uint64_t)k * X->bcap + (c - r), X->wc + (uint64_t)k * 8, r * 8);
    }
}

static void arrangement(const ctx_t *X, int8_t *q) {
    for (int t = 0; t < Q; t++) q[t] = (int8_t)X->xb[t];
    for (int i = 0; i < X->np; i++) {
        if (X->pe[i] > 0) { q[X->pp[i]] = (int8_t)X->pv[i]; q[X->pq[i]] = (int8_t)X->pw[i]; }
        else              { q[X->pp[i]] = (int8_t)X->pw[i]; q[X->pq[i]] = (int8_t)X->pv[i]; }
    }
}
#ifdef CHECK
static atomic_ullong g_checked, g_dropped;
static double max_psd(const int8_t *q) {            // in double precision, from the definition
    static double co[Q], si[Q]; static atomic_int ready;
    if (!atomic_load(&ready)) { pthread_mutex_lock(&outmx); for (int t = 0; t < Q; t++) { co[t] = cos(2 * acos(-1.0) * t / Q); si[t] = sin(2 * acos(-1.0) * t / Q); } atomic_store(&ready, 1); pthread_mutex_unlock(&outmx); }
    double mx = 0;
    for (int k = 1; k <= H; k++) {
        double re = 0, im = 0;
        for (int t = 0; t < Q; t++) { re += q[t] * co[(k * t) % Q]; im += q[t] * si[(k * t) % Q]; }
        if (re * re + im * im > mx) mx = re * re + im * im;
    }
    return mx;
}
static void check_dropped(const ctx_t *X) {        // a dropped arrangement must exceed the bound in exact terms
    int8_t q[Q]; arrangement(X, q);
    if (max_psd(q) <= (double)N * ((double)N * N - 1) / 3 + 1e-6) { fprintf(stderr, "check: the spectral test dropped an arrangement below the bound\n"); exit(2); }
    atomic_fetch_add(&g_dropped, 1);
}
static void check_leaf(const ctx_t *X, uint64_t hl) {
    int8_t q[Q]; arrangement(X, q);
    if (use_psd && max_psd(q) > keep_lim) { fprintf(stderr, "check: the spectral test kept an arrangement above the bound\n"); exit(2); }
    int aa[Q + H], seen[2 * N + 1]; memset(seen, 0, sizeof seen);
    for (int i = 0; i < Q + H; i++) aa[i] = q[i % Q];
    if (aa[0] != X->S->x0) { fprintf(stderr, "check: position 0\n"); exit(2); }
    for (int i = 1; i < Q; i++) { if (seen[aa[i] + N]++) { fprintf(stderr, "check: a value is used twice\n"); exit(2); } }
    for (int i = 0; i < NP; i++) if (!seen[X->S->vals[i] + N]) { fprintf(stderr, "check: a value is missing\n"); exit(2); }
    uint64_t h = 0;
    for (int s = 1; s <= LK; s++) {
        int p = 0; for (int t = 0; t < Q; t++) p += aa[t] * aa[t + s];
        h += (uint64_t)(int64_t)(X->sign > 0 ? p : Tneg - p) * hc[s - 1];
        if (s <= jj ? mod27(p) != X->tgt[s] : mod9(p) != X->tgt[s] % 9) { fprintf(stderr, "check: class\n"); exit(2); }
    }
    if (h != hl) { fprintf(stderr, "check: hash of the key\n"); exit(2); }
    if (aa[1] > aa[Q - 1]) { fprintf(stderr, "check: mirror\n"); exit(2); }
    atomic_fetch_add(&g_checked, 1);
}
#endif

// a complete arrangement; hl is the linear hash of its key
static inline void leaf(ctx_t *X, uint64_t hl) {
    uint64_t h = mix(hl); if (!h) h = 1;
    if (X->npass > 1 && (uint32_t)h % X->npass != X->pass) return;
#ifdef CHECK
    if (X->mode < 2) check_leaf(X, hl);
#endif
    if (X->mode >= 2) {
        for (int j = 0; j < X->nhit; j++) if (X->hh[j] == h) {
            int sd = X->mode - 2;
            if (X->nfound[sd] == X->fcap[sd]) { X->fcap[sd] = X->fcap[sd] * 2 + 16; X->fh[sd] = realloc(X->fh[sd], (size_t)X->fcap[sd] * 8); X->fs[sd] = realloc(X->fs[sd], (size_t)X->fcap[sd] * Q); }
            arrangement(X, X->fs[sd][X->nfound[sd]]);
            X->fh[sd][X->nfound[sd]++] = h;
            break;
        }
        return;
    }
    const int sd = X->mode;
    const uint32_t bk = X->pb ? (uint32_t)(h >> (64 - X->pb)) : 0, c = X->bcnt[sd][bk]++;
    X->wc[(uint64_t)bk * 8 + (c & 7)] = h;
    if ((c & 7) == 7) {
        if (c >= X->bcap) { X->overflow = 1; return; }
        put_line(X->buf[sd] + (uint64_t)bk * X->bcap + (c - 7), X->wc + (uint64_t)bk * 8);
    }
}

// The 2^p arrangements of a pattern modulo 27.  Pair i holds the values v, w at the positions p, q (sign +1) or
// w, v (sign -1).  With m = (v+w)/2 and d = (v-w)/2 the key is
//     K = c + sum_i e_i L_i + sum_{i<k} e_i e_k Q_ik,
// and the same holds for its linear hash, with the hashes of c, L_i, Q_ik; x(w) = E0 + sum_i e_i D_i.
static inline int mirror_ok(const ctx_t *X) {
    const int a1 = X->i1 < 0 ? X->f1 : X->a1[X->pe[X->i1] < 0];
    const int a2 = X->i2 < 0 ? X->f2 : X->a2[X->pe[X->i2] < 0];
    return a1 < a2;
}
// is |E + sg D|^2 within the bound at every frequency?
static __attribute__((noinline)) int spec_ok(const spec_t *restrict E, const spec_t *restrict D, int sg) {
    int bad = 0;
    for (int k = 0; k < FW; k++) {
        const int32_t re = (int16_t)(E->v[2 * k] + sg * D->v[2 * k]), im = (int16_t)(E->v[2 * k + 1] + sg * D->v[2 * k + 1]);
        bad |= (re * re + im * im > LIMI);
    }
    return !bad;
}
static inline void spec_add(spec_t *restrict o, const spec_t *restrict E, const spec_t *restrict D, int sg) {
    for (int k = 0; k < 2 * FW; k++) o->v[k] = (int16_t)(E->v[k] + sg * D->v[k]);
}
static inline void spec_acc(spec_t *restrict E, const spec_t *restrict D, int sg) {
    for (int k = 0; k < 2 * FW; k++) E->v[k] = (int16_t)(E->v[k] + sg * D->v[k]);
}
// the same test for E + C[j], j = 0..7; bit j of the result is set if it is within the bound.
// One multiply-add instruction gives re^2 + im^2 for neighbouring 16-bit numbers; without x86 the same is
// written with compiler vectors, which every target turns into its own instructions.
static inline unsigned spec_mask8(const spec_t *E, const spec_t *C) {
    unsigned m = 0;
#if defined(__AVX512BW__) && !defined(NO_AVX512) && !defined(GENERIC_SPEC) && FW == 16
    const __m512i e = _mm512_load_si512((const void *)E->v), lim = _mm512_set1_epi32(LIMI);
    for (int j = 0; j < 8; j++) {
        const __m512i v = _mm512_add_epi16(e, _mm512_load_si512((const void *)C[j].v));
        m |= (unsigned)(_mm512_cmpgt_epi32_mask(_mm512_madd_epi16(v, v), lim) == 0) << j;
    }
#elif defined(__AVX2__) && !defined(GENERIC_SPEC)
    const __m256i lim = _mm256_set1_epi32(LIMI);
    {                                               // the first eight frequencies, for all eight
        const __m256i e = _mm256_load_si256((const __m256i *)E->v);
        for (int j = 0; j < 8; j++) {
            const __m256i v = _mm256_add_epi16(e, _mm256_load_si256((const __m256i *)C[j].v));
            m |= (unsigned)(_mm256_movemask_epi8(_mm256_cmpgt_epi32(_mm256_madd_epi16(v, v), lim)) == 0) << j;
        }
    }
    for (int k = 16; k < 2 * FW && m; k += 16) {    // the other frequencies, for those that are left
        const __m256i e = _mm256_load_si256((const __m256i *)(E->v + k));
        for (unsigned mm = m; mm; mm &= mm - 1) {
            const int j = __builtin_ctz(mm);
            const __m256i v = _mm256_add_epi16(e, _mm256_load_si256((const __m256i *)(C[j].v + k)));
            if (_mm256_movemask_epi8(_mm256_cmpgt_epi32(_mm256_madd_epi16(v, v), lim))) m &= ~(1u << j);
        }
    }
#elif defined(__SSE2__) && !defined(GENERIC_SPEC)
    const __m128i lim = _mm_set1_epi32(LIMI);
    {
        const __m128i e0 = _mm_load_si128((const __m128i *)E->v), e1 = _mm_load_si128((const __m128i *)(E->v + 8));
        for (int j = 0; j < 8; j++) {
            const __m128i v0 = _mm_add_epi16(e0, _mm_load_si128((const __m128i *)C[j].v)), v1 = _mm_add_epi16(e1, _mm_load_si128((const __m128i *)(C[j].v + 8)));
            m |= (unsigned)(_mm_movemask_epi8(_mm_or_si128(_mm_cmpgt_epi32(_mm_madd_epi16(v0, v0), lim), _mm_cmpgt_epi32(_mm_madd_epi16(v1, v1), lim))) == 0) << j;
        }
    }
    for (int k = 16; k < 2 * FW && m; k += 16) {
        const __m128i e0 = _mm_load_si128((const __m128i *)(E->v + k)), e1 = _mm_load_si128((const __m128i *)(E->v + k + 8));
        for (unsigned mm = m; mm; mm &= mm - 1) {
            const int j = __builtin_ctz(mm);
            const __m128i v0 = _mm_add_epi16(e0, _mm_load_si128((const __m128i *)(C[j].v + k))), v1 = _mm_add_epi16(e1, _mm_load_si128((const __m128i *)(C[j].v + k + 8)));
            if (_mm_movemask_epi8(_mm_or_si128(_mm_cmpgt_epi32(_mm_madd_epi16(v0, v0), lim), _mm_cmpgt_epi32(_mm_madd_epi16(v1, v1), lim)))) m &= ~(1u << j);
        }
    }
#else
    typedef uint16_t v8u __attribute__((vector_size(16)));
    typedef uint32_t v4u __attribute__((vector_size(16)));
    typedef int32_t v4i __attribute__((vector_size(16)));
    const v4i lim = {LIMI, LIMI, LIMI, LIMI};
    for (int j = 0; j < 8; j++) {
        v4i bad = {0, 0, 0, 0};
        for (int k = 0; k < 2 * FW; k += 8) {
            v8u a, b; memcpy(&a, E->v + k, 16); memcpy(&b, C[j].v + k, 16);
            const v8u v = a + b;                    // modulo 2^16
            v4u x; memcpy(&x, &v, 16);              // two 16-bit numbers in each 32-bit one
            const v4i re = (v4i)(x << 16) >> 16, im = (v4i)x >> 16;
            bad |= ((v4i)((v4u)re * (v4u)re + (v4u)im * (v4u)im) > lim);
        }
        m |= (unsigned)!(bad[0] | bad[1] | bad[2] | bad[3]) << j;
    }
#endif
    return m;
}
static inline void leaf_if(ctx_t *X, uint64_t hl, const spec_t *E, const spec_t *D, int sg) {
    if (!use_psd || spec_ok(E, D, sg)) leaf(X, hl);
#ifdef CHECK
    else if (X->mode < 2) check_dropped(X);
#endif
}
// Few pairs: a binary tree over the signs, from the last pair down.  F[k] = L_k + sum over the pairs chosen so
// far of e_i Q_ik.
static void tree(ctx_t *X, int i, uint64_t K, const uint64_t *F, const spec_t *E) {
    const uint64_t Fi = F[i];
    for (int e = 1; e >= -1; e -= 2) {
        const uint64_t Ke = e > 0 ? K + Fi : K - Fi;
        X->pe[i] = (int8_t)e;
        if (i == X->mlev && !mirror_ok(X)) continue;
        if (i == 0) { leaf_if(X, Ke, E, &X->D[0], e); continue; }
        uint64_t *F2 = X->Fs[i]; const uint64_t *Qi = X->Qm[i];
        if (e > 0) for (int k = 0; k < i; k++) F2[k] = F[k] + Qi[k];
        else       for (int k = 0; k < i; k++) F2[k] = F[k] - Qi[k];
        if (use_psd) spec_add(&X->Es[i], E, &X->D[i], e);
        tree(X, i - 1, Ke, F2, &X->Es[i]);
    }
}
static inline uint64_t neg_if(uint64_t x, uint64_t s) { return (x ^ s) - s; }     // x for s = 0, -x for s = all ones
// Many pairs.  The pairs nf..np-1 hold position 1 or Q-1: their signs are tried first (mirror rule).  The pairs
// 3..nf-1 are run through in Gray code; V[k] = L_k + sum of e_i Q_ik over the other pairs from 3 on, so that
// changing the sign of pair i changes K by 2 V[i], and V[0..2] are what the last three pairs need.  The last
// three pairs give eight arrangements, tested together; a hash is formed only for those that pass.
static void walk(ctx_t *X, uint64_t c, const uint64_t *L, const spec_t *E0, int nf) {
    const int np = X->np, nsp = np - nf, nt = nf - 3;
    const uint64_t q10 = X->Qm[1][0], q20 = X->Qm[2][0], q21 = X->Qm[2][1];
    for (int sc = 0; sc < (1 << nsp); sc++) {
        for (int i = 0; i < nsp; i++) X->pe[nf + i] = (int8_t)((sc >> i & 1) ? -1 : 1);
        if (nsp && !mirror_ok(X)) continue;
        uint64_t K = c, V[MAXP] __attribute__((aligned(32)));
        spec_t E = *E0;
        for (int k = 0; k < nf; k++) V[k] = L[k];
        for (int i = nf; i < np; i++) {             // the pairs with a fixed sign
            const uint64_t s = X->pe[i] < 0 ? ~(uint64_t)0 : 0;
            K += neg_if(L[i], s);
            for (int k = nf; k < i; k++) K += neg_if(X->Qm[i][k], s ^ (X->pe[k] < 0 ? ~(uint64_t)0 : 0));
            for (int k = 0; k < nf; k++) V[k] += neg_if(X->Qm[i][k], s);
            if (use_psd) spec_acc(&E, &X->D[i], X->pe[i]);
        }
        for (int i = 3; i < nf; i++) {              // the pairs of the Gray code, all with sign +1 at first
            X->pe[i] = 1;
            K += V[i];                              // L_i with the fixed pairs, and the pairs 3..i-1
            for (int k = i + 1; k < nf; k++) V[k] += X->Qm[i][k];
            if (use_psd) spec_acc(&E, &X->D[i], 1);
        }
        for (int i = 3; i < nf; i++) {
            for (int k = i + 1; k < nf; k++) V[i] += X->Qm[i][k];      // V[i] also needs the pairs above i
            for (int b = 0; b < 3; b++) V[b] += X->Qm[i][b];
        }
        for (uint32_t n = 0;;) {
            unsigned m = use_psd ? spec_mask8(&E, X->C8) : 255u;
#ifdef CHECK
            if (X->mode < 2) for (int j = 0; j < 8; j++) if (!(m >> j & 1)) {
                X->pe[2] = (int8_t)(j & 4 ? -1 : 1); X->pe[1] = (int8_t)(j & 2 ? -1 : 1); X->pe[0] = (int8_t)(j & 1 ? -1 : 1);
                check_dropped(X);
            }
#endif
            for (; m; m &= m - 1) {
                const int j = __builtin_ctz(m);
                const uint64_t s2 = -(uint64_t)(j >> 2 & 1), s1 = -(uint64_t)(j >> 1 & 1), s0 = -(uint64_t)(j & 1);
                X->pe[2] = (int8_t)(j & 4 ? -1 : 1); X->pe[1] = (int8_t)(j & 2 ? -1 : 1); X->pe[0] = (int8_t)(j & 1 ? -1 : 1);
                leaf(X, K + neg_if(V[2], s2) + neg_if(V[1] + neg_if(q21, s2), s1) + neg_if(V[0] + neg_if(q20, s2) + neg_if(q10, s1), s0));
            }
            if (++n >> nt) break;
            const int i = 3 + __builtin_ctz(n);
            const uint64_t *Qi = X->Qm[i];
            if (X->pe[i] > 0) {                     // +1 -> -1
                X->pe[i] = -1; K -= 2 * V[i];
                for (int k = 0; k < nf; k++) V[k] -= 2 * Qi[k];
                if (use_psd) spec_acc(&E, &X->D[i], -2);
            } else {
                X->pe[i] = 1; K += 2 * V[i];
                for (int k = 0; k < nf; k++) V[k] += 2 * Qi[k];
                if (use_psd) spec_acc(&E, &X->D[i], 2);
            }
        }
    }
}
// all arrangements with the residues r27[1..NP] modulo 27
static void pattern27(ctx_t *X, const uint8_t *r27) {
    const side_t *S = X->S; const int sg = X->sign;
    int first[27], np = 0, nsp = 0, tp[MAXP], tq[MAXP], tv[MAXP], tw[MAXP];
    for (int r = 0; r < 27; r++) first[r] = -1;
    int32_t *xb = X->xb;
    xb[0] = S->x0;
    for (int t = 1; t < Q; t++) {
        const int r = r27[t];
        if (S->cnt27[r] == 1) xb[t] = S->val27[r][0];
        else if (first[r] < 0) first[r] = t;
        else { tp[np] = first[r]; tq[np] = t; tv[np] = S->val27[r][0]; tw[np] = S->val27[r][1]; np++; }
    }
    // the pairs that hold position 1 or Q-1 get the last numbers
    X->i1 = X->i2 = -1; X->f1 = xb[1]; X->f2 = xb[Q - 1];
    int n = 0;
    for (int pass = 0; pass < 2; pass++)
        for (int i = 0; i < np; i++) {
            const int sp = (tp[i] == 1 || tq[i] == Q - 1);
            if (sp != pass) continue;
            X->pp[n] = tp[i]; X->pq[n] = tq[i]; X->pv[n] = tv[i]; X->pw[n] = tw[i];
            if (sp) {
                nsp++;
                if (tp[i] == 1) { X->i1 = n; X->a1[0] = tv[i]; X->a1[1] = tw[i]; }
                if (tq[i] == Q - 1) { X->i2 = n; X->a2[0] = tw[i]; X->a2[1] = tv[i]; }
            }
            n++;
        }
    X->np = np; X->mlev = nsp ? np - nsp : -1;
    if (!nsp && !(X->f1 < X->f2)) return;
    const int nf = np - nsp;
    int32_t dl[MAXP];
    for (int i = 0; i < np; i++) { const int m = (X->pv[i] + X->pw[i]) / 2; dl[i] = (X->pv[i] - X->pw[i]) / 2; xb[X->pp[i]] = xb[X->pq[i]] = m; }
    int32_t fw[2 * Q], rv[2 * Q];
    for (int k = 0; k < 2 * Q; k++) { fw[k] = xb[k % Q]; rv[k] = xb[(2 * Q - k) % Q]; }
    uint64_t hk = 0, *L = X->Fs[MAXP];
    for (int s = 1; s <= LK; s++) { int32_t p = 0; for (int t = 0; t < Q; t++) p += fw[t] * fw[t + s]; hk += (uint64_t)(int64_t)p * hc[s - 1]; }
    for (int i = 0; i < np; i++) {
        const int p = X->pp[i], q = X->pq[i];
        hk -= (uint64_t)(int64_t)(dl[i] * dl[i]) * Hd[p][q];
        const int32_t *f1 = fw + p + 1, *r1 = rv + (Q - p) + 1, *f2 = fw + q + 1, *r2 = rv + (Q - q) + 1;
        uint64_t h = 0;
        for (int s = 0; s < LK; s++) h += (uint64_t)(int64_t)(f1[s] + r1[s] - f2[s] - r2[s]) * hc[s];
        L[i] = (uint64_t)(int64_t)(sg * dl[i]) * h;
        X->Qm[i][i] = 0;
        for (int k = 0; k < i; k++)
            X->Qm[i][k] = X->Qm[k][i] = (uint64_t)(int64_t)(sg * dl[i] * dl[k]) * (Hd[p][X->pp[k]] + Hd[q][X->pq[k]] - Hd[p][X->pq[k]] - Hd[q][X->pp[k]]);
    }
    if (sg < 0) hk = hT - hk;
    spec_t *E = &X->Es[MAXP];
    if (use_psd) {                                  // x(w) for the means, and what the sign of each pair adds
        int32_t acc[2 * FW];
        for (int k = 0; k < 2 * FW; k++) acc[k] = 0;
        for (int t = 0; t < Q; t++) { const int32_t v = xb[t]; const int32_t *w = Wi[t]; for (int k = 0; k < 2 * FW; k++) acc[k] += v * w[k]; }
        for (int k = 0; k < 2 * FW; k++) E->v[k] = (int16_t)((acc[k] + (1 << (SCsh - 1))) >> SCsh);
        for (int i = 0; i < np; i++) {
            const spec_t *d = &Dt[X->pp[i]][X->pq[i]];
            if (dl[i] > 0) X->D[i] = *d; else for (int k = 0; k < 2 * FW; k++) X->D[i].v[k] = (int16_t)-d->v[k];
        }
        if (nf >= 3) for (int j = 0; j < 8; j++) {
            const int s2 = j & 4 ? -1 : 1, s1 = j & 2 ? -1 : 1, s0 = j & 1 ? -1 : 1;
            for (int k = 0; k < 2 * FW; k++) X->C8[j].v[k] = (int16_t)(s2 * X->D[2].v[k] + s1 * X->D[1].v[k] + s0 * X->D[0].v[k]);
        }
    }
    if (np == 0) { static const spec_t zero; leaf_if(X, hk, E, &zero, 1); }
    else if (nf >= 3) walk(X, hk, L, E, nf);
    else tree(X, np - 1, hk, L, E);
}

// ---------- the digits of one level ----------
// contributions of all orders of the digits in a group: out[k] = sum_i digit_k[i] * lam[i]
static void ctab(f3v *out, const uint8_t *arr, const uint8_t *lcp, int n, int m, const f3v *lam) {
    f3v S[NP + 2], l2[NP + 1];
    for (int i = 0; i < m; i++) l2[i] = f3neg(lam[i]);
    S[0] = 0;
    for (int k = 0; k < n; k++) {
        const uint8_t *d = arr + (size_t)k * m;
        for (int i = k ? lcp[k] : 0; i < m; i++) S[i + 1] = d[i] == 0 ? S[i] : f3add(S[i], d[i] == 1 ? lam[i] : l2[i]);
        out[k] = S[m];
    }
}
static inline uint32_t hslot(const ctx_t *X, f3v key) { return (uint32_t)((key * 0x9E3779B97F4A7C15ULL) >> (64 - X->hbits)); }
// all choices of one order per group whose contributions add up to tau on the digits of mask
static void solve(ctx_t *X, const plan_t *pl, const int *n, f3v tau, f3v mask, void (*cb)(ctx_t *, const int *)) {
    int k[9] = {0, 0, 0, 0, 0, 0, 0, 0, 0}, kk[9];
    f3v part[10];
    for (int i = 0; i < pl->nc; i++) tau = f3sub(tau, X->tab[pl->cg[i]][0]);
    tau &= mask;
    const int nl = pl->nl, nr = pl->nr;
    if (!nl) { if (!tau) cb(X, k); return; }
    // the table of the sums over the groups of L; a slot of another call counts as empty
    if (++X->hgen == 0) { memset(X->hhead, 0, ((size_t)1 << X->hbits) * 8); X->hgen = 1; }
    const uint64_t gen = (uint64_t)X->hgen << 32;
    int32_t cnt = 0;
    for (int i = 0; i < nl; i++) kk[i] = 0;
    part[nl] = 0; for (int i = nl - 1; i >= 1; i--) part[i] = f3add(part[i + 1], X->tab[pl->lg[i]][0]);
    {
        const f3v *t0 = X->tab[pl->lg[0]]; const int n0 = n[pl->lg[0]];
        for (;;) {
            const f3v base = part[1];
            for (int a = 0; a < n0; a++) {
                const f3v key = f3add(base, t0[a]) & mask; const uint32_t h = hslot(X, key); const uint64_t w = X->hhead[h];
                X->hkey[cnt] = key; X->hnext[cnt] = (w >> 32 << 32) == gen ? (int32_t)(uint32_t)w : -1; X->hhead[h] = gen | (uint32_t)cnt; cnt++;
            }
            int i = 1; while (i < nl && ++kk[i] == n[pl->lg[i]]) { kk[i] = 0; i++; }
            if (i >= nl) break;
            for (int q = i; q >= 1; q--) part[q] = f3add(part[q + 1], X->tab[pl->lg[q]][kk[q]]);
        }
    }
    // the sums over the groups of R, looked up
    for (int i = 0; i < nr; i++) kk[i] = 0;
    part[nr] = 0; for (int i = nr - 1; i >= 1; i--) part[i] = f3add(part[i + 1], X->tab[pl->rg[i]][0]);
    {
        const int n0 = nr ? n[pl->rg[0]] : 1;
        f3v *nt = X->ntab;
        if (nr) { const f3v *t0 = X->tab[pl->rg[0]]; for (int a = 0; a < n0; a++) nt[a] = f3neg(t0[a]); } else nt[0] = 0;
        for (;;) {
            const f3v base = nr ? f3sub(tau, part[1]) : tau;
            for (int a = 0; a < n0; a++) {
                const f3v need = f3add(base, nt[a]) & mask; const uint64_t w = X->hhead[hslot(X, need)];
                if ((w >> 32 << 32) != gen) continue;
                for (int32_t e = (int32_t)(uint32_t)w; e >= 0; e = X->hnext[e]) if (X->hkey[e] == need) {
                    uint32_t idx = (uint32_t)e;
                    for (int i = 0; i < nl; i++) { k[pl->lg[i]] = (int)(idx % (uint32_t)n[pl->lg[i]]); idx /= (uint32_t)n[pl->lg[i]]; }
                    if (nr) { k[pl->rg[0]] = a; for (int i = 1; i < nr; i++) k[pl->rg[i]] = kk[i]; }
                    cb(X, k);
                }
            }
            int i = 1; while (i < nr && ++kk[i] == n[pl->rg[i]]) { kk[i] = 0; i++; }
            if (i >= nr) break;
            for (int q = i; q >= 1; q--) part[q] = f3add(part[q + 1], X->tab[pl->rg[q]][kk[q]]);
        }
    }
}

// second digits: a pattern modulo 9 is found; keep it
static void cb2(ctx_t *X, const int *k) {
    const side_t *S = X->S; const int sd = S->isb;
    if (X->n9[sd] == X->cap9[sd]) { X->cap9[sd] = X->cap9[sd] * 2 + 256; X->p9[sd] = realloc(X->p9[sd], X->cap9[sd] * sizeof(p9_t)); }
    p9_t *p = &X->p9[sd][X->n9[sd]++];
    p->res[0] = (uint8_t)mod9(S->x0);
    for (int c = 0; c < 3; c++) { const uint8_t *z = S->arr2[c] + (size_t)k[c] * S->n3[c]; for (int i = 0; i < S->n3[c]; i++) p->res[X->gp[c][i]] = (uint8_t)(c + 3 * z[i]); }
    memcpy(p->lam, X->lam, sizeof p->lam);
    for (int s = 1; s <= J; s++) { int v = 0; for (int t = 0; t < Q; t++) v += p->res[t] * p->res[(t + s) % Q]; p->py[s - 1] = v % 27; }
}
// all patterns modulo 9 of one side with P = tgt9[s] modulo 9 for s = 1..J
static void build_p9(ctx_t *X, const side_t *S, const int *tgt9) {
    const int sd = S->isb;
    X->S = S; X->n9[sd] = 0;
    const int z0 = mod9(S->x0) / 3;
    for (uint64_t ip = 0; ip < S->npat; ip++) {
        const uint64_t code = S->pat[ip];
        int rho[Q]; f3v tau = 0, l1[NP + 1];
        rho[0] = mod3(S->x0); X->gm[0] = X->gm[1] = X->gm[2] = 0;
        for (int t = 1; t <= NP; t++) { rho[t] = (int)((code >> (2 * (t - 1))) & 3); X->gp[rho[t]][X->gm[rho[t]]++] = t; }
        for (int t = 0; t < Q; t++) { f3v v = 0; for (int s = 1; s <= J; s++) v |= (f3v)((rho[(t + s) % Q] + rho[(t - s + Q) % Q]) % 3) << (4 * (s - 1)); X->lam[t] = v; }
        for (int s = 1; s <= J; s++) {
            int p = 0; for (int t = 0; t < Q; t++) p += rho[t] * rho[(t + s) % Q];
            const int diff = mod9(tgt9[s] - p);
            if (diff % 3) { fprintf(stderr, "a pattern is not in its class modulo 3\n"); exit(2); }
            tau |= (f3v)mod3(diff / 3 - z0 * dig(X->lam[0], s - 1)) << (4 * (s - 1));
        }
        for (int c = 0; c < 3; c++) { for (int i = 0; i < S->n3[c]; i++) l1[i] = X->lam[X->gp[c][i]]; ctab(X->tab[c], S->arr2[c], S->lcp2[c], S->narr2[c], S->n3[c], l1); }
        solve(X, &S->plan2, S->narr2, tau, Jmask, cb2);
    }
}
// third digits: a pattern modulo 27 is found; list its arrangements
static void cb3(ctx_t *X, const int *k) {
    const side_t *S = X->S; uint8_t r27[Q];
    r27[0] = 0;
    for (int r = 0; r < 9; r++) { const uint8_t *w = S->arr3[r] + (size_t)k[r] * S->m9[r]; for (int i = 0; i < S->m9[r]; i++) r27[X->gp[r][i]] = (uint8_t)(r + 9 * w[i]); }
    pattern27(X, r27);
}
// all arrangements of side S in the class tgt[1..J] (modulo 27 for s <= jj, modulo 9 beyond)
static void run_side(ctx_t *X, const side_t *S, const int *tgt, int mode) {
    const int sd = S->isb;
    X->S = S; X->mode = mode; X->tgt = tgt; X->sign = sd ? -1 : 1;
    if (mode < 2) memset(X->bcnt[mode], 0, (size_t)X->nbk * 4);
    const int w0 = mod27(S->x0) / 9;
    for (uint64_t ip = 0; ip < X->n9[sd] && !X->overflow; ip++) {
        const p9_t *p = &X->p9[sd][ip];
        f3v tau = 0, l1[NP + 1];
        for (int r = 0; r < 9; r++) X->gm[r] = 0;
        for (int t = 1; t <= NP; t++) { const int r = p->res[t]; X->gp[r][X->gm[r]++] = t; }
        for (int s = 1; s <= jj; s++) {
            const int diff = mod27(tgt[s] - p->py[s - 1]);
            if (diff % 9) { fprintf(stderr, "a pattern is not in its class modulo 9\n"); exit(2); }
            tau |= (f3v)mod3(diff / 9 - w0 * dig(p->lam[0], s - 1)) << (4 * (s - 1));
        }
        for (int r = 0; r < 9; r++) { for (int i = 0; i < S->m9[r]; i++) l1[i] = p->lam[X->gp[r][i]]; ctab(X->tab[r], S->arr3[r], S->lcp3[r], S->narr3[r], S->m9[r], l1); }
        solve(X, &S->plan3, S->narr3, tau, jmask, cb3);
    }
    if (mode < 2) flush_side(X, mode);
}

// ---------- classes ----------
static int nthreads = 1;
static double mem_gb = 0;
static uint64_t seed = 1, first_class = 0, num_classes = 1;
static double tlimit = 1e18, t0;
static atomic_ullong g_next, g_done, g_a, g_b, g_false, g_redo, g_skip;
// Stopping and continuing.  A signal (SIGTERM, SIGINT, SIGHUP), -T or -x lets every thread finish the class it has
// in hand and then stops.  With -R file the place to continue is written to the file every CKPT_SEC seconds and
// at the end, and read from it at the start: all classes below it are done.
#ifndef CKPT_SEC
#define CKPT_SEC 20
#endif
static volatile sig_atomic_t g_stop;
static void on_signal(int sig) { (void)sig; g_stop = 1; }
static atomic_ullong g_cur[1024];           // the class each thread has in hand
static atomic_int g_alive;
static unsigned long long stop_after = 0;   // -x: stop after this many solutions
static const char *rfile; static char rparams[768];
static uint64_t safe_point(void) {          // every class below this number is done
    uint64_t nx = atomic_load(&g_next); if (nx > num_classes) nx = num_classes;
    uint64_t m = first_class + nx;
    for (int i = 0; i < nthreads; i++) { const uint64_t c = atomic_load(&g_cur[i]); if (c < m) m = c; }
    return m;
}
static void save_state(uint64_t next) {
    char tmp[1100]; snprintf(tmp, sizeof tmp, "%s.tmp", rfile);
    FILE *f = fopen(tmp, "w");
    if (!f) { fprintf(stderr, "could not write %s\n", tmp); return; }
    fprintf(f, "%s\nnext %llu\n", rparams, (unsigned long long)next);
    if (fclose(f) || rename(tmp, rfile)) fprintf(stderr, "could not write %s\n", rfile);
}
static double eff_min = 0, eff_ref = 1;     // -e: second digits whose classes are smaller than this are passed over
static int quiet = 0;
static unsigned long long status_every = 100;
static double now(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + ts.tv_nsec * 1e-9; }

static void do_class(ctx_t *X, uint64_t seq) {
    const uint64_t c = seq % ncls, c3 = c % (uint64_t)pow3[jj], c2 = c / (uint64_t)pow3[jj];
    const f3v v2 = unpack3(c2, J), v3 = unpack3(c3, jj);
    int ta[J + 1], tb[J + 1], ta9[J + 1], tb9[J + 1];
    for (int s = 1; s <= J; s++) {
        ta[s] = dig(SA.d1, s - 1) + 3 * dig(v2, s - 1) + 9 * dig(v3, s - 1); tb[s] = mod27(Tneg - ta[s]);
        ta9[s] = ta[s] % 9; tb9[s] = tb[s] % 9;
    }
    double t1 = now(); uint64_t na = 0, nbk = 0, sol0 = X->nsol, false0 = X->nfalse;
    if (X->cur_c2 != c2) {
        build_p9(X, &SA, ta9); build_p9(X, &SB, tb9); X->cur_c2 = c2;
        const double a = (double)X->n9[0], b = (double)X->n9[1];
        X->skip = a + b > 0 ? a * b / (a + b) < eff_min * eff_ref : 1;
    }
    if (X->skip) { atomic_fetch_add(&g_skip, 1); return; }
    X->npass = X->npass0;
    for (;;) {
        int redo = 0; na = nbk = 0;
        for (X->pass = 0; X->pass < X->npass; X->pass++) {
            X->overflow = 0; X->nhit = 0;
            run_side(X, &SA, ta, 0);
            if (!X->overflow) run_side(X, &SB, tb, 1);
            if (X->overflow) { redo = 1; break; }
            for (uint32_t k = 0; k < X->nbk; k++) nbk += X->bcnt[1][k];
            join(X); na += X->cnt;
            if (X->nhit) {
                X->nfound[0] = X->nfound[1] = 0;
                run_side(X, &SA, ta, 2); run_side(X, &SB, tb, 3);
                for (int i = 0; i < X->nfound[0]; i++) for (int j = 0; j < X->nfound[1]; j++)
                    if (X->fh[0][i] == X->fh[1][j]) report(X, X->fs[0][i], X->fs[1][j]);
            }
        }
        if (!redo) break;
        X->npass *= 2; X->nsol = sol0; X->nfalse = false0;
        if (atomic_fetch_add(&g_redo, 1) < 5) {
            pthread_mutex_lock(&outmx);
            fprintf(stderr, "class %llu is larger than the memory per thread; again in %u passes (more memory with -m is faster)\n", (unsigned long long)seq, X->npass);
            pthread_mutex_unlock(&outmx);
        }
    }
    atomic_fetch_add(&g_a, na); atomic_fetch_add(&g_b, nbk); atomic_fetch_add(&g_false, X->nfalse - false0);
    unsigned long long done = atomic_fetch_add(&g_done, 1) + 1;
    if (quiet && X->nsol == sol0 && done % status_every == 0) {
        pthread_mutex_lock(&outmx);
        printf("... %llu classes done, %.0fs, %.2f classes/s, solutions so far %llu\n", done, now() - t0, done / (now() - t0), (unsigned long long)atomic_load(&g_sol));
        fflush(stdout);
        pthread_mutex_unlock(&outmx);
    }
    if (!quiet || X->nsol > sol0) {
        pthread_mutex_lock(&outmx);
        printf("class %llu: a %llu, b %llu, solutions %llu, %.2fs  [done %llu, %.0fs, solutions so far %llu]\n",
               (unsigned long long)seq, (unsigned long long)na, (unsigned long long)nbk,
               (unsigned long long)(X->nsol - sol0), now() - t1, done, now() - t0, (unsigned long long)atomic_load(&g_sol));
        fflush(stdout);
        pthread_mutex_unlock(&outmx);
    }
}

static void *worker(void *arg) {
    ctx_t *X = aligned_alloc(64, (sizeof *X + 63) / 64 * 64);
    memset(X, 0, sizeof *X);
    X->tid = (int)(intptr_t)arg; X->cur_c2 = UINT64_MAX;
    // buckets of about 16000 hashes; room for 1.8 times the average class, or what -m allows
    const double ea = SA.expect * (use_psd ? SA.keep : 1), eb = SB.expect * (use_psd ? SB.keep : 1);
    double expect = ea > eb ? ea : eb, want = (expect > 1e6 ? 1.8 : 4.0) * expect + 4096, have = mem_gb > 0 ? mem_gb * 1e9 / 16 : want;
    X->npass0 = 1; while (want / X->npass0 > have) X->npass0 *= 2;
    if (have > want) have = want;
    X->pb = 0; while (X->pb < PBMAX && have / (double)(1u << X->pb) > BKT) X->pb++;
    X->nbk = 1u << X->pb;
    double per = have / X->nbk; X->bcap = ((uint64_t)(per + 8 * sqrt(per) + 64) + 7) / 8 * 8;
    uint64_t jts = 16; while (jts < 4 * X->bcap) jts *= 2;
    for (int sd = 0; sd < 2; sd++) {
        size_t bytes = ((size_t)X->nbk * X->bcap * 8 + ((size_t)1 << 21) - 1) >> 21 << 21;
        X->buf[sd] = aligned_alloc((size_t)1 << 21, bytes); X->bcnt[sd] = calloc(X->nbk, 4);
#if defined(__linux__) && defined(MADV_HUGEPAGE)
        if (X->buf[sd]) madvise(X->buf[sd], bytes, MADV_HUGEPAGE);
#endif
    }
    X->wc = aligned_alloc(64, (size_t)X->nbk * 64); X->jt = aligned_alloc(64, jts * 4);
    if (!X->buf[0] || !X->buf[1] || !X->wc || !X->jt) { fprintf(stderr, "not enough memory for a thread (%.2f GB)\n", X->nbk * X->bcap * 16e-9); exit(1); }
    if (X->tid == 0) {
        pthread_mutex_lock(&outmx);
        printf(" each thread: %u buckets of %llu hashes for each side, %.2f GB%s\n", X->nbk, (unsigned long long)X->bcap, X->nbk * X->bcap * 16e-9, X->npass0 > 1 ? ", several passes per class" : "");
        fflush(stdout); pthread_mutex_unlock(&outmx);
    }
    int mx = 1; uint64_t ml = 1;
    for (int sd = 0; sd < 2; sd++) {
        const side_t *S = sd ? &SB : &SA;
        for (int c = 0; c < 3; c++) if (S->narr2[c] > mx) mx = S->narr2[c];
        for (int r = 0; r < 9; r++) if (S->narr3[r] > mx) mx = S->narr3[r];
        if (S->plan2.pl > ml) ml = S->plan2.pl;
        if (S->plan3.pl > ml) ml = S->plan3.pl;
    }
    for (int g = 0; g < 9; g++) X->tab[g] = malloc((size_t)mx * 8);
    X->hbits = 4; while (((uint64_t)1 << X->hbits) < 2 * ml) X->hbits++;
    X->hhead = calloc((size_t)1 << X->hbits, 8); X->hgen = 0;
    X->hnext = malloc(ml * 4); X->hkey = malloc(ml * 8); X->ntab = malloc((size_t)mx * 8);

    for (;;) {
        if (g_stop || now() - t0 > tlimit) break;
        if (stop_after && atomic_load(&g_sol) >= stop_after) break;
        uint64_t i = atomic_fetch_add(&g_next, 1);
        if (i >= num_classes) break;
        atomic_store(&g_cur[X->tid], first_class + i);
        do_class(X, first_class + i);
    }
    atomic_store(&g_cur[X->tid], UINT64_MAX);
    atomic_fetch_sub(&g_alive, 1);
    return NULL;
}

// The patterns modulo 3 of the chosen class can be kept in a file (-P): listing them takes a minute for n = 52.
// The file starts with n, the border, the values of a and the class, so that it is used only for the same search.
static void pattern_header(uint64_t *h, long long d) {
    memset(h, 0, 40 * 8);
    h[0] = 0x5349455645330001ULL; h[1] = N; h[2] = (uint64_t)(int64_t)U; h[3] = (uint64_t)(int64_t)R; h[4] = (uint64_t)d;
    for (int i = 0; i < NP; i++) h[8 + i] = (uint64_t)(int64_t)SA.vals[i];
}
static void save_patterns(const char *name, long long d) {
    uint64_t h[40]; pattern_header(h, d); h[5] = SA.npat; h[6] = SB.npat;
    FILE *f = fopen(name, "wb");
    if (!f || fwrite(h, 8, 40, f) != 40 || fwrite(SA.pat, 8, SA.npat, f) != SA.npat || fwrite(SB.pat, 8, SB.npat, f) != SB.npat) fprintf(stderr, "could not write %s\n", name);
    if (f) fclose(f);
}
static long long load_patterns(const char *name) {     // the class modulo 3 of the file, or -1
    uint64_t h[40], g[40];
    FILE *f = fopen(name, "rb"); if (!f) return -1;
    if (fread(g, 8, 40, f) != 40) { fclose(f); return -1; }
    pattern_header(h, (long long)g[4]); h[5] = g[5]; h[6] = g[6];
    if (memcmp(h, g, sizeof h) || g[4] >= (uint64_t)pow3[J]) { fclose(f); fprintf(stderr, "%s is for another search; it is not used\n", name); return -1; }
    SA.npat = g[5]; SB.npat = g[6]; SA.pat = malloc((SA.npat + 1) * 8); SB.pat = malloc((SB.npat + 1) * 8);
    const int ok = fread(SA.pat, 8, SA.npat, f) == SA.npat && fread(SB.pat, 8, SB.npat, f) == SB.npat;
    fclose(f);
    if (!ok) { fprintf(stderr, "%s is cut short; it is not used\n", name); return -1; }
    return (long long)g[4];
}

// the part of the arrangements that passes the spectral test, from 20000 random ones (only to choose the memory)
static double keep_estimate(const side_t *S) {
    double co[Q], si[Q]; const double lim = (double)N * ((double)N * N - 1) / 3;
    for (int t = 0; t < Q; t++) { co[t] = cos(2 * acos(-1.0) * t / Q); si[t] = sin(2 * acos(-1.0) * t / Q); }
    uint64_t st = mix(0x5EC7ULL + (uint64_t)S->isb); int pass = 0, x[Q]; const int R = 20000;
    x[0] = S->x0;
    for (int r = 0; r < R; r++) {
        for (int i = 0; i < NP; i++) x[i + 1] = S->vals[i];
        for (int k = NP; k > 1; k--) { st = mix(st); const int j = 1 + (int)(st % (uint64_t)k), t = x[k]; x[k] = x[j]; x[j] = t; }
        int ok = 1;
        for (int k = 1; k <= H && ok; k++) {
            double re = 0, im = 0;
            for (int t = 0; t < Q; t++) { re += x[t] * co[(k * t) % Q]; im += x[t] * si[(k * t) % Q]; }
            ok = re * re + im * im <= lim;
        }
        pass += ok;
    }
    return (pass + 1.0) / R;
}

static void print_side(const char *name, const side_t *S) {
    printf(" %s: %d", name, S->x0);
    for (int i = 0; i < NP; i += 2) printf(" +-%d", abs(S->vals[i]));
    printf("\n    groups modulo 9:");
    for (int r = 0; r < 9; r++) if (S->m9[r]) printf(" %d", S->m9[r]);
    printf("; pairs modulo 27: %d; orders of the second digits %.0f, of the third digits %.0f\n", S->npair, S->A2, S->A3);
}

int main(int argc, char **argv) {
    const char *border = NULL, *avals = NULL, *pfile = NULL; long long dgiven = -1, id9 = -1; int ngiven = 0, loaded = 0; uint64_t c29 = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-q")) { quiet = 1; continue; }
        if (i + 1 >= argc) break;
        if (!strcmp(argv[i], "-t")) nthreads = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-m")) mem_gb = atof(argv[++i]);
        else if (!strcmp(argv[i], "-s")) seed = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-c")) first_class = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-n")) { num_classes = strtoull(argv[++i], NULL, 10); ngiven = 1; }
        else if (!strcmp(argv[i], "-T")) tlimit = atof(argv[++i]);
        else if (!strcmp(argv[i], "-B")) border = argv[++i];
        else if (!strcmp(argv[i], "-A")) avals = argv[++i];
        else if (!strcmp(argv[i], "-d")) dgiven = atoll(argv[++i]);
        else if (!strcmp(argv[i], "-9")) id9 = atoll(argv[++i]);
        else if (!strcmp(argv[i], "-j")) jj = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-p")) use_psd = atoi(argv[++i]) != 0;
        else if (!strcmp(argv[i], "-P")) pfile = argv[++i];
        else if (!strcmp(argv[i], "-e")) eff_min = atof(argv[++i]);
        else if (!strcmp(argv[i], "-R")) rfile = argv[++i];
        else if (!strcmp(argv[i], "-x")) stop_after = strtoull(argv[++i], NULL, 10);
    }
    if (nthreads < 1 || nthreads > 1024) { fprintf(stderr, "-t: 1 to 1024 threads\n"); return 1; }
    if (jj > J) { fprintf(stderr, "-j: 0 to %d\n", J); return 1; }
    setup_tables();
    if (avals) given_split(border, avals); else make_split(seed);
    hT = 0; for (int s = 0; s < LK; s++) hT += (uint64_t)(int64_t)Tneg * hc[s];
    t0 = now();
    setup_side(&SA); setup_side(&SB);
    { int ma = abs(SA.x0), mb = abs(SB.x0); for (int i = 0; i < NP; i++) { ma += abs(SA.vals[i]); mb += abs(SB.vals[i]); } setup_spec(ma > mb ? ma : mb); }
    printf("n=%d q=%d border u=%d r=%d", N, Q, U, R);
    if (!avals) printf(" (seed %llu)", (unsigned long long)seed);
    printf("\n"); print_side("a", &SA); print_side("b", &SB); fflush(stdout);
    if (id9 >= 0) {                                 // a class of sieve.c: digit s-1 in base 9 is P_a(s) mod 9
        uint64_t c = (uint64_t)id9, d = 0, c2 = 0;
        for (int s = 0; s < J; s++) { d += (c % 9 % 3) * (uint64_t)pow3[s]; c2 += (c % 9 / 3) * (uint64_t)pow3[s]; c /= 9; }
        dgiven = (long long)d; c29 = c2;
    }
    if (dgiven >= pow3[J]) { fprintf(stderr, "-d: below %d\n", pow3[J]); return 1; }
    if (pfile) {                                    // the patterns of an earlier run with the same split
        long long d = load_patterns(pfile);
        if (d >= 0 && (dgiven < 0 || dgiven == d)) { dgiven = d; loaded = 1; printf(" patterns modulo 3 read from %s\n", pfile); }
    }
    if (dgiven < 0) {                               // count every class modulo 3 and take the best one
        enum_patterns(&SA, 0, nthreads); enum_patterns(&SB, 0, nthreads);
        double best = -1, sa = 0, sb = 0;
        for (int d = 0; d < pow3[J]; d++) {
            const f3v va = unpack3((uint64_t)d, J); f3v vb = 0;
            for (int s = 0; s < J; s++) vb |= (f3v)mod3(Tneg - dig(va, s)) << (4 * s);
            const double a = SA.cnt[d] * SA.A2 * SA.A3 * ldexp(1.0, SA.npair), b = SB.cnt[index3(vb)] * SB.A2 * SB.A3 * ldexp(1.0, SB.npair);
            sa += a; sb += b;
            const double e = a + b > 0 ? a * b / (a + b) : 0;
            if (e > best) { best = e; dgiven = d; }
        }
        const double avg = (sa / pow3[J]) * (sb / pow3[J]) / (sa / pow3[J] + sb / pow3[J]);
        printf(" classes modulo 3 counted in %.1fs; the best is -d %lld: %.2f times the average number of pairs (a, b) per arrangement\n", now() - t0, dgiven, best / avg);
        fflush(stdout);
    }
    SA.d1 = unpack3((uint64_t)dgiven, J); SB.d1 = 0;
    for (int s = 0; s < J; s++) SB.d1 |= (f3v)mod3(Tneg - dig(SA.d1, s)) << (4 * s);
    if (!loaded) {
        enum_patterns(&SA, 1, nthreads); enum_patterns(&SB, 1, nthreads);
        if (pfile) save_patterns(pfile, dgiven);
    }
    double big = 0;                                 // what a class modulo 9 has to store, for the larger side
    for (int sd = 0; sd < 2; sd++) {
        side_t *S = sd ? &SB : &SA;
        double tot = 0; for (int d = 0; !loaded && d < pow3[J]; d++) tot += S->cnt[d];
        const double all = tot * S->A2 * S->A3 * ldexp(1.0, S->npair), fac = exp(lgamma(NP + 1.0));
        if (!loaded && fabs(all / fac - 1) > 1e-9) { fprintf(stderr, "the patterns do not add up to %d! arrangements\n", NP); return 2; }
        S->keep = keep_estimate(S);
        S->expect = (double)S->npat * S->A2 * S->A3 * ldexp(1.0, S->npair) / pow3[J] / 2;
        if (S->expect * (use_psd ? S->keep : 1) > big) big = S->expect * (use_psd ? S->keep : 1);
    }
    if (jj < 0) {                                   // the largest classes that fit in 1 GB per thread (or in -m)
        const double room = (mem_gb > 0 ? mem_gb : 1.0) * 1e9 / (16 * 1.8);
        jj = 0; while (jj < J && big / pow3[jj] > room) jj++;
    }
    jmask = Jmask = 0;
    for (int s = 0; s < J; s++) { Jmask |= (f3v)15 << (4 * s); if (s < jj) jmask |= (f3v)15 << (4 * s); }
    ncls = (uint64_t)pow3[J] * (uint64_t)pow3[jj];
    SA.expect /= pow3[jj]; SB.expect /= pow3[jj];
    if (id9 >= 0) { first_class = c29 * (uint64_t)pow3[jj]; if (!ngiven) num_classes = (uint64_t)pow3[jj]; }
    { const double a = (double)SA.npat * SA.A2 / pow3[J], b = (double)SB.npat * SB.A2 / pow3[J]; eff_ref = a + b > 0 ? a * b / (a + b) : 1; }
    if (rfile) {                                    // continue where the file says, if it is for this search
        int o = snprintf(rparams, sizeof rparams, "sieve3 n=%d u=%d r=%d a=", N, U, R);
        for (int i = 0; i < NP; i += 2) o += snprintf(rparams + o, sizeof rparams - (size_t)o, "%d%s", abs(SA.vals[i]), i + 2 < NP ? "," : "");
        snprintf(rparams + o, sizeof rparams - (size_t)o, " d=%lld j=%d", dgiven, jj);
        if (!ngiven) num_classes = ncls > first_class ? ncls - first_class : 1;
        FILE *f = fopen(rfile, "r");
        if (f) {
            char line[768]; unsigned long long nx = 0;
            if (!fgets(line, sizeof line, f)) line[0] = 0;
            line[strcspn(line, "\n")] = 0;
            const int ok = !strcmp(line, rparams) && fscanf(f, "next %llu", &nx) == 1;
            fclose(f);
            if (!ok) { fprintf(stderr, "%s is for another search (or damaged):\n  %s\nthis search is\n  %s\n", rfile, line, rparams); return 1; }
            if (nx >= first_class + num_classes) { printf(" %s: the classes %llu to %llu are all done\n", rfile, (unsigned long long)first_class, (unsigned long long)(first_class + num_classes - 1)); return 0; }
            if (nx > first_class) { num_classes -= nx - first_class; first_class = nx; printf(" continuing at class %llu (%s)\n", nx, rfile); }
        }
    }
    printf(" class modulo 3: -d %lld; patterns modulo 3 in it: a %llu, b %llu (average %.0f, %.0f)\n", dgiven,
           (unsigned long long)SA.npat, (unsigned long long)SB.npat,
           exp(lgamma(NP + 1.0)) / (SA.A2 * SA.A3 * ldexp(1.0, SA.npair)) / pow3[J], exp(lgamma(NP + 1.0)) / (SB.A2 * SB.A3 * ldexp(1.0, SB.npair)) / pow3[J]);
    printf(" classes in it: 3^%d = %llu; arrangements per class: a %.3g, b %.3g", J + jj, (unsigned long long)ncls, SA.expect, SB.expect);
    if (use_psd) printf("; about %.2g%% and %.2g%% pass the spectral test (the counts below are those that pass)", 100 * SA.keep, 100 * SB.keep);
    printf("\n");
    printf(" threads=%d, classes %llu to %llu, set-up %.1fs\n",
           nthreads, (unsigned long long)first_class, (unsigned long long)(first_class + num_classes - 1), now() - t0);
    fflush(stdout);
    t0 = now();
    { struct sigaction sa; memset(&sa, 0, sizeof sa); sa.sa_handler = on_signal; sigaction(SIGTERM, &sa, NULL); sigaction(SIGINT, &sa, NULL); sigaction(SIGHUP, &sa, NULL); }
    pthread_t th[1024];
    for (int i = 0; i < nthreads; i++) atomic_store(&g_cur[i], first_class);
    atomic_store(&g_alive, nthreads);
    for (intptr_t i = 0; i < nthreads; i++) pthread_create(&th[i], NULL, worker, (void *)i);
    for (double last = now(); atomic_load(&g_alive) > 0;) {
        struct timespec ts = {0, 200000000}; nanosleep(&ts, NULL);
        if (rfile && now() - last >= CKPT_SEC) { save_state(safe_point()); last = now(); }
    }
    for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);
    unsigned long long done = atomic_load(&g_done), started = atomic_load(&g_next);
    if (started > num_classes) started = num_classes;
    if (rfile) save_state(first_class + started);
    printf("finished: %llu classes (numbers %llu to %llu) in %.0fs; arrangements a %llu, b %llu; hash hits that were not solutions %llu; SOLUTIONS %llu\n",
           done, (unsigned long long)first_class, (unsigned long long)(first_class + started - 1), now() - t0,
           (unsigned long long)atomic_load(&g_a), (unsigned long long)atomic_load(&g_b),
           (unsigned long long)atomic_load(&g_false), (unsigned long long)atomic_load(&g_sol));
#ifdef CHECK
    printf("arrangements tested against the definition: %llu; dropped by the spectral test and confirmed to exceed the bound: %llu\n",
           (unsigned long long)atomic_load(&g_checked), (unsigned long long)atomic_load(&g_dropped));
#endif
    if (atomic_load(&g_skip)) printf("classes passed over because their second digits give small classes (-e): %llu\n", (unsigned long long)atomic_load(&g_skip));
    if (atomic_load(&g_redo)) printf("classes that did not fit in the memory and were done again in more passes: %llu\n", (unsigned long long)atomic_load(&g_redo));
    const int found = stop_after && atomic_load(&g_sol) >= stop_after;
    if (found) printf("stopped after %llu solutions (-x)\n", (unsigned long long)atomic_load(&g_sol));
    else if (g_stop) printf("stopped by a signal\n");
    if (started < num_classes) {
        printf("to continue: -d %lld -c %llu", dgiven, (unsigned long long)(first_class + started));
        if (rfile) printf(" (kept in %s)", rfile);
        printf("\n");
    }
    fflush(stdout);
    return started < num_classes && !found ? 10 : 0;       // 10: stopped before the end of the classes asked for
}
