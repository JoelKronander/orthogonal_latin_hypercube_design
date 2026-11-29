// sieve.c -- search for an orthogonal Latin hypercube with n runs and n - 2 columns of the form
//
//        A      B
//   X = -B^T    A^T          A, B circulant of order q = (n - 2)/2 with first rows a, b,
//        u      r            two border rows (u, r) and (r, -u), constant on each half,
//        r     -u
//
// (Proposition 2 of the paper).  Conditions: a = {-r} and (q-1)/2 pairs +-v, b = {u} and the other pairs,
// u^2 + r^2 = 2(n^2 - 1)/3, and
//        P_a(s) + P_b(s) = -(u^2 + r^2)   for s = 1, ..., h = (q-1)/2,                              (*)
// where P_x(s) = sum_t x[t] x[t+s] is the periodic autocorrelation.  (The sum of the h equations holds by itself.)
//
// Method: meet in the middle, cut into classes modulo 9.
//   A class fixes P_a(s) mod 9 for s = 1..h-1; then (*) fixes P_b(s) mod 9.  There are 9^(h-1) classes and every
//   solution lies in exactly one.  Inside a class the program lists every arrangement of a, stores a 64-bit hash
//   of (P_a(s))_s, lists every arrangement of b and looks up the hash of (-(u^2+r^2) - P_b(s))_s.  A hit is
//   confirmed with exact integers.  One class is searched completely: a class with no hit has no solution.
//   Listing a class costs about one step per member, because the condition modulo 9 is linear:
//     write x[t] = rho[t] + 3 z[t] (mod 9).  Then P_x(s) = P_rho(s) + 3 sum_t z[t] (rho[t+s] + rho[t-s])  (mod 9).
//   So: (1) all patterns rho of residues modulo 3 are listed once and sorted by P_rho mod 3;
//       (2) for a pattern, the second digits z solve linear equations over F_3; the positions with the same
//           residue modulo 3 form three groups, two are looped over and the third is looked up;
//       (3) for a pattern modulo 9, the values with the same residue are permuted in all ways.
//   An arrangement and its mirror image have the same P, so only arrangements with x[1] < x[q-1] are kept.
//
// Build:  cc -O3 -DN=40 -o sieve40 sieve.c -lpthread -lm      (add -march=native on Linux x86)
// Run:    ./sieve40 -t <threads> [-s seed] [-c first class] [-n classes] [-T seconds] [-m GB per thread] [-q]
//         -s chooses the border and which values go to a and to b; -c and -n choose the classes of that split
//         (they are taken in a fixed scrambled order, so "-c 0 -n 1000" and then "-c 1000 -n 1000" never repeat);
//         -T stops taking new classes after that many seconds; -q prints a line only now and then.
// Memory: about 1.7 GB per thread for n = 40 (16 bytes for every arrangement of a class, with a margin), plus
//         0.3 GB shared.  With -m less than that a class is done in several passes, which is slower.
// Output: one line per class, and lines "SOLUTION n=.. u=.. r=.. a=[..] b=[..]", also added to solutions_n<N>.txt.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>
#if defined(__x86_64__) && !defined(NO_STREAM)
#include <emmintrin.h>
#endif
#if defined(__linux__)
#include <sys/mman.h>
#endif

#ifndef N
#define N 40
#endif
#define Q ((N - 2) / 2)
#define H ((Q - 1) / 2)
#define NP (Q - 1)                  // free positions 1..Q-1
#define J (H - 1)                   // lags that define a class
#define MAXM 8
#ifndef PBMAX
#define PBMAX 12                    // at most 2^PBMAX buckets
#endif
#ifndef BKT
#define BKT 24000                   // buckets are not made smaller than this
#endif

static inline uint64_t mix(uint64_t z) {
    z += 0x9E3779B97F4A7C15ULL;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static inline int mod3(int v) { return ((v % 3) + 3) % 3; }
static inline int mod9(int v) { return ((v % 9) + 9) % 9; }

static int pow3[J + 2];
static uint32_t nclass;             // 9^J
static int U, R, Tneg;              // the border and -(u^2 + r^2)
static uint64_t hc[H + 8];          // hash multipliers
static int nb, bu[64], br[64];
static int fact[MAXM + 1];
static uint8_t *perms[MAXM + 1];    // perms[m]: m! rows of length m

typedef struct {
    int isb, x0, vals[NP];
    int n3[3];                      // number of free values with each residue modulo 3
    int narr[3]; uint8_t *arr[3];   // the different orders of the second digits inside each group
    int m9[9], w9[9][NP];           // the free values by residue modulo 9
    uint64_t *pat; uint32_t *start; uint64_t npat;      // patterns modulo 3, sorted by class
} side_t;
static side_t SA, SB;

// ---------- set-up ----------
static void setup_tables(void) {
    pow3[0] = 1; for (int i = 1; i <= J + 1; i++) pow3[i] = pow3[i - 1] * 3;
    nclass = 1; for (int i = 0; i < J; i++) nclass *= 9;
    fact[0] = 1; for (int m = 1; m <= MAXM; m++) fact[m] = fact[m - 1] * m;
    for (int m = 1; m <= MAXM; m++) {
        perms[m] = malloc((size_t)fact[m] * m);
        int p[MAXM]; for (int i = 0; i < m; i++) p[i] = i;
        for (int k = 0; k < fact[m]; k++) {
            for (int i = 0; i < m; i++) perms[m][k * m + i] = (uint8_t)p[i];
            int i = m - 2; while (i >= 0 && p[i] > p[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1; while (p[j] < p[i]) j--;
            int t = p[i]; p[i] = p[j]; p[j] = t;
            for (int a = i + 1, b = m - 1; a < b; a++, b--) { t = p[a]; p[a] = p[b]; p[b] = t; }
        }
    }
    for (int s = 0; s < H + 8; s++) hc[s] = mix(0xC0FFEEULL + 977 * s) | 1;
    int T = 2 * (N * N - 1) / 3;
    if (2 * (N * N - 1) % 3) { fprintf(stderr, "n = %d: 2(n^2-1)/3 is not an integer\n", N); exit(1); }
    for (int d = 2; d * d <= Q; d++) if (Q % d == 0) { fprintf(stderr, "q = %d is not prime\n", Q); exit(1); }
    nb = 0;
    for (int u = 1; u < N; u += 2) for (int r = -(N - 1); r < N; r += 2)
        if (u * u + r * r == T) { bu[nb] = u; br[nb] = r; nb++; }
    if (!nb) { fprintf(stderr, "n = %d: no border, u^2 + r^2 = %d has no solution\n", N, T); exit(1); }
}

// the border and the split of the remaining values, from the seed (same rule as vow.c)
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

static int next_perm(uint8_t *p, int m) {       // next arrangement of a multiset in lexicographic order
    int i = m - 2; while (i >= 0 && p[i] >= p[i + 1]) i--;
    if (i < 0) return 0;
    int j = m - 1; while (p[j] <= p[i]) j--;
    uint8_t t = p[i]; p[i] = p[j]; p[j] = t;
    for (int a = i + 1, b = m - 1; a < b; a++, b--) { t = p[a]; p[a] = p[b]; p[b] = t; }
    return 1;
}

// list all patterns modulo 3 of one side and sort them by the class of P_rho modulo 3
static uint64_t *e_pat; static uint16_t *e_cls; static uint64_t e_n; static int e_rho[Q + H], e_left[3];
static void enum3_rec(int t, uint64_t code) {
    if (t == Q) {
        for (int i = 0; i < H; i++) e_rho[Q + i] = e_rho[i];
        int d = 0;
        for (int s = 1; s <= J; s++) { int p = 0; for (int i = 0; i < Q; i++) p += e_rho[i] * e_rho[i + s]; d += (p % 3) * pow3[s - 1]; }
        e_pat[e_n] = code; e_cls[e_n] = (uint16_t)d; e_n++;
        return;
    }
    for (int c = 0; c < 3; c++) if (e_left[c]) {
        e_left[c]--; e_rho[t] = c;
        enum3_rec(t + 1, code | ((uint64_t)c << (2 * (t - 1))));
        e_left[c]++;
    }
}
static void setup_side(side_t *S) {
    memset(S->n3, 0, sizeof S->n3); memset(S->m9, 0, sizeof S->m9);
    for (int i = 0; i < NP; i++) { S->n3[mod3(S->vals[i])]++; int r = mod9(S->vals[i]); S->w9[r][S->m9[r]++] = S->vals[i]; }
    for (int r = 0; r < 9; r++) if (S->m9[r] > MAXM) { fprintf(stderr, "more than %d values in one class modulo 9\n", MAXM); exit(1); }
    for (int c = 0; c < 3; c++) {                       // orders of the second digits in group c
        uint8_t z[NP]; int m = 0;
        for (int d = 0; d < 3; d++) for (int k = 0; k < S->m9[c + 3 * d]; k++) z[m++] = (uint8_t)d;     // sorted
        int cap = 64, n = 0; S->arr[c] = malloc((size_t)cap * (m ? m : 1));
        do {
            if (n == cap) { cap *= 2; S->arr[c] = realloc(S->arr[c], (size_t)cap * (m ? m : 1)); }
            memcpy(S->arr[c] + (size_t)n * m, z, m); n++;
        } while (m && next_perm(z, m));
        S->narr[c] = n;
    }
    double tot = exp(lgamma(NP + 1.0) - lgamma(S->n3[0] + 1.0) - lgamma(S->n3[1] + 1.0) - lgamma(S->n3[2] + 1.0));
    uint64_t cap = (uint64_t)(tot + 0.5) + 16;
    e_pat = malloc(cap * 8); e_cls = malloc(cap * 2); e_n = 0;
    if (!e_pat || !e_cls) { fprintf(stderr, "not enough memory for the patterns\n"); exit(1); }
    memcpy(e_left, S->n3, sizeof e_left); e_rho[0] = mod3(S->x0);
    enum3_rec(1, 0);
    S->npat = e_n; S->pat = malloc((e_n + 1) * 8); S->start = calloc((size_t)pow3[J] + 2, 4);
    for (uint64_t i = 0; i < e_n; i++) S->start[e_cls[i] + 1]++;
    for (int d = 0; d < pow3[J]; d++) S->start[d + 1] += S->start[d];
    uint32_t *fill = malloc((size_t)pow3[J] * 4); memcpy(fill, S->start, (size_t)pow3[J] * 4);
    for (uint64_t i = 0; i < e_n; i++) S->pat[fill[e_cls[i]]++] = e_pat[i];
    free(fill); free(e_pat); free(e_cls);
}

// ---------- one thread ----------
// The key of an arrangement is K(s) = P_a(s) for a and -(u^2+r^2) - P_b(s) for b, for s = 1..H-1 (the last lag
// follows from the others).  K is built up group by group: a pair of positions is added when the later of its
// two groups is placed, so a leaf costs a few vector operations and not a whole autocorrelation.
#define LK (H - 1)
#define VW (((LK + 7) / 8) * 8)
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
    int32_t z[Q];                               // the values placed so far, 0 elsewhere
    int G, nspecial, gm[9], gpos[9][MAXM], gval[9][MAXM], gsv[9][MAXM], i1, i2;
    uint8_t nbr[9][MAXM][LK][2];
    int32_t *intra[9];                          // intra[g][perm][lag]: the pairs inside group g
    uint8_t *gam[3]; int32_t *head, *next;
    const int *tgt;                             // residues modulo 9 that P must have, tgt[1..J]
    uint64_t nsol, nfalse;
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

// a complete arrangement: its key K, and the order k of the last group g (g < 0: there is no group)
static inline void leaf(ctx_t *X, const int32_t *K, int g, int k) {
    uint64_t w[VW / 2], h = 0;
    memcpy(w, K, sizeof w);
    for (int i = 0; i < VW / 2; i++) h += w[i] * hc[i];
    h = mix(h); if (!h) h = 1;
    if (X->npass > 1 && (uint32_t)h % X->npass != X->pass) return;
    if (X->mode >= 2) {
        for (int j = 0; j < X->nhit; j++) if (X->hh[j] == h) {
            int sd = X->mode - 2;
            if (X->nfound[sd] == X->fcap[sd]) { X->fcap[sd] = X->fcap[sd] * 2 + 16; X->fh[sd] = realloc(X->fh[sd], (size_t)X->fcap[sd] * 8); X->fs[sd] = realloc(X->fs[sd], (size_t)X->fcap[sd] * Q); }
            int8_t *q = X->fs[sd][X->nfound[sd]];
            for (int t = 0; t < Q; t++) q[t] = (int8_t)X->z[t];
            if (g >= 0) { const uint8_t *pt = perms[X->gm[g]] + (size_t)k * X->gm[g]; for (int i = 0; i < X->gm[g]; i++) q[X->gpos[g][i]] = (int8_t)X->gval[g][pt[i]]; }
#ifdef CHECK
            int aa[Q + H]; for (int i = 0; i < Q + H; i++) aa[i] = q[i % Q];
            for (int s = 1; s <= LK; s++) { int p = 0; for (int t = 0; t < Q; t++) p += aa[t] * aa[t + s]; if ((X->sign > 0 ? p : Tneg - p) != K[s - 1] || mod9(p) != X->tgt[s]) { fprintf(stderr, "key check failed\n"); exit(2); } }
            if (aa[1] > aa[Q - 1]) { fprintf(stderr, "mirror check failed\n"); exit(2); }
#endif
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

static void level(ctx_t *X, int g, const int32_t *Kin) {
    const int m = X->gm[g], nf = fact[m];
    const uint8_t *pt = perms[m];
    const int32_t *in = X->intra[g];
    int32_t nb[MAXM][VW] __attribute__((aligned(32)));
    for (int i = 0; i < m; i++) {
        for (int s = 0; s < LK; s++) nb[i][s] = X->z[X->nbr[g][i][s][0]] + X->z[X->nbr[g][i][s][1]];
        for (int s = LK; s < VW; s++) nb[i][s] = 0;
    }
    if (g == X->G - 1) {
        int32_t prod[MAXM][MAXM][VW] __attribute__((aligned(32)));
        for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) { const int v = X->gsv[g][j]; for (int s = 0; s < VW; s++) prod[i][j][s] = v * nb[i][s]; }
        const int chk = (g == X->nspecial - 1), i1 = X->i1, i2 = X->i2;
        for (int k = 0; k < nf; k++, pt += m, in += VW) {
            if (chk) {
                int a1 = i1 >= 0 ? X->gval[g][pt[i1]] : X->z[1], a2 = i2 >= 0 ? X->gval[g][pt[i2]] : X->z[Q - 1];
                if (a1 > a2) continue;
            }
            int32_t K[VW] __attribute__((aligned(32)));
            for (int s = 0; s < VW; s++) K[s] = Kin[s] + in[s];
            for (int i = 0; i < m; i++) { const int32_t *pr = prod[i][pt[i]]; for (int s = 0; s < VW; s++) K[s] += pr[s]; }
            leaf(X, K, g, k);
        }
    } else {
        for (int k = 0; k < nf; k++, pt += m, in += VW) {
            for (int i = 0; i < m; i++) X->z[X->gpos[g][i]] = X->gval[g][pt[i]];
            if (g == X->nspecial - 1 && X->z[1] > X->z[Q - 1]) continue;
            int32_t K[VW] __attribute__((aligned(32)));
            for (int s = 0; s < VW; s++) K[s] = Kin[s] + in[s];
            for (int i = 0; i < m; i++) { const int v = X->gsv[g][pt[i]]; for (int s = 0; s < VW; s++) K[s] += v * nb[i][s]; }
            level(X, g + 1, K);
        }
        for (int i = 0; i < m; i++) X->z[X->gpos[g][i]] = 0;
    }
}

// all arrangements with the residues res[1..NP] modulo 9
static void fill_pattern(ctx_t *X, const int *res) {
    const side_t *S = X->S;
    int gp[9][NP], gc[9], ord[9], no = 0; memset(gc, 0, sizeof gc);
    for (int t = 1; t <= NP; t++) gp[res[t]][gc[res[t]]++] = t;
    for (int t = 1; t < Q; t++) X->z[t] = 0;
    X->G = 0; X->nspecial = 0;
    for (int pass = 0; pass < 2; pass++)                    // the groups that hold position 1 or Q-1 come first
        for (int r = 0; r < 9; r++) {
            int m = gc[r]; if (m == 0) continue;
            if (m == 1) { if (pass == 0) X->z[gp[r][0]] = S->w9[r][0]; continue; }
            int special = 0; for (int i = 0; i < m; i++) if (gp[r][i] == 1 || gp[r][i] == Q - 1) special = 1;
            if (special != (pass == 0)) continue;
            if (special) X->nspecial++;
            ord[no++] = r;
        }
    if (X->nspecial == 0 && X->z[1] > X->z[Q - 1]) return;
    for (int i = X->nspecial + 1; i < no; i++)              // the other groups by size, the largest last
        for (int j = i; j > X->nspecial && gc[ord[j]] < gc[ord[j - 1]]; j--) { int t = ord[j]; ord[j] = ord[j - 1]; ord[j - 1] = t; }
    X->G = no; X->i1 = X->i2 = -1;
    for (int g = 0; g < no; g++) {
        int r = ord[g], m = gc[r]; X->gm[g] = m;
        for (int i = 0; i < m; i++) {
            int p = gp[r][i]; X->gpos[g][i] = p; X->gval[g][i] = S->w9[r][i]; X->gsv[g][i] = X->sign * S->w9[r][i];
            for (int s = 1; s <= LK; s++) { X->nbr[g][i][s - 1][0] = (uint8_t)((p + s) % Q); X->nbr[g][i][s - 1][1] = (uint8_t)((p - s + Q) % Q); }
            if (g == no - 1) { if (p == 1) X->i1 = i; if (p == Q - 1) X->i2 = i; }
        }
        int lag[MAXM][MAXM];
        for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) { int dd = gp[r][j] - gp[r][i]; if (dd > Q - dd) dd = Q - dd; lag[i][j] = dd; }
        const uint8_t *pt = perms[m]; int32_t *in = X->intra[g];
        for (int k = 0; k < fact[m]; k++, pt += m, in += VW) {
            for (int s = 0; s < VW; s++) in[s] = 0;
            for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) if (lag[i][j] <= LK) in[lag[i][j] - 1] += X->sign * S->w9[r][pt[i]] * S->w9[r][pt[j]];
        }
    }
    int32_t K0[VW] __attribute__((aligned(32)));            // the pairs among the fixed and single values
    for (int s = 0; s < VW; s++) K0[s] = 0;
    for (int s = 1; s <= LK; s++) { int p = 0; for (int t = 0; t < Q; t++) p += X->z[t] * X->z[(t + s) % Q]; K0[s - 1] = X->sign > 0 ? p : Tneg - p; }
    if (no == 0) leaf(X, K0, -1, 0); else level(X, 0, K0);
}

// all arrangements of side S whose P(s) is tgt[s] modulo 9 for s = 1..J
static void run_side(ctx_t *X, const side_t *S, const int *tgt, int mode) {
    static const int m3[9] = {0, 1, 2, 0, 1, 2, 0, 1, 2};
    X->S = S; X->mode = mode; X->tgt = tgt; X->sign = S->isb ? -1 : 1;
    if (mode < 2) memset(X->bcnt[mode], 0, (size_t)X->nbk * 4);
    X->z[0] = S->x0;
    int d = 0; for (int s = 1; s <= J; s++) d += (tgt[s] % 3) * pow3[s - 1];
    int z0 = mod9(S->x0) / 3;
    int inner = 0; for (int c = 1; c < 3; c++) if (S->narr[c] > S->narr[inner]) inner = c;
    int o1 = (inner + 1) % 3, o2 = (inner + 2) % 3;
    for (uint32_t ip = S->start[d]; ip < S->start[d + 1] && !X->overflow; ip++) {
        uint64_t code = S->pat[ip];
        int rho[Q], pos[3][NP], cnt[3] = {0, 0, 0}, lam[Q][J], tau[J], res[Q];
        rho[0] = mod3(S->x0);
        for (int t = 1; t <= NP; t++) { rho[t] = (int)((code >> (2 * (t - 1))) & 3); pos[rho[t]][cnt[rho[t]]++] = t; }
        for (int t = 0; t < Q; t++) for (int s = 1; s <= J; s++) lam[t][s - 1] = m3[rho[(t + s) % Q] + rho[(t - s + Q) % Q]];
        for (int s = 1; s <= J; s++) {
            int p = 0; for (int t = 0; t < Q; t++) p += rho[t] * rho[(t + s) % Q];
            int diff = mod9(tgt[s] - p);
            tau[s - 1] = mod3(diff / 3 - z0 * lam[0][s - 1]);
        }
        for (int c = 0; c < 3; c++) {
            int m = S->n3[c];
            for (int k = 0; k < S->narr[c]; k++) {
                const uint8_t *z = S->arr[c] + (size_t)k * m; uint8_t *g = X->gam[c] + (size_t)k * J;
                for (int s = 0; s < J; s++) { int v = 0; for (int i = 0; i < m; i++) v += z[i] * lam[pos[c][i]][s]; g[s] = (uint8_t)(v % 3); }
            }
        }
        memset(X->head, 0xFF, (size_t)pow3[J] * 4);
        for (int k = 0; k < S->narr[inner]; k++) {
            const uint8_t *g = X->gam[inner] + (size_t)k * J; int idx = 0;
            for (int s = 0; s < J; s++) idx += g[s] * pow3[s];
            X->next[k] = X->head[idx]; X->head[idx] = k;
        }
        for (int k1 = 0; k1 < S->narr[o1]; k1++) {
            const uint8_t *g1 = X->gam[o1] + (size_t)k1 * J; int part[J];
            for (int s = 0; s < J; s++) part[s] = tau[s] + 3 - g1[s];
            const uint8_t *z1 = S->arr[o1] + (size_t)k1 * S->n3[o1];
            for (int i = 0; i < S->n3[o1]; i++) res[pos[o1][i]] = o1 + 3 * z1[i];
            for (int k2 = 0; k2 < S->narr[o2]; k2++) {
                const uint8_t *g2 = X->gam[o2] + (size_t)k2 * J; int idx = 0;
                for (int s = 0; s < J; s++) idx += m3[part[s] + 3 - g2[s]] * pow3[s];
                int k3 = X->head[idx]; if (k3 < 0) continue;
                const uint8_t *z2 = S->arr[o2] + (size_t)k2 * S->n3[o2];
                for (int i = 0; i < S->n3[o2]; i++) res[pos[o2][i]] = o2 + 3 * z2[i];
                for (; k3 >= 0; k3 = X->next[k3]) {
                    const uint8_t *z3 = S->arr[inner] + (size_t)k3 * S->n3[inner];
                    for (int i = 0; i < S->n3[inner]; i++) res[pos[inner][i]] = inner + 3 * z3[i];
                    fill_pattern(X, res);
                }
            }
        }
    }
    if (mode < 2) flush_side(X, mode);
}

// ---------- classes ----------
static int nthreads = 1;
static double mem_gb = 0;
static uint64_t seed = 1, first_class = 0, num_classes = 1, class0, stride;
static double tlimit = 1e18, t0;
static atomic_ullong g_next, g_done, g_a, g_b, g_false, g_redo;
static int quiet = 0;
static unsigned long long status_every = 100;
static double now(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + ts.tv_nsec * 1e-9; }

static void do_class(ctx_t *X, uint64_t seq) {
    uint64_t c = (class0 + (seq % nclass) * stride) % nclass, cc = c;
    int ta[J + 1], tb[J + 1];
    for (int s = 1; s <= J; s++) { ta[s] = (int)(cc % 9); cc /= 9; tb[s] = mod9(Tneg - ta[s]); }
    double t1 = now(); uint64_t na = 0, nbk = 0, sol0 = X->nsol, false0 = X->nfalse;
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
        printf("class %llu (id %llu): a %llu, b %llu, solutions %llu, %.1fs  [done %llu, %.0fs, solutions so far %llu]\n",
               (unsigned long long)seq, (unsigned long long)c, (unsigned long long)na, (unsigned long long)nbk,
               (unsigned long long)(X->nsol - sol0), now() - t1, done, now() - t0, (unsigned long long)atomic_load(&g_sol));
        fflush(stdout);
        pthread_mutex_unlock(&outmx);
    }
}

static void *worker(void *arg) {
    ctx_t *X = calloc(1, sizeof *X);
    X->tid = (int)(intptr_t)arg;
    // buckets of about 16000 hashes; room for 1.4 times the average class (the largest classes are about
    // 1.25 times the average for n = 40; small n vary more), or what -m allows
    double expect = exp(lgamma(NP + 1.0)) / nclass / 2, want = (expect > 1e6 ? 1.4 : 4.0) * expect + 4096, have = mem_gb > 0 ? mem_gb * 1e9 / 16 : want;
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
    if (X->tid == 0) { pthread_mutex_lock(&outmx); printf(" each thread: %u buckets of %llu hashes for each side, %.2f GB%s\n", X->nbk, (unsigned long long)X->bcap, X->nbk * X->bcap * 16e-9, X->npass0 > 1 ? ", several passes per class" : ""); fflush(stdout); pthread_mutex_unlock(&outmx); }
    int mx = 1; for (int c = 0; c < 3; c++) { if (SA.narr[c] > mx) mx = SA.narr[c]; if (SB.narr[c] > mx) mx = SB.narr[c]; }
    for (int c = 0; c < 3; c++) X->gam[c] = malloc((size_t)mx * J + 8);
    X->head = malloc((size_t)pow3[J] * 4); X->next = malloc((size_t)mx * 4);
    int mm = 1; for (int r = 0; r < 9; r++) { if (SA.m9[r] > mm) mm = SA.m9[r]; if (SB.m9[r] > mm) mm = SB.m9[r]; }
    for (int g = 0; g < 9; g++) X->intra[g] = aligned_alloc(64, (((size_t)fact[mm] * VW * 4) + 63) / 64 * 64);

    for (;;) {
        if (now() - t0 > tlimit) break;
        uint64_t i = atomic_fetch_add(&g_next, 1);
        if (i >= num_classes) break;
        do_class(X, first_class + i);
    }
    return NULL;
}

int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-q")) { quiet = 1; continue; }
        if (i + 1 >= argc) break;
        if (!strcmp(argv[i], "-t")) nthreads = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-m")) mem_gb = atof(argv[++i]);
        else if (!strcmp(argv[i], "-s")) seed = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-c")) first_class = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-n")) num_classes = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-T")) tlimit = atof(argv[++i]);
    }
    setup_tables(); make_split(seed);
    t0 = now();
    setup_side(&SA); setup_side(&SB);
    class0 = mix(seed ^ 0xC1A55ULL) % nclass;
    stride = 2654435761ULL % nclass; while (stride % 3 == 0) stride++;
    printf("n=%d q=%d seed=%llu border u=%d r=%d\n a: %d", N, Q, (unsigned long long)seed, U, R, SA.x0);
    for (int i = 0; i < NP; i += 2) printf(" +-%d", abs(SA.vals[i]));
    printf("\n b: %d", SB.x0);
    for (int i = 0; i < NP; i += 2) printf(" +-%d", abs(SB.vals[i]));
    printf("\n classes: 9^%d = %u; patterns modulo 3: a %llu, b %llu; about %.3g arrangements of each side per class\n",
           J, nclass, (unsigned long long)SA.npat, (unsigned long long)SB.npat, exp(lgamma(NP + 1.0)) / nclass / 2);
    printf(" threads=%d, classes %llu to %llu, set-up %.1fs\n",
           nthreads, (unsigned long long)first_class, (unsigned long long)(first_class + num_classes - 1), now() - t0);
    fflush(stdout);
    pthread_t th[1024];
    for (intptr_t i = 0; i < nthreads; i++) pthread_create(&th[i], NULL, worker, (void *)i);
    for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);
    unsigned long long done = atomic_load(&g_done), started = atomic_load(&g_next);
    if (started > num_classes) started = num_classes;
    printf("finished: %llu classes (numbers %llu to %llu) in %.0fs; arrangements a %llu, b %llu; hash hits that were not solutions %llu; SOLUTIONS %llu\n",
           done, (unsigned long long)first_class, (unsigned long long)(first_class + started - 1), now() - t0,
           (unsigned long long)atomic_load(&g_a), (unsigned long long)atomic_load(&g_b),
           (unsigned long long)atomic_load(&g_false), (unsigned long long)atomic_load(&g_sol));
    if (atomic_load(&g_redo)) printf("classes that did not fit in the memory and were done again in more passes: %llu\n", (unsigned long long)atomic_load(&g_redo));
    if (done < num_classes) printf("to continue: -s %llu -c %llu\n", (unsigned long long)seed, (unsigned long long)(first_class + started));
    return 0;
}
