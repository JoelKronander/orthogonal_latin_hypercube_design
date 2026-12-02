// verify_pow2_exact.c -- Full exact 64-bit integer verification of the three new n - 4 designs:
//   OLH(128, 124)   (m = 7,  aperiodic triple T(7))
//   OLH(1024, 1020) (m = 10, cyclic mod-5 triple T_5(10))
//   OLH(2048, 2044) (m = 11, aperiodic triple T(11))
//
// For each design, builds the complete n x k integer matrix X and verifies:
//   1. Every column j = 0..k-1 is an exact permutation of {-(n-1), -(n-3), ..., n-1}.
//   2. X^T X == S * I_k exactly in 64-bit integer arithmetic, where S = n*(n^2 - 1)/3.
//   3. All n*(n-1)/2 pairwise squared row distances ||X[i] - X[j]||^2 equal {2kS/n, 2S}
//      (exact attainment of the Theorem 5 maximin bound).
//
// Compile: cc -O3 -march=native -Wall -Wextra -o verify_pow2_exact verify_pow2_exact.c -lpthread
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

typedef struct { int e; int64_t v; } term_t;

typedef struct {
    const char *name;
    int m;
    int prim;
    int kap[4];
    int step; // 1 for aperiodic, q/d for cyclic mod d
    int n1, n2, n3;
    term_t x1[16], x2[16], x3[16];
} spec_t;

static void build_powers(int r, int prim, int *pw) {
    int q = (1 << r) - 1;
    pw[0] = 1;
    for (int i = 1; i < q; i++) {
        int v = pw[i - 1] << 1;
        pw[i] = (v >> r) ? (v ^ prim) : v;
    }
}

static inline int parity(int x) { return __builtin_parity((unsigned)x); }

// Row c (0..3), block b (0..3) of three(x1, x2, x3):
//   [[x1, x2, x3, 0], [-x2*, x1*, 0, x3], [-x3*, 0, x1*, -x2], [0, -x3*, x2*, x1]]
static int get_block(const spec_t *sp, int c, int b, term_t *out) {
    const term_t *src = NULL;
    int ns = 0, conj = 0, neg = 0;
    if (c == 0) {
        if (b == 0) { src = sp->x1; ns = sp->n1; }
        else if (b == 1) { src = sp->x2; ns = sp->n2; }
        else if (b == 2) { src = sp->x3; ns = sp->n3; }
    } else if (c == 1) {
        if (b == 0) { src = sp->x2; ns = sp->n2; conj = 1; neg = 1; }
        else if (b == 1) { src = sp->x1; ns = sp->n1; conj = 1; }
        else if (b == 3) { src = sp->x3; ns = sp->n3; }
    } else if (c == 2) {
        if (b == 0) { src = sp->x3; ns = sp->n3; conj = 1; neg = 1; }
        else if (b == 2) { src = sp->x1; ns = sp->n1; conj = 1; }
        else if (b == 3) { src = sp->x2; ns = sp->n2; neg = 1; }
    } else if (c == 3) {
        if (b == 1) { src = sp->x3; ns = sp->n3; conj = 1; neg = 1; }
        else if (b == 2) { src = sp->x2; ns = sp->n2; conj = 1; }
        else if (b == 3) { src = sp->x1; ns = sp->n1; }
    }
    int q = (1 << (sp->m - 2)) - 1;
    for (int i = 0; i < ns; i++) {
        int e = (src[i].e * sp->step) % q;
        if (conj) e = -e;
        e %= q;
        if (e < 0) e += q;
        out[i].e = e;
        out[i].v = neg ? -src[i].v : src[i].v;
    }
    return ns;
}

typedef struct {
    int tid, nthreads, n, k;
    const int32_t *X;
    const int32_t *XT;
    int64_t expected_S;
    int orth_ok;
    int64_t d1, d2;
    int n_distinct;
    int64_t c1, c2;
} task_t;

static void *verify_worker(void *arg) {
    task_t *t = (task_t *)arg;
    int n = t->n, k = t->k;
    t->orth_ok = 1;
    for (int j1 = t->tid; j1 < k && t->orth_ok; j1 += t->nthreads) {
        const int32_t *c1 = t->XT + (size_t)j1 * n;
        int64_t diag = 0;
        for (int i = 0; i < n; i++) diag += (int64_t)c1[i] * c1[i];
        if (diag != t->expected_S) { t->orth_ok = 0; break; }
        for (int j2 = j1 + 1; j2 < k; j2++) {
            const int32_t *c2 = t->XT + (size_t)j2 * n;
            int64_t dot = 0;
            for (int i = 0; i < n; i++) dot += (int64_t)c1[i] * c2[i];
            if (dot != 0) { t->orth_ok = 0; break; }
        }
    }
    t->d1 = -1; t->d2 = -1; t->n_distinct = 0; t->c1 = 0; t->c2 = 0;
    for (int i1 = t->tid; i1 < n; i1 += t->nthreads) {
        const int32_t *r1 = t->X + (size_t)i1 * k;
        for (int i2 = i1 + 1; i2 < n; i2++) {
            const int32_t *r2 = t->X + (size_t)i2 * k;
            int64_t dist = 0;
            for (int j = 0; j < k; j++) {
                int64_t diff = (int64_t)r1[j] - (int64_t)r2[j];
                dist += diff * diff;
            }
            if (dist == t->d1) t->c1++;
            else if (dist == t->d2) t->c2++;
            else if (t->d1 < 0) { t->d1 = dist; t->c1 = 1; t->n_distinct = 1; }
            else if (t->d2 < 0) { t->d2 = dist; t->c2 = 1; t->n_distinct = 2; }
            else { t->n_distinct = 3; }
        }
    }
    return NULL;
}

static int verify_spec(const spec_t *sp, int nthreads) {
    int m = sp->m, r = m - 2, n = 1 << m, q = (1 << r) - 1, k = 4 * q;
    int *pw = malloc(sizeof(int) * (size_t)q);
    build_powers(r, sp->prim, pw);

    int32_t *X = calloc((size_t)n * (size_t)k, sizeof(int32_t));
    int32_t *XT = calloc((size_t)k * (size_t)n, sizeof(int32_t));

    term_t blk[4][4][16];
    int nblk[4][4];
    for (int c = 0; c < 4; c++)
        for (int b = 0; b < 4; b++)
            nblk[c][b] = get_block(sp, c, b, blk[c][b]);

    int latin_ok = 1;
    uint8_t *seen = malloc((size_t)n);
    for (int c = 0; c < 4; c++) {
        for (int t = 0; t < q; t++) {
            int col = c * q + t;
            int32_t *colp = XT + (size_t)col * (size_t)n;
            int fs[32]; int64_t vs[32]; int nt = 0;
            for (int b = 0; b < 4; b++) {
                for (int u = 0; u < nblk[c][b]; u++) {
                    int idx = (t + blk[c][b][u].e + sp->kap[b]) % q;
                    fs[nt] = (b << r) | pw[idx];
                    vs[nt] = blk[c][b][u].v;
                    nt++;
                }
            }
            memset(seen, 0, (size_t)n);
            for (int x = 0; x < n; x++) {
                int64_t val = 0;
                for (int u = 0; u < nt; u++)
                    val += parity(x & fs[u]) ? -vs[u] : vs[u];
                colp[x] = (int32_t)val;
                X[(size_t)x * (size_t)k + (size_t)col] = (int32_t)val;
                int64_t idx_lev = (val + (n - 1)) / 2;
                if (((val + n - 1) & 1) != 0 || idx_lev < 0 || idx_lev >= n || seen[idx_lev]) {
                    latin_ok = 0;
                } else {
                    seen[idx_lev] = 1;
                }
            }
        }
    }
    free(seen); free(pw);

    int64_t S = (int64_t)n * ((int64_t)n * n - 1) / 3;
    if (nthreads < 1) nthreads = 1;
    if (nthreads > 32) nthreads = 32;
    pthread_t th[32]; task_t ts[32];
    for (int i = 0; i < nthreads; i++) {
        ts[i] = (task_t){
            .tid = i, .nthreads = nthreads, .n = n, .k = k,
            .X = X, .XT = XT, .expected_S = S
        };
        pthread_create(&th[i], NULL, verify_worker, &ts[i]);
    }
    int orth_ok = 1;
    int64_t dset[16], dcnt[16];
    int nd = 0;
    for (int i = 0; i < nthreads; i++) {
        pthread_join(th[i], NULL);
        if (!ts[i].orth_ok) orth_ok = 0;
        if (ts[i].n_distinct > 2) nd = 99;
        int64_t ds[2] = {ts[i].d1, ts[i].d2};
        int64_t cs[2] = {ts[i].c1, ts[i].c2};
        for (int u = 0; u < 2; u++) {
            if (ds[u] < 0) continue;
            int found = 0;
            for (int w = 0; w < nd && w < 16; w++) {
                if (dset[w] == ds[u]) { dcnt[w] += cs[u]; found = 1; break; }
            }
            if (!found && nd < 16) { dset[nd] = ds[u]; dcnt[nd] = cs[u]; nd++; }
        }
    }
    if (nd == 2 && dset[0] > dset[1]) {
        int64_t tmp = dset[0]; dset[0] = dset[1]; dset[1] = tmp;
        tmp = dcnt[0]; dcnt[0] = dcnt[1]; dcnt[1] = tmp;
    }
    int64_t bound1 = (2 * (int64_t)k * S) / n;
    int64_t bound2 = 2 * S;
    int maximin_ok = (nd == 2 && dset[0] == bound1 && dset[1] == bound2);
    printf("EXACT FULL VERIFY [%s]: OLH(%d, %d)\n", sp->name, n, k);
    printf("  Latin (all %d cols exact perm): %s\n", k, latin_ok ? "PASS" : "FAIL");
    printf("  Orthogonal (X^T X == %lld I_%d): %s\n", (long long)S, k, orth_ok ? "PASS" : "FAIL");
    if (nd == 2) {
        printf("  Distances (all %lld pairs): [%lld (x%lld), %lld (x%lld)]\n",
               (long long)n * (n - 1) / 2, (long long)dset[0], (long long)dcnt[0],
               (long long)dset[1], (long long)dcnt[1]);
        printf("  Theorem 5 maximin bound [2kS/n=%lld, 2S=%lld]: %s\n",
               (long long)bound1, (long long)bound2, maximin_ok ? "EXACT ATTAINMENT!" : "MISMATCH");
    } else {
        printf("  Distances: nd=%d (FAIL)\n", nd);
    }
    fflush(stdout);
    free(X); free(XT);
    return latin_ok && orth_ok && maximin_ok;
}

int main(int argc, char **argv) {
    int nthreads = (argc > 1) ? atoi(argv[1]) : 8;
    spec_t s7 = {
        .name = "m=7 aperiodic triple T(7)",
        .m = 7, .prim = 0b100101, .kap = {0, 9, 20, 18}, .step = 1,
        .n1 = 2, .x1 = {{0, 1}, {1, -32}},
        .n2 = 2, .x2 = {{0, 2}, {2, 64}},
        .n3 = 3, .x3 = {{0, 16}, {1, 4}, {2, -8}}
    };
    spec_t s10 = {
        .name = "m=10 cyclic mod-5 triple T_5(10)",
        .m = 10, .prim = 0b100011101, .kap = {0, 87, 177, 89}, .step = 51,
        .n1 = 4, .x1 = {{0, 1}, {1, -32}, {3, 64}, {2, 128}},
        .n2 = 2, .x2 = {{0, 2}, {1, -512}},
        .n3 = 4, .x3 = {{0, 4}, {1, 8}, {3, -16}, {4, 256}}
    };
    spec_t s11 = {
        .name = "m=11 aperiodic triple T(11)",
        .m = 11, .prim = 0b1000010001, .kap = {0, 225, 360, 9}, .step = 1,
        .n1 = 3, .x1 = {{0, 128}, {1, -512}, {2, 1}},
        .n2 = 4, .x2 = {{0, -32}, {2, -2}, {3, -256}, {4, -16}},
        .n3 = 4, .x3 = {{0, -8}, {2, -4}, {3, 1024}, {4, 64}}
    };
    int ok = 1;
    ok &= verify_spec(&s7, nthreads);
    ok &= verify_spec(&s10, nthreads);
    ok &= verify_spec(&s11, nthreads);
    return ok ? 0 : 1;
}
