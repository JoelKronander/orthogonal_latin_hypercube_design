// find_quads.c -- Log-energy Steepest-Descent Tabu Search for 4-sequence real weighted
// complementary quads (x1, x2, x3, x4) of length L with weights {1, 2, ..., 2^(m-1)}
// and sum_b P_{x_b}(s) = 0 for s = 1..L-1.
//
// Plugging (x1, x2, x3, x4) into the 8x8 pure-circulant orthogonal design M_3 gives
// OLH(2^m, 2^m - 8) attaining the exact Theorem 5 maximin bound.
// Found Q(15) (m = 15, L = 4 -> OLH(32768, 32760)) in < 1 second.
//
// Compile: cc -O3 -march=native -Wall -Wextra -o find_quads find_quads.c -lpthread -lm
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXM 28
#define MAXL 12
#define MAXSLOTS (4 * MAXL)

static int M_BITS = 15;
static int L_LEN = 4;
static int NSLOTS = 16;
static int NTHREADS = 8;
static int MAX_STEPS = 50000;
static int MAX_RESTARTS = 30;
static atomic_int FOUND = 0;
static atomic_llong BEST_L1 = 0x7fffffffffffffffLL;
static pthread_mutex_t PRINT_MTX = PTHREAD_MUTEX_INITIALIZER;

typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(rng_t *r) {
    uint64_t res = rotl(r->s[1] * 5, 7) * 9;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl(r->s[3], 45);
    return res;
}
static void rng_seed(rng_t *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        seed += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
    }
}
static inline int64_t iabs64(int64_t x) { return x < 0 ? -x : x; }

static int32_t LOG_LUT[256];
static void init_log_lut(void) {
    for (int i = 0; i < 256; i++)
        LOG_LUT[i] = (int32_t)llround(65536.0 * log2(1.0 + (double)i / 256.0));
}
static inline int64_t elog(int64_t x) {
    uint64_t u = (uint64_t)(x < 0 ? -x : x);
    if (u == 0) return 0;
    u += 1;
    int msb = 63 - __builtin_clzll(u);
    int frac = (msb >= 8) ? (int)((u >> (msb - 8)) & 255ULL) : (int)((u << (8 - msb)) & 255ULL);
    return ((int64_t)msb << 16) + LOG_LUT[frac];
}

// 2-adic constraint mod 16: 1 in x1, 2 in x2, 4 not in x1.
static inline int valid_block(int64_t w, int b) {
    int64_t aw = iabs64(w);
    if (aw == 1) return b == 0;
    if (aw == 2) return b == 1;
    if (aw == 4) return b != 0;
    return 1;
}

static inline void compute_paf(const int64_t *v, int64_t *paf, int64_t *out_L1, int64_t *out_E) {
    int64_t l1 = 0, e = 0;
    for (int s = 1; s < L_LEN; s++) {
        int64_t acc = 0;
        for (int b = 0; b < 4; b++) {
            const int64_t *vb = v + b * L_LEN;
            for (int t = 0; t + s < L_LEN; t++) acc += vb[t] * vb[t + s];
        }
        paf[s] = acc;
        l1 += iabs64(acc);
        e += elog(acc);
    }
    *out_L1 = l1;
    *out_E = e;
}

static inline int64_t eval_flip(const int64_t *v, const int64_t *paf, const int64_t *epaf, int idx) {
    int b = idx / L_LEN, pos = idx % L_LEN;
    const int64_t *vb = v + b * L_LEN;
    int64_t dv = -2 * vb[pos];
    int64_t dE = 0;
    for (int s = 1; s < L_LEN; s++) {
        int64_t nb = 0;
        if (pos + s < L_LEN) nb += vb[pos + s];
        if (pos - s >= 0)    nb += vb[pos - s];
        if (nb) dE += elog(paf[s] + dv * nb) - epaf[s];
    }
    return dE;
}

static inline int64_t eval_pair(const int64_t *v, const int64_t *paf, const int64_t *epaf,
                                int i, int j, int64_t ni, int64_t nj) {
    int bi = i / L_LEN, pi = i % L_LEN;
    int bj = j / L_LEN, pj = j % L_LEN;
    const int64_t *vbi = v + bi * L_LEN;
    const int64_t *vbj = v + bj * L_LEN;
    int64_t di = ni - v[i], dj = nj - v[j];
    int dist = (bi == bj) ? abs(pi - pj) : -1;
    int64_t didj = di * dj, dE = 0;
    for (int s = 1; s < L_LEN; s++) {
        int64_t nbi = 0, nbj = 0;
        if (pi + s < L_LEN) nbi += vbi[pi + s];
        if (pi - s >= 0)    nbi += vbi[pi - s];
        if (pj + s < L_LEN) nbj += vbj[pj + s];
        if (pj - s >= 0)    nbj += vbj[pj - s];
        int64_t d = di * nbi + dj * nbj;
        if (s == dist) d += didj;
        if (d) dE += elog(paf[s] + d) - epaf[s];
    }
    return dE;
}

typedef struct { int tid; } warg_t;

static void *worker(void *arg) {
    warg_t *wa = (warg_t *)arg;
    rng_t rng;
    rng_seed(&rng, 0x9988776655443322ULL + (uint64_t)wa->tid * 999983ULL +
                   (uint64_t)M_BITS * 17777ULL + (uint64_t)L_LEN * 3337ULL);

    int64_t v[MAXSLOTS], paf[MAXL], epaf[MAXL];
    int tabu_sw[MAXSLOTS][MAXSLOTS], tabu_fl[MAXSLOTS];

    for (int r = 0; r < MAX_RESTARTS && !atomic_load(&FOUND); r++) {
        memset(v, 0, sizeof(int64_t) * (size_t)NSLOTS);
        v[rng_next(&rng) % (uint64_t)L_LEN] = 1;
        v[L_LEN + (int)(rng_next(&rng) % (uint64_t)L_LEN)] = 2;
        int p4;
        do { p4 = L_LEN + (int)(rng_next(&rng) % (uint64_t)(3 * L_LEN)); } while (v[p4] != 0);
        v[p4] = (rng_next(&rng) & 1U) ? 4 : -4;
        int free_slots[MAXSLOTS], nf = 0;
        for (int i = 0; i < NSLOTS; i++) if (v[i] == 0) free_slots[nf++] = i;
        for (int i = nf - 1; i > 0; i--) {
            int j = (int)(rng_next(&rng) % (uint64_t)(i + 1));
            int t = free_slots[i]; free_slots[i] = free_slots[j]; free_slots[j] = t;
        }
        for (int k = 3; k < M_BITS; k++) {
            int64_t w = 1LL << k;
            if (rng_next(&rng) & 1U) w = -w;
            v[free_slots[k - 3]] = w;
        }

        int64_t L1, E;
        compute_paf(v, paf, &L1, &E);
        for (int s = 1; s < L_LEN; s++) epaf[s] = elog(paf[s]);
        memset(tabu_sw, 0, sizeof(tabu_sw));
        memset(tabu_fl, 0, sizeof(tabu_fl));
        int64_t local_best_E = E;
        int stag = 0;

        for (int step = 1; step <= MAX_STEPS && !atomic_load(&FOUND); step++) {
            if (L1 == 0) {
                if (atomic_exchange(&FOUND, 1) == 0) {
                    pthread_mutex_lock(&PRINT_MTX);
                    printf("FOUND QUAD! m=%d L=%d (n=2^%d, k=n-8) tid=%d r=%d step=%d\n",
                           M_BITS, L_LEN, M_BITS, wa->tid, r, step);
                    for (int b = 0; b < 4; b++) {
                        printf("  x%d = {", b + 1);
                        int first = 1;
                        for (int t = 0; t < L_LEN; t++) {
                            if (v[b * L_LEN + t] != 0) {
                                printf("%s%d: %lld", first ? "" : ", ", t, (long long)v[b * L_LEN + t]);
                                first = 0;
                            }
                        }
                        printf("}\n");
                    }
                    fflush(stdout);
                    pthread_mutex_unlock(&PRINT_MTX);
                }
                return NULL;
            }
            int best_type = -1, bi = -1, bj = -1, ties = 0;
            int64_t best_ni = 0, best_nj = 0, best_d = 0x7fffffffffffffffLL;

            for (int i = 0; i < NSLOTS; i++) {
                if (iabs64(v[i]) <= 2) continue;
                int64_t d = eval_flip(v, paf, epaf, i);
                if (tabu_fl[i] > step && E + d >= local_best_E) continue;
                if (d < best_d) { best_d = d; best_type = 0; bi = i; ties = 1; }
                else if (d == best_d && (rng_next(&rng) % (uint64_t)(++ties) == 0)) { best_type = 0; bi = i; }
            }
            for (int i = 0; i < NSLOTS; i++) {
                int blki = i / L_LEN;
                int64_t vi = v[i];
                for (int j = i + 1; j < NSLOTS; j++) {
                    int64_t vj = v[j];
                    if (vi == vj) continue;
                    int blkj = j / L_LEN;
                    if (!valid_block(vi, blkj) || !valid_block(vj, blki)) continue;
                    int64_t d = eval_pair(v, paf, epaf, i, j, vj, vi);
                    if (!(tabu_sw[i][j] > step && E + d >= local_best_E)) {
                        if (d < best_d) { best_d = d; best_type = 1; bi = i; bj = j; best_ni = vj; best_nj = vi; ties = 1; }
                        else if (d == best_d && (rng_next(&rng) % (uint64_t)(++ties) == 0)) { best_type = 1; bi = i; bj = j; best_ni = vj; best_nj = vi; }
                    }
                    if ((vi == 0 && iabs64(vj) > 2) || (vj == 0 && iabs64(vi) > 2)) {
                        int64_t d2 = eval_pair(v, paf, epaf, i, j, -vj, -vi);
                        if (!(tabu_sw[i][j] > step && E + d2 >= local_best_E)) {
                            if (d2 < best_d) { best_d = d2; best_type = 1; bi = i; bj = j; best_ni = -vj; best_nj = -vi; ties = 1; }
                            else if (d2 == best_d && (rng_next(&rng) % (uint64_t)(++ties) == 0)) { best_type = 1; bi = i; bj = j; best_ni = -vj; best_nj = -vi; }
                        }
                    }
                }
            }
            if (best_type < 0) break;
            int ten = 6 + (int)(rng_next(&rng) % 12);
            if (best_type == 0) { v[bi] = -v[bi]; tabu_fl[bi] = step + ten; }
            else { v[bi] = best_ni; v[bj] = best_nj; tabu_sw[bi][bj] = tabu_sw[bj][bi] = step + ten; }
            compute_paf(v, paf, &L1, &E);
            for (int s = 1; s < L_LEN; s++) epaf[s] = elog(paf[s]);
            if (L1 < atomic_load(&BEST_L1)) {
                int64_t cur = atomic_load(&BEST_L1);
                while (L1 < cur && !atomic_compare_exchange_weak(&BEST_L1, &cur, L1)) {}
            }
            if (E < local_best_E) { local_best_E = E; stag = 0; }
            else if (++stag >= 300) {
                stag = 0;
                for (int k = 0; k < 4; k++) {
                    int i = (int)(rng_next(&rng) % (uint64_t)NSLOTS);
                    int j = (int)(rng_next(&rng) % (uint64_t)NSLOTS);
                    if (i != j && valid_block(v[i], j / L_LEN) && valid_block(v[j], i / L_LEN)) {
                        int64_t tmp = v[i]; v[i] = v[j]; v[j] = tmp;
                    }
                    if (iabs64(v[i]) > 2 && (rng_next(&rng) & 1U)) v[i] = -v[i];
                }
                compute_paf(v, paf, &L1, &E);
                for (int s = 1; s < L_LEN; s++) epaf[s] = elog(paf[s]);
            }
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s m L [steps=50000] [restarts=30] [threads=8]\n", argv[0]);
        return 1;
    }
    M_BITS = atoi(argv[1]); L_LEN = atoi(argv[2]);
    if (argc > 3) MAX_STEPS = atoi(argv[3]);
    if (argc > 4) MAX_RESTARTS = atoi(argv[4]);
    if (argc > 5) NTHREADS = atoi(argv[5]);
    NSLOTS = 4 * L_LEN;
    if (M_BITS > NSLOTS || L_LEN >= MAXL) { fprintf(stderr, "invalid m=%d L=%d\n", M_BITS, L_LEN); return 1; }
    init_log_lut();
    pthread_t th[64]; warg_t wa[64];
    for (int i = 0; i < NTHREADS; i++) { wa[i].tid = i; pthread_create(&th[i], NULL, worker, &wa[i]); }
    for (int i = 0; i < NTHREADS; i++) pthread_join(th[i], NULL);
    printf("SUMMARY quad m=%d L=%d found=%d best_L1=%lld\n",
           M_BITS, L_LEN, atomic_load(&FOUND), (long long)atomic_load(&BEST_L1));
    return atomic_load(&FOUND) ? 0 : 1;
}
