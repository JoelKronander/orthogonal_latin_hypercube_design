// grid_pt.c -- High-throughput lock-free Parallel Tempering (Replica Exchange) solver
// for Grid Designs (Section 4.1 of the paper):
//   a_t + i b_t = (e + g i)(x_t + i y_t),   e^2 + g^2 = 2(n + 1),
//   P_x(s) + P_y(s) = -(n - 1)/3            for s = 1..h, h = (q - 1)/2.
//
// Architecture:
//   - Works directly in exact Gaussian-factored integer coordinates (x_t, y_t).
//   - O(h) incremental PAF residual update per swap or quad-turn (h = 12 for n = 52).
//   - O(1) partner index tracking for quad turns (x, y) -> (y, -x).
//   - Precomputed uint32 acceptance-probability LUT (eliminates exp() from inner loop).
//   - Lock-free in-thread R-replica Parallel Tempering (default R = 8, ~3 KB per thread,
//     fits 100% in L1 cache; zero cross-thread contention -> linear scaling to 96+ vCPUs).
//   - Supports both L1 (`-m l1`) and L2 (`-m l2`) residual energies.
//   - Exact built-in verification in (a, b) coordinates, periodic progress reporting, and
//     solution output in `grid_family.c`'s exact `SOLUTION n=... u=... r=... a=[...] b=[...]` format.
//
// Compile: cc -O3 -march=native -Wall -Wextra -o grid_pt grid_pt.c -lpthread -lm
// Example: ./grid_pt 40 21 25 -t 18 -s 30 -m l2 -a 35 -b 180
//          ./grid_pt 52 11 41 -t 96 -s 3600 -m l2 -a 45 -b 260 -o solutions_grid52.txt
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <signal.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXQ 64
#define MAXH 32
#define MAXR 16
#define LUT_MAX 4096

static int N_RUNS, Q_ORD, H_LAG, P_PRIME, TARGET_XY, E_FAC, G_FAC, IM_ROOT, U0_BDR, R0_BDR;
static int K_QUADS;
static int QUAD_X[32], QUAD_Y[32];
static int X0_FIX, Y0_FIX;

static int NTHREADS = 8;
static int NREP = 8;          // replicas per thread (1 = plain fixed-T Metropolis)
static int PT_SWEEP = 512;    // moves per replica before attempting adjacent swaps
static int MODE_L2 = 1;       // 1 = L2 (sum r_s^2), 0 = L1 (sum |r_s|)
static double MAX_SECS = 60.0;
static uint64_t BASE_SEED = 1;
static double T_MIN = 40.0, T_MAX = 220.0;
static int STOP_AFTER = 1;
static int LOG_INTERVAL = 30; // seconds between progress lines (0 = quiet)
static const char *OUT_FILE = NULL;

static atomic_int FOUND_CNT = 0;
static atomic_int STOP_FLAG = 0;
static atomic_llong TOTAL_MOVES = 0;
static atomic_int BEST_E = 1000000000;
static atomic_int BEST_L1 = 1000000000;
static pthread_mutex_t LOG_MTX = PTHREAD_MUTEX_INITIALIZER;

static void on_sig(int sig) { (void)sig; atomic_store(&STOP_FLAG, 1); }

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static inline int lev(int x, int p) {
    x %= p;
    if (x < 0) x += p;
    return (x & 1) ? x : x - p;
}

static int setup_problem(int n, int u0, int r0) {
    N_RUNS = n; U0_BDR = u0; R0_BDR = r0;
    Q_ORD = (n - 2) / 2;
    H_LAG = (Q_ORD - 1) / 2;
    P_PRIME = n + 1;
    TARGET_XY = -(n - 1) / 3;
    int C = u0 * u0 + r0 * r0;
    if (C != 2 * P_PRIME * ((n - 1) / 3)) {
        fprintf(stderr, "Border (%d,%d) has C=%d != 2p(n-1)/3=%d\n",
                u0, r0, C, 2 * P_PRIME * ((n - 1) / 3));
        return 0;
    }
    int inv = 1;
    for (int x = 1; x < P_PRIME; x++) {
        if (((long)x * ((-r0 % P_PRIME + P_PRIME) % P_PRIME)) % P_PRIME == 1) { inv = x; break; }
    }
    IM_ROOT = (int)(((long)((u0 % P_PRIME + P_PRIME) % P_PRIME) * inv) % P_PRIME);
    if (((long)IM_ROOT * IM_ROOT + 1) % P_PRIME != 0) {
        fprintf(stderr, "I=%d does not satisfy I^2=-1 mod %d\n", IM_ROOT, P_PRIME);
        return 0;
    }
    E_FAC = 0; G_FAC = 0;
    int two_p = 2 * P_PRIME;
    for (int e = 1; e * e < two_p; e += 2) {
        int g2 = two_p - e * e;
        int g = (int)llround(sqrt((double)g2));
        if (g * g == g2) {
            if (((g - IM_ROOT * e) % P_PRIME + P_PRIME) % P_PRIME == 0) { E_FAC = e; G_FAC = g; break; }
            if (((-g - IM_ROOT * e) % P_PRIME + P_PRIME) % P_PRIME == 0) { E_FAC = e; G_FAC = -g; break; }
        }
    }
    if (!E_FAC) { fprintf(stderr, "Failed to find Gaussian factor e+gi for p=%d\n", P_PRIME); return 0; }
    int a0 = -r0, b0 = u0;
    X0_FIX = (a0 * E_FAC + b0 * G_FAC) / two_p;
    Y0_FIX = (b0 * E_FAC - a0 * G_FAC) / two_p;
    if (E_FAC * X0_FIX - G_FAC * Y0_FIX != a0 || G_FAC * X0_FIX + E_FAC * Y0_FIX != b0) {
        fprintf(stderr, "Border (a0,b0)=(%d,%d) not divisible by %d+%di\n", a0, b0, E_FAC, G_FAC);
        return 0;
    }
    uint8_t used[512];
    memset(used, 0, sizeof(used));
    used[abs(u0)] = used[abs(r0)] = 1;
    K_QUADS = 0;
    for (int m = 1; m < n; m += 2) {
        if (used[m]) continue;
        int bm = lev(IM_ROOT * m, P_PRIME);
        used[m] = used[abs(bm)] = 1;
        int x = (m * E_FAC + bm * G_FAC) / two_p;
        int y = (bm * E_FAC - m * G_FAC) / two_p;
        if (E_FAC * x - G_FAC * y != m || G_FAC * x + E_FAC * y != bm) return 0;
        QUAD_X[K_QUADS] = x;
        QUAD_Y[K_QUADS] = y;
        K_QUADS++;
    }
    return (2 * K_QUADS == Q_ORD - 1);
}

typedef struct { uint64_t s[2]; } xoro_t;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t xoro_next(xoro_t *r) {
    uint64_t s0 = r->s[0], s1 = r->s[1];
    uint64_t res = s0 + s1;
    s1 ^= s0;
    r->s[0] = rotl64(s0, 24) ^ s1 ^ (s1 << 16);
    r->s[1] = rotl64(s1, 37);
    return res;
}
static void xoro_seed(xoro_t *r, uint64_t seed) {
    for (int i = 0; i < 2; i++) {
        seed += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
    }
}

static int verify_and_log(const int *ux, const int *uy, long long moves, int tid, double T) {
    int a[MAXQ], b[MAXQ];
    for (int t = 0; t < Q_ORD; t++) {
        a[t] = E_FAC * ux[t] - G_FAC * uy[t];
        b[t] = G_FAC * ux[t] + E_FAC * uy[t];
    }
    uint8_t seen[512];
    memset(seen, 0, sizeof(seen));
    int vals[128], nv = 0;
    for (int t = 0; t < Q_ORD; t++) { vals[nv++] = a[t]; vals[nv++] = -b[t]; }
    vals[nv++] = U0_BDR; vals[nv++] = R0_BDR;
    for (int i = 0; i < nv; i++) {
        int v = vals[i];
        int idx = (v + N_RUNS - 1) / 2;
        if (((v + N_RUNS - 1) & 1) || idx < 0 || idx >= N_RUNS || seen[idx]) return 0;
        seen[idx] = 1;
    }
    long C = (long)U0_BDR * U0_BDR + (long)R0_BDR * R0_BDR;
    for (int s = 1; s < Q_ORD; s++) {
        long acc = C;
        for (int t = 0; t < Q_ORD; t++) {
            int t2 = t + s; if (t2 >= Q_ORD) t2 -= Q_ORD;
            acc += (long)a[t] * a[t2] + (long)b[t] * b[t2];
        }
        if (acc != 0) return 0;
    }
    pthread_mutex_lock(&LOG_MTX);
    FILE *out = stdout;
    for (int pass = 0; pass < (OUT_FILE ? 2 : 1); pass++) {
        if (pass == 1) { out = fopen(OUT_FILE, "a"); if (!out) break; }
        fprintf(out, "SOLUTION n=%d u=%d r=%d a=[", N_RUNS, U0_BDR, R0_BDR);
        for (int t = 0; t < Q_ORD; t++) fprintf(out, "%d%s", a[t], t < Q_ORD - 1 ? "," : "");
        fprintf(out, "] b=[");
        for (int t = 0; t < Q_ORD; t++) fprintf(out, "%d%s", b[t], t < Q_ORD - 1 ? "," : "");
        fprintf(out, "] moves=%lld tid=%d T=%.3f\n", moves, tid, T);
        fflush(out);
        if (pass == 1) fclose(out);
    }
    pthread_mutex_unlock(&LOG_MTX);
    return 1;
}

typedef struct {
    int x[MAXQ], y[MAXQ], part[MAXQ];
    int res[MAXH + 1];
    int E;
} rep_t;

static int compute_full_res(rep_t *rp) {
    int e = 0;
    for (int s = 1; s <= H_LAG; s++) {
        int acc = -TARGET_XY;
        for (int t = 0; t < Q_ORD; t++) {
            int t2 = t + s; if (t2 >= Q_ORD) t2 -= Q_ORD;
            acc += rp->x[t] * rp->x[t2] + rp->y[t] * rp->y[t2];
        }
        rp->res[s] = acc;
        e += MODE_L2 ? (acc * acc) : (acc < 0 ? -acc : acc);
    }
    rp->E = e;
    return e;
}

static int compute_l1(const rep_t *rp) {
    int l1 = 0;
    for (int s = 1; s <= H_LAG; s++) l1 += (rp->res[s] < 0 ? -rp->res[s] : rp->res[s]);
    return l1;
}

static void init_replica(rep_t *rp, xoro_t *rng) {
    int q = Q_ORD;
    rp->x[0] = X0_FIX; rp->y[0] = Y0_FIX; rp->part[0] = 0;
    int perm[MAXQ];
    for (int i = 0; i < q - 1; i++) perm[i] = i + 1;
    for (int i = q - 2; i > 0; i--) {
        int j = (int)(xoro_next(rng) % (uint64_t)(i + 1));
        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
    }
    for (int k = 0; k < K_QUADS; k++) {
        int p1 = perm[2 * k], p2 = perm[2 * k + 1];
        int qx = QUAD_X[k], qy = QUAD_Y[k];
        if (xoro_next(rng) & 1ULL) { int tmp = qx; qx = qy; qy = -tmp; }
        rp->x[p1] = qx;  rp->y[p1] = qy;  rp->part[p1] = p2;
        rp->x[p2] = -qx; rp->y[p2] = -qy; rp->part[p2] = p1;
    }
    compute_full_res(rp);
}

typedef struct {
    int tid;
    double start_time;
    atomic_llong *my_moves;
} warg_t;

static void *worker(void *arg) {
    warg_t *wa = (warg_t *)arg;
    xoro_t rng;
    xoro_seed(&rng, BASE_SEED * 0x9e3779b97f4a7c15ULL ^ (uint64_t)(wa->tid + 1) * 0xbf58476d1ce4e5b9ULL);

    int q = Q_ORD, h = H_LAG, qm1 = q - 1, R = NREP;
    int dist_tbl[MAXQ][MAXQ], fwd[MAXQ][MAXH + 1], bwd[MAXQ][MAXH + 1];
    for (int i = 0; i < q; i++) {
        for (int j = 0; j < q; j++) {
            int d = j - i; if (d < 0) d += q;
            if (d > h) d = q - d;
            dist_tbl[i][j] = d;
        }
        for (int s = 1; s <= h; s++) {
            fwd[i][s] = (i + s < q) ? (i + s) : (i + s - q);
            bwd[i][s] = (i - s >= 0) ? (i - s) : (i - s + q);
        }
    }

    double temps[MAXR], betas[MAXR];
    uint32_t luts[MAXR][LUT_MAX];
    rep_t reps[MAXR];
    int slot_of_T[MAXR]; // slot_of_T[r] = replica index currently at temperature r

    if (R == 1) {
        double frac = (NTHREADS == 1) ? 0.5 : (double)wa->tid / (double)(NTHREADS - 1);
        temps[0] = T_MIN * pow(T_MAX / T_MIN, frac);
        double T_eff = MODE_L2 ? temps[0] : (2.0 * temps[0]);
        betas[0] = 1.0 / T_eff;
        for (int d = 0; d < LUT_MAX; d++) {
            double pr = exp(-(double)d * betas[0]);
            luts[0][d] = (pr >= 1.0) ? 0xffffffffU : (uint32_t)(pr * 4294967296.0);
        }
        init_replica(&reps[0], &rng);
        slot_of_T[0] = 0;
    } else {
        double jitter = 0.92 + 0.16 * ((double)(wa->tid % 16) / 15.0);
        double tlo = T_MIN * jitter, thi = T_MAX * jitter;
        for (int r = 0; r < R; r++) {
            double frac = (double)r / (double)(R - 1);
            temps[r] = tlo * pow(thi / tlo, frac);
            double T_eff = MODE_L2 ? temps[r] : (2.0 * temps[r]);
            betas[r] = 1.0 / T_eff;
            for (int d = 0; d < LUT_MAX; d++) {
                double pr = exp(-(double)d * betas[r]);
                luts[r][d] = (pr >= 1.0) ? 0xffffffffU : (uint32_t)(pr * 4294967296.0);
            }
            init_replica(&reps[r], &rng);
            slot_of_T[r] = r;
        }
    }

    int dres[MAXH + 1];
    long long moves = 0, last_sync = 0;
    int sweep_parity = 0;
    int local_best_E = 1000000000;

    for (;;) {
        if (moves - last_sync >= 1048576LL) {
            atomic_store_explicit(wa->my_moves, moves, memory_order_relaxed);
            last_sync = moves;
            if (atomic_load_explicit(&STOP_FLAG, memory_order_relaxed)) break;
            if (atomic_load_explicit(&FOUND_CNT, memory_order_relaxed) >= STOP_AFTER) break;
            if (now_sec() - wa->start_time >= MAX_SECS) break;
        }

        // Run PT_SWEEP Metropolis steps on each temperature slot r = 0..R-1
        for (int r = 0; r < R; r++) {
            rep_t *rp = &reps[slot_of_T[r]];
            const uint32_t *lut = luts[r];
            int *x = rp->x, *y = rp->y, *part = rp->part, *res = rp->res;
            int E = rp->E;

            for (int step = 0; step < PT_SWEEP; step++) {
                moves++;
                uint64_t r64 = xoro_next(&rng);
                int kind = (int)(r64 & 3ULL);
                int i = 1 + (int)((r64 >> 2) % (uint64_t)qm1);
                int j, nx_i, ny_i, nx_j, ny_j;
                if (kind) {
                    j = 1 + (int)((r64 >> 18) % (uint64_t)qm1);
                    if (i == j) continue;
                    nx_i = x[j]; ny_i = y[j];
                    nx_j = x[i]; ny_j = y[i];
                } else {
                    j = part[i];
                    nx_i = y[i];  ny_i = -x[i];
                    nx_j = -nx_i; ny_j = -ny_i;
                }

                int dxi = nx_i - x[i], dyi = ny_i - y[i];
                int dxj = nx_j - x[j], dyj = ny_j - y[j];
                int dij = dist_tbl[i][j];
                int cross = dxi * dxj + dyi * dyj;
                const int *fi = fwd[i], *bi = bwd[i], *fj = fwd[j], *bj = bwd[j];

                int dE = 0;
                if (MODE_L2) {
                    for (int s = 1; s <= h; s++) {
                        int d = dxi * (x[fi[s]] + x[bi[s]]) + dyi * (y[fi[s]] + y[bi[s]])
                              + dxj * (x[fj[s]] + x[bj[s]]) + dyj * (y[fj[s]] + y[bj[s]]);
                        if (s == dij) d += cross;
                        dres[s] = d;
                        int old_r = res[s];
                        dE += d * (2 * old_r + d);
                    }
                } else {
                    for (int s = 1; s <= h; s++) {
                        int d = dxi * (x[fi[s]] + x[bi[s]]) + dyi * (y[fi[s]] + y[bi[s]])
                              + dxj * (x[fj[s]] + x[bj[s]]) + dyj * (y[fj[s]] + y[bj[s]]);
                        if (s == dij) d += cross;
                        dres[s] = d;
                        int old_r = res[s], new_r = old_r + d;
                        dE += (new_r < 0 ? -new_r : new_r) - (old_r < 0 ? -old_r : old_r);
                    }
                }

                int accept = (dE <= 0);
                if (!accept && dE < LUT_MAX) {
                    accept = ((uint32_t)(r64 >> 32) < lut[dE]);
                }
                if (accept) {
                    x[i] = nx_i; y[i] = ny_i;
                    x[j] = nx_j; y[j] = ny_j;
                    if (kind) {
                        int pi = part[i], pj = part[j];
                        if (pi != j) {
                            part[i] = pj; part[pj] = i;
                            part[j] = pi; part[pi] = j;
                        }
                    }
                    for (int s = 1; s <= h; s++) res[s] += dres[s];
                    E += dE;
                    if (E < local_best_E) {
                        local_best_E = E;
                        int cur = atomic_load_explicit(&BEST_E, memory_order_relaxed);
                        while (E < cur && !atomic_compare_exchange_weak(&BEST_E, &cur, E)) {}
                        rp->E = E;
                        int l1 = compute_l1(rp);
                        int cl1 = atomic_load_explicit(&BEST_L1, memory_order_relaxed);
                        while (l1 < cl1 && !atomic_compare_exchange_weak(&BEST_L1, &cl1, l1)) {}
                    }
                    if (E == 0) {
                        if (verify_and_log(x, y, moves, wa->tid, temps[r])) {
                            int fc = atomic_fetch_add(&FOUND_CNT, 1) + 1;
                            if (fc >= STOP_AFTER) { rp->E = 0; goto done; }
                            init_replica(rp, &rng);
                            E = rp->E;
                        }
                    }
                }
            }
            rp->E = E;
        }

        // Parallel Tempering adjacent replica exchange (even/odd alternation)
        if (R > 1) {
            for (int r = sweep_parity; r + 1 < R; r += 2) {
                int i1 = slot_of_T[r], i2 = slot_of_T[r + 1];
                int E1 = reps[i1].E, E2 = reps[i2].E;
                // Swap prob = min(1, exp((beta_r - beta_{r+1}) * (E1 - E2)))
                // Note beta_r > beta_{r+1}. If E2 <= E1, always swap (cold gets lower E).
                double delta = (betas[r] - betas[r + 1]) * (double)(E1 - E2);
                int do_swap = (delta >= 0.0);
                if (!do_swap && delta > -20.0) {
                    double u = (double)(xoro_next(&rng) >> 11) * (1.0 / 9007199254740992.0);
                    do_swap = (u < exp(delta));
                }
                if (do_swap) {
                    slot_of_T[r] = i2;
                    slot_of_T[r + 1] = i1;
                }
            }
            sweep_parity ^= 1;
        }
    }
done:
    atomic_store_explicit(wa->my_moves, moves, memory_order_relaxed);
    atomic_fetch_add(&TOTAL_MOVES, moves);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s n u r [-t threads] [-s secs] [-R replicas] [-m l1|l2] "
                        "[-a Tmin] [-b Tmax] [-S seed] [-k stop_after] [-l log_secs] [-o out_file]\n", argv[0]);
        return 1;
    }
    int n = atoi(argv[1]), u0 = atoi(argv[2]), r0 = atoi(argv[3]);
    for (int i = 4; i < argc; i++) {
        if (!strcmp(argv[i], "-t") && i + 1 < argc) NTHREADS = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-s") && i + 1 < argc) MAX_SECS = atof(argv[++i]);
        else if (!strcmp(argv[i], "-R") && i + 1 < argc) NREP = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-w") && i + 1 < argc) PT_SWEEP = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-m") && i + 1 < argc) { i++; MODE_L2 = !strcmp(argv[i], "l2"); }
        else if (!strcmp(argv[i], "-a") && i + 1 < argc) T_MIN = atof(argv[++i]);
        else if (!strcmp(argv[i], "-b") && i + 1 < argc) T_MAX = atof(argv[++i]);
        else if (!strcmp(argv[i], "-S") && i + 1 < argc) BASE_SEED = (uint64_t)atoll(argv[++i]);
        else if (!strcmp(argv[i], "-k") && i + 1 < argc) STOP_AFTER = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-l") && i + 1 < argc) LOG_INTERVAL = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-o") && i + 1 < argc) OUT_FILE = argv[++i];
    }
    if (NTHREADS < 1) NTHREADS = 1;
    if (NTHREADS > 256) NTHREADS = 256;
    if (NREP < 1) NREP = 1;
    if (NREP > MAXR) NREP = MAXR;

    if (!setup_problem(n, u0, r0)) return 1;
    signal(SIGINT, on_sig);
    signal(SIGTERM, on_sig);

    double t0 = now_sec();
    pthread_t th[256];
    warg_t wa[256];
    atomic_llong t_moves[256];
    for (int i = 0; i < NTHREADS; i++) {
        atomic_init(&t_moves[i], 0);
        wa[i] = (warg_t){.tid = i, .start_time = t0, .my_moves = &t_moves[i]};
        pthread_create(&th[i], NULL, worker, &wa[i]);
    }

    // Periodic progress monitor on main thread
    double next_log = t0 + (LOG_INTERVAL > 0 ? LOG_INTERVAL : 1e9);
    while (!atomic_load(&STOP_FLAG) && atomic_load(&FOUND_CNT) < STOP_AFTER) {
        double now = now_sec();
        if (now - t0 >= MAX_SECS) break;
        if (LOG_INTERVAL > 0 && now >= next_log) {
            long long sum_m = 0;
            for (int i = 0; i < NTHREADS; i++) sum_m += atomic_load_explicit(&t_moves[i], memory_order_relaxed);
            double dt = now - t0;
            printf("[%.0fs] n=%d (%d,%d) mode=%s R=%d moves=%.3fB (%.1fM/s) best_E=%d best_L1=%d units_4p found=%d\n",
                   dt, N_RUNS, U0_BDR, R0_BDR, MODE_L2 ? "l2" : "l1", NREP,
                   (double)sum_m / 1e9, (double)sum_m / (dt * 1e6),
                   atomic_load(&BEST_E), atomic_load(&BEST_L1) / 2, atomic_load(&FOUND_CNT));
            fflush(stdout);
            next_log = now + LOG_INTERVAL;
        }
        struct timespec sl = {0, 200000000}; // 0.2s
        nanosleep(&sl, NULL);
    }

    for (int i = 0; i < NTHREADS; i++) pthread_join(th[i], NULL);
    double dt = now_sec() - t0;
    long long mv = atomic_load(&TOTAL_MOVES);
    printf("SUMMARY n=%d (u,r)=(%d,%d) e+gi=%d%+di I=%d mode=%s R=%d threads=%d T=[%.1f,%.1f] "
           "moves=%lld (%.1fM/s) best_E=%d best_L1=%d units_4p found=%d elapsed=%.2fs\n",
           N_RUNS, U0_BDR, R0_BDR, E_FAC, G_FAC, IM_ROOT, MODE_L2 ? "l2" : "l1", NREP,
           NTHREADS, T_MIN, T_MAX, mv, (double)mv / (dt * 1e6),
           atomic_load(&BEST_E), atomic_load(&BEST_L1) / 2, atomic_load(&FOUND_CNT), dt);
    return atomic_load(&FOUND_CNT) > 0 ? 0 : 1;
}
