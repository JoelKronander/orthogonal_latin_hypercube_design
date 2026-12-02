// gauss_rrr.c -- Gaussian-integer pi_(n+1)-factored RRR (Reflect-Reflect-Relax)
// solver for two-circulant-block orthogonal Latin hypercubes OLH(n, n - 2) (Proposition 1).
//
// Mathematical reduction (applicable whenever p = n + 1 is prime with p = 1 (mod 4),
// including n = 16, 28, 40, 52, 88, 100, 112, 136, 148, 172, 196, ...):
//
//   Let q = (n - 2)/2, h = (q - 1)/2, C = 2(n^2 - 1)/3, and u^2 + r^2 = C with u, r > 0 odd.
//   Since p = n + 1 = alpha^2 + beta^2 splits in Z[i] as pi * conj(pi) (pi = alpha + i*beta)
//   and p | C, there is I (mod p) with I^2 = -1 (mod p) and I*(-r) = u (mod p).
//   The n odd levels {-(n-1), ..., n-1} form F_p^*, so enforcing
//
//       b[t] = I * a[t] (mod p)   <=>   a[t] + i*b[t] = (1 + i) * pi * (u[t] + i*v[t])
//
//   pairs the 2h remaining odd magnitude pairs into h disjoint Gaussian quads {+-w_k, +-i*w_k}
//   with tiny coordinates (u[t], v[t]) of size O(sqrt(n)), and automatically forces EVERY
//   PAF residual P_a(s) + P_b(s) + C to be divisible by 4*(n + 1).
//   The remaining equations are simply:
//
//       P_u(s) + P_v(s) = -(n - 1)/3   for s = 1, ..., h,
//
//   cutting the PAF constraint volume by p^(h-1) (e.g., 10^13 at n=40, 10^19 at n=52, 10^39 at n=88).
//   Moreover, when q = 3 (mod 4) (n = 16, 40, 88, ...), rotating every quad so all u[t] share
//   the parity of w0 (e.g. all u[t] even, all v[t] odd) forces P_u(s) = 0 (mod 4) and
//   P_v(s) = q = 3 = -(n-1)/3 (mod 4) identically for EVERY permutation, making all raw PAF
//   residuals divisible by 8*(n + 1) and cutting D by a further 2^(h-1) (256x at n=40, 10^6x at n=88)
//   without restricting any permutations.
//
// Algorithm:
//   Elser's RRR iteration x <- x + beta * (P_Pi(2 P_F(x) - x) - P_F(x)) in 2D Gaussian space,
//   where P_F projects onto the exact Fourier spheres |u_hat(k)|^2 + |v_hat(k)|^2 = n(n-1)/6
//   and P_Pi projects onto the exact 2D assignment of the q Gaussian points via a warm-started
//   fused O(q^2) Hungarian algorithm, plus exact 1-swap polish on near-zero residuals.
//   With -p (when q = 3 mod 4 is prime), further locks (a[t] mod 4, b[t] mod 4) to Paley(q),
//   forcing every PAF residual to be divisible by 8*(n + 1).
//   All candidate solutions are verified in exact 64-bit integer arithmetic before printing.
//
// Build:
//   cc -O3 -march=native -ffast-math -o gauss_rrr gauss_rrr.c -lpthread -lm
//
// Run:
//   ./gauss_rrr -n 28 -t 8
//   ./gauss_rrr -n 40 -t 8
//   ./gauss_rrr -n 52 -t 8 -b 0.55 -T 600
//   ./gauss_rrr -n 88 -t 8 -b 0.55 -T 60
//
// Verify output with:
//   ./gauss_rrr -n 40 -t 8 | python3 check_solution.py
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <unistd.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXQ 128

typedef float real_t;

static int N_RUNS = 0, P_MOD = 0, Q = 0, H = 0, U_VAL = 0, R_VAL = 0, I_MOD = 0;
static int ALPHA = 0, BETA_G = 0;
static int64_t C_UV = 0;
static real_t S_UV = 0.0f;
static int W0U = 0, W0V = 0;
static int QU[MAXQ], QV[MAXQ];
static int PU_PAL[MAXQ], PV_PAL[MAXQ];
static int QR_POS[MAXQ], NQR_POS[MAXQ];
static int PLUS[MAXQ][MAXQ], MINUS[MAXQ][MAXQ];
static real_t COS_F[MAXQ][MAXQ], SIN_F[MAXQ][MAXQ]; // [k][t] for forward DFT
static real_t COS_I[MAXQ][MAXQ], SIN_I[MAXQ][MAXQ]; // [t][k] for inverse DFT

static int PALEY_MODE = 0;
static double BETA_ARG = 0.55;
static long long MAX_ITERS = 1000000;
static int MAX_RESTARTS = 1000000;
static int NTHREADS = 8;
static int TIME_LIMIT = 0;
static uint64_t USER_SEED = 1;
static int QUIET = 0;
static int POLISH_THRESH = 12;
static const char *OUT_FILE = NULL;

static atomic_int STOP_FLAG = 0;
static atomic_int FOUND = 0;
static atomic_int ACTIVE_THREADS = 0;
static atomic_llong TOTAL_ITERS = 0;
static atomic_llong BEST_L1 = 0x7fffffffffffffffLL;
static atomic_llong NEAR_HITS = 0;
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
static inline double rng_u01(rng_t *r) { return (rng_next(r) >> 11) * (1.0 / 9007199254740992.0); }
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

static int is_prime(int x) {
    if (x < 2) return 0;
    for (int d = 2; d * d <= x; d++) if (x % d == 0) return 0;
    return 1;
}

// Warm-started fused O(m^2) Hungarian solver (1-indexed internally).
// Fast-path: checks dual feasibility + tightness in a single register-only pass
// without building the cost matrix when the optimal matching is unchanged!
typedef struct {
    int m;
    real_t u[MAXQ], v[MAXQ];
    int row_of_col[MAXQ];
    int col_of_row[MAXQ];
    int init;
} hung_t;

static void hung_reset(hung_t *h, int m) {
    h->m = m; h->init = 0;
    for (int i = 0; i <= m; i++) { h->u[i] = 0.0f; h->v[i] = 0.0f; h->row_of_col[i] = 0; h->col_of_row[i] = 0; }
}

static int hung_solve(hung_t *h, const real_t *xu, const real_t *xv,
                      const real_t *pu, const real_t *pv, int *out_col) {
    int m = h->m;
    int unmatched[MAXQ], nunm = 0;

    if (h->init) {
        // Single-pass fused dual restore + tightness check (zero cost-matrix writes!)
        const real_t *v1 = h->v + 1;
        for (int i = 0; i < m; i++) {
            real_t xui = -xu[i], xvi = -xv[i];
            real_t mn = xui * pu[0] + xvi * pv[0] - v1[0];
            for (int j = 1; j < m; j++) {
                real_t val = xui * pu[j] + xvi * pv[j] - v1[j];
                if (val < mn) mn = val;
            }
            h->u[i + 1] = mn;
            int jc = h->col_of_row[i + 1];
            real_t c_cur = xui * pu[jc - 1] + xvi * pv[jc - 1];
            if (fabsf(c_cur - mn - v1[jc - 1]) > 1e-4f) {
                h->row_of_col[jc] = 0;
                h->col_of_row[i + 1] = 0;
                unmatched[nunm++] = i + 1;
            }
        }
        if (nunm == 0) return 0; // Exact optimum unchanged!
        real_t v0 = h->v[1];
        for (int j = 1; j <= m; j++) h->v[j] -= v0;
        for (int i = 1; i <= m; i++) h->u[i] += v0;
    }

    real_t cost[MAXQ][MAXQ];
    for (int i = 0; i < m; i++) {
        real_t xui = -xu[i], xvi = -xv[i];
        real_t *ci = cost[i];
        for (int j = 0; j < m; j++) ci[j] = xui * pu[j] + xvi * pv[j];
    }

    if (!h->init) {
        for (int i = 1; i <= m; i++) {
            const real_t *ci = cost[i - 1];
            real_t mn = ci[0];
            for (int j = 1; j < m; j++) if (ci[j] < mn) mn = ci[j];
            h->u[i] = mn; h->col_of_row[i] = 0;
            unmatched[nunm++] = i;
        }
        for (int j = 1; j <= m; j++) { h->v[j] = 0.0f; h->row_of_col[j] = 0; }
        h->init = 1;
    }

    real_t minv[MAXQ];
    int way[MAXQ];
    uint8_t used[MAXQ];
    for (int ui = 0; ui < nunm; ui++) {
        h->row_of_col[0] = unmatched[ui];
        int j0 = 0;
        for (int j = 0; j <= m; j++) { minv[j] = 1e30f; used[j] = 0; way[j] = 0; }
        do {
            used[j0] = 1;
            int i0 = h->row_of_col[j0], j1 = 0;
            real_t delta = 1e30f;
            const real_t *ci0 = cost[i0 - 1];
            real_t ui0 = h->u[i0];
            for (int j = 1; j <= m; j++) {
                if (!used[j]) {
                    real_t cur = ci0[j - 1] - ui0 - h->v[j];
                    if (cur < minv[j]) { minv[j] = cur; way[j] = j0; }
                    if (minv[j] < delta) { delta = minv[j]; j1 = j; }
                }
            }
            for (int j = 0; j <= m; j++) {
                if (used[j]) { h->u[h->row_of_col[j]] += delta; h->v[j] -= delta; }
                else         { minv[j] -= delta; }
            }
            j0 = j1;
        } while (h->row_of_col[j0] != 0);
        do {
            int j1 = way[j0];
            h->row_of_col[j0] = h->row_of_col[j1];
            j0 = j1;
        } while (j0);
    }
    for (int j = 1; j <= m; j++) {
        int i = h->row_of_col[j];
        h->col_of_row[i] = j;
        out_col[i - 1] = j - 1;
    }
    return 1;
}

// Euclidean projection onto |u_hat(k)|^2 + |v_hat(k)|^2 = S_UV (k=1..H) and DC = (W0U, W0V)
static void proj_fourier(const real_t *yu, const real_t *yv, real_t *fu, real_t *fv) {
    real_t ur[MAXQ], ui[MAXQ], vr[MAXQ], vi[MAXQ];
    for (int k = 1; k <= H; k++) {
        real_t sur = 0.0f, sui = 0.0f, svr = 0.0f, svi = 0.0f;
        const real_t *ct = COS_F[k], *st = SIN_F[k];
        for (int t = 0; t < Q; t++) {
            real_t c = ct[t], s = st[t];
            sur += yu[t] * c; sui -= yu[t] * s;
            svr += yv[t] * c; svi -= yv[t] * s;
        }
        real_t p = sur * sur + sui * sui + svr * svr + svi * svi;
        real_t sc = (p > 1e-12f) ? (2.0f * sqrtf(S_UV / p)) : 0.0f;
        ur[k] = sur * sc; ui[k] = sui * sc;
        vr[k] = svr * sc; vi[k] = svi * sc;
    }
    real_t invQ = 1.0f / (real_t)Q;
    real_t w0u = (real_t)W0U, w0v = (real_t)W0V;
    for (int t = 0; t < Q; t++) {
        real_t vu = w0u, vv = w0v;
        const real_t *ct = COS_I[t], *st = SIN_I[t];
        for (int k = 1; k <= H; k++) {
            vu += ur[k] * ct[k] - ui[k] * st[k];
            vv += vr[k] * ct[k] - vi[k] * st[k];
        }
        fu[t] = vu * invQ; fv[t] = vv * invQ;
    }
}

static int64_t paf_res(const int *u, const int *v, int64_t *res) {
    int64_t err = 0;
    for (int s = 1; s <= H; s++) {
        int64_t pu = 0, pv = 0;
        for (int t = 0; t < Q; t++) {
            int ts = PLUS[t][s];
            pu += (int64_t)u[t] * u[ts];
            pv += (int64_t)v[t] * v[ts];
        }
        res[s] = pu + pv + C_UV;
        err += iabs64(res[s]);
    }
    return err;
}

// Check if any single swap (i, j) gives exact L1 = 0
static int polish_1swap(int *u, int *v, const int64_t *res) {
    for (int i = 0; i < Q; i++) {
        for (int j = i + 1; j < Q; j++) {
            int du = u[j] - u[i], dv = v[j] - v[i];
            int64_t d2 = (int64_t)du * du + (int64_t)dv * dv;
            int adj_s = j - i; if (adj_s > H) adj_s = Q - adj_s;
            const int *pi = PLUS[i], *mi = MINUS[i], *pj = PLUS[j], *mj = MINUS[j];
            int ok = 1;
            for (int s = 1; s <= H; s++) {
                int ip = pi[s], im = mi[s], jp = pj[s], jm = mj[s];
                int64_t d = (int64_t)du * (u[ip] + u[im] - u[jp] - u[jm])
                          + (int64_t)dv * (v[ip] + v[im] - v[jp] - v[jm]);
                if (s == adj_s) d -= d2;
                if (res[s] + d != 0) { ok = 0; break; }
            }
            if (ok) {
                int tu = u[i]; u[i] = u[j]; u[j] = tu;
                int tv = v[i]; v[i] = v[j]; v[j] = tv;
                return 1;
            }
        }
    }
    return 0;
}

// Exact 64-bit integer self-verification of reconstructed (a, b)
static int verify_exact(const int *a, const int *b) {
    int64_t C_full = 2LL * ((int64_t)N_RUNS * N_RUNS - 1) / 3;
    int64_t sa = 0, sb = 0;
    uint8_t seen[512] = {0};
    if (2 * N_RUNS >= 512) return 0;
    for (int t = 0; t < Q; t++) {
        sa += a[t]; sb += b[t];
        int ia = a[t] + N_RUNS, ib = b[t] + N_RUNS;
        if (ia < 0 || ia >= 2 * N_RUNS || ib < 0 || ib >= 2 * N_RUNS) return 0;
        if ((a[t] & 1) == 0 || (b[t] & 1) == 0) return 0;
        seen[ia]++; seen[ib]++;
    }
    if (sa != -R_VAL || sb != U_VAL) return 0;
    seen[R_VAL + N_RUNS]++; seen[-U_VAL + N_RUNS]++;
    for (int v = -(N_RUNS - 1); v <= N_RUNS - 1; v += 2) {
        if (seen[v + N_RUNS] != 1) return 0;
    }
    for (int s = 1; s <= H; s++) {
        int64_t pa = 0, pb = 0;
        for (int t = 0; t < Q; t++) {
            int ts = PLUS[t][s];
            pa += (int64_t)a[t] * a[ts];
            pb += (int64_t)b[t] * b[ts];
        }
        if (pa + pb + C_full != 0) return 0;
    }
    return 1;
}

static void report_solution(const int *pu, const int *pv, int tid, int r, long long it, double beta, const char *how) {
    int a[MAXQ], b[MAXQ];
    int sh = 0;
    for (int t = 0; t < Q; t++) {
        int xt = pu[t] - pv[t], yt = pu[t] + pv[t];
        a[t] = ALPHA * xt - BETA_G * yt;
        b[t] = ALPHA * yt + BETA_G * xt;
        if (a[t] == -R_VAL && b[t] == U_VAL) sh = t;
    }
    int as[MAXQ], bs[MAXQ];
    for (int t = 0; t < Q; t++) {
        as[t] = a[(t + sh) % Q];
        bs[t] = b[(t + sh) % Q];
    }
    if (!verify_exact(as, bs)) {
        fprintf(stderr, "ERROR: self-verification failed!\n");
        return;
    }
    if (atomic_exchange(&FOUND, 1) == 0) {
        atomic_store(&STOP_FLAG, 1);
        pthread_mutex_lock(&PRINT_MTX);
        printf("# FOUND (%s) tid=%d restart=%d iter=%lld beta=%.2f\n", how, tid, r, it, beta);
        printf("SOLUTION n=%d u=%d r=%d a=[", N_RUNS, U_VAL, R_VAL);
        for (int t = 0; t < Q; t++) printf("%d%s", as[t], t + 1 < Q ? "," : "] b=[");
        for (int t = 0; t < Q; t++) printf("%d%s", bs[t], t + 1 < Q ? "," : "]\n");
        fflush(stdout);
        if (OUT_FILE) {
            FILE *fp = fopen(OUT_FILE, "a");
            if (fp) {
                fprintf(fp, "SOLUTION n=%d u=%d r=%d a=[", N_RUNS, U_VAL, R_VAL);
                for (int t = 0; t < Q; t++) fprintf(fp, "%d%s", as[t], t + 1 < Q ? "," : "] b=[");
                for (int t = 0; t < Q; t++) fprintf(fp, "%d%s", bs[t], t + 1 < Q ? "," : "]\n");
                fclose(fp);
            }
        }
        pthread_mutex_unlock(&PRINT_MTX);
    }
}

typedef struct { int tid; int restarts; double beta; } warg_t;

static void *worker(void *arg) {
    warg_t *wa = (warg_t *)arg;
    real_t beta = (real_t)wa->beta;
    rng_t rng;
    rng_seed(&rng, 0x7766554433221100ULL
                 + USER_SEED * 0x9e3779b97f4a7c15ULL
                 + (uint64_t)wa->tid * 1000003ULL
                 + (uint64_t)N_RUNS * 91919ULL
                 + (uint64_t)U_VAL * 1337ULL
                 + (uint64_t)PALEY_MODE * 55555ULL);

    real_t xu[MAXQ], xv[MAXQ], yu[MAXQ], yv[MAXQ], fu[MAXQ], fv[MAXQ];
    real_t rpts_u[MAXQ], rpts_v[MAXQ], rpts_u2[MAXQ], rpts_v2[MAXQ];
    int pu[MAXQ], pv[MAXQ], last_u[MAXQ], last_v[MAXQ];
    int pts_u[MAXQ], pts_v[MAXQ], pts_u2[MAXQ], pts_v2[MAXQ], asgn[MAXQ];
    int64_t res[MAXQ];
    hung_t hung1, hung2;

    for (int r = 0; r < wa->restarts && !atomic_load(&STOP_FLAG); r++) {
        if (PALEY_MODE) {
            for (int k = 0; k < H; k++) {
                pts_u[k]  =  PU_PAL[k]; pts_v[k]  =  PV_PAL[k];
                pts_u2[k] = -PU_PAL[k]; pts_v2[k] = -PV_PAL[k];
                rpts_u[k]  = (real_t)pts_u[k];  rpts_v[k]  = (real_t)pts_v[k];
                rpts_u2[k] = (real_t)pts_u2[k]; rpts_v2[k] = (real_t)pts_v2[k];
            }
            hung_reset(&hung1, H);
            hung_reset(&hung2, H);
        } else {
            pts_u[0] = W0U; pts_v[0] = W0V;
            int align_parity = ((Q & 3) == 3); // q = 3 (mod 4): all-even-u / all-odd-v forces res = 0 (mod 4) identically!
            int u_par = W0U & 1;
            for (int k = 0; k < H; k++) {
                int u = QU[k], v = QV[k];
                if (align_parity) {
                    if ((u & 1) != u_par) { int t = -v; v = u; u = t; }
                } else {
                    if (rng_next(&rng) & 1) { int t = -v; v = u; u = t; }
                }
                pts_u[1 + 2 * k] =  u; pts_v[1 + 2 * k] =  v;
                pts_u[2 + 2 * k] = -u; pts_v[2 + 2 * k] = -v;
            }
            for (int t = 0; t < Q; t++) { rpts_u[t] = (real_t)pts_u[t]; rpts_v[t] = (real_t)pts_v[t]; }
            hung_reset(&hung1, Q);
        }
        real_t sc = (real_t)sqrt((double)N_RUNS);
        for (int t = 0; t < Q; t++) {
            xu[t] = (real_t)(rng_u01(&rng) * 2.0 - 1.0) * sc;
            xv[t] = (real_t)(rng_u01(&rng) * 2.0 - 1.0) * sc;
        }
        memset(last_u, 99, sizeof(last_u));
        memset(last_v, 99, sizeof(last_v));

        long long done = 0, it = 0;
        for (it = 0; it < MAX_ITERS && !atomic_load(&STOP_FLAG); it++) {
            proj_fourier(xu, xv, fu, fv);
            for (int t = 0; t < Q; t++) {
                yu[t] = 2.0f * fu[t] - xu[t];
                yv[t] = 2.0f * fv[t] - xv[t];
            }
            int changed = 0;
            if (PALEY_MODE) {
                real_t su1[MAXQ], sv1[MAXQ], su2[MAXQ], sv2[MAXQ];
                for (int k = 0; k < H; k++) {
                    su1[k] = yu[QR_POS[k]];  sv1[k] = yv[QR_POS[k]];
                    su2[k] = yu[NQR_POS[k]]; sv2[k] = yv[NQR_POS[k]];
                }
                pu[0] = W0U; pv[0] = W0V;
                if (hung_solve(&hung1, su1, sv1, rpts_u, rpts_v, asgn)) {
                    for (int k = 0; k < H; k++) { pu[QR_POS[k]] = pts_u[asgn[k]]; pv[QR_POS[k]] = pts_v[asgn[k]]; }
                    changed = 1;
                }
                if (hung_solve(&hung2, su2, sv2, rpts_u2, rpts_v2, asgn)) {
                    for (int k = 0; k < H; k++) { pu[NQR_POS[k]] = pts_u2[asgn[k]]; pv[NQR_POS[k]] = pts_v2[asgn[k]]; }
                    changed = 1;
                }
            } else {
                if (hung_solve(&hung1, yu, yv, rpts_u, rpts_v, asgn)) {
                    for (int t = 0; t < Q; t++) { pu[t] = pts_u[asgn[t]]; pv[t] = pts_v[asgn[t]]; }
                    changed = 1;
                }
            }
            for (int t = 0; t < Q; t++) {
                xu[t] += beta * ((real_t)pu[t] - fu[t]);
                xv[t] += beta * ((real_t)pv[t] - fv[t]);
            }

            if (changed && (memcmp(pu, last_u, Q * sizeof(int)) != 0 || memcmp(pv, last_v, Q * sizeof(int)) != 0)) {
                memcpy(last_u, pu, Q * sizeof(int));
                memcpy(last_v, pv, Q * sizeof(int));
                int64_t err = paf_res(pu, pv, res);
                int64_t cur = atomic_load(&BEST_L1);
                while (err < cur && !atomic_compare_exchange_weak(&BEST_L1, &cur, err)) {}
                if (err == 0) {
                    report_solution(pu, pv, wa->tid, r, it, wa->beta, "RRR");
                    atomic_fetch_add(&TOTAL_ITERS, it + 1 - done);
                    atomic_fetch_sub(&ACTIVE_THREADS, 1);
                    return NULL;
                }
                if (err <= POLISH_THRESH) {
                    atomic_fetch_add(&NEAR_HITS, 1);
                    int cu[MAXQ], cv[MAXQ];
                    memcpy(cu, pu, Q * sizeof(int));
                    memcpy(cv, pv, Q * sizeof(int));
                    if (polish_1swap(cu, cv, res)) {
                        report_solution(cu, cv, wa->tid, r, it, wa->beta, "RRR+1swap");
                        atomic_fetch_add(&TOTAL_ITERS, it + 1 - done);
                        atomic_fetch_sub(&ACTIVE_THREADS, 1);
                        return NULL;
                    }
                }
            }
            if ((it & 8191) == 8191) {
                atomic_fetch_add(&TOTAL_ITERS, it + 1 - done);
                done = it + 1;
            }
        }
        atomic_fetch_add(&TOTAL_ITERS, it - done);
    }
    atomic_fetch_sub(&ACTIVE_THREADS, 1);
    return NULL;
}

static int map_odd(int v) { int m = (I_MOD * v) % P_MOD; if (m < 0) m += P_MOD; return (m & 1) ? m : (m - P_MOD); }
static int mod4_sign(int v) { int r = v % 4; if (r < 0) r += 4; return (r == 1) ? 1 : -1; }

static void usage(const char *prog) {
    fprintf(stderr,
        "usage: %s -n N [-u U -r R] [-t threads=8] [-b beta=0.55] [-s seed=1]\n"
        "       [-i iters_per_restart=1000000] [-R restarts=1000000] [-T time_limit_s=0]\n"
        "       [-p (Paley double-lock, q=3 mod 4 prime)] [-o outfile] [-q (quiet)]\n", prog);
    exit(1);
}

int main(int argc, char **argv) {
    int opt;
    while ((opt = getopt(argc, argv, "n:u:r:t:b:s:i:R:T:po:qh")) != -1) {
        switch (opt) {
            case 'n': N_RUNS = atoi(optarg); break;
            case 'u': U_VAL = atoi(optarg); break;
            case 'r': R_VAL = atoi(optarg); break;
            case 't': NTHREADS = atoi(optarg); break;
            case 'b': BETA_ARG = atof(optarg); break;
            case 's': USER_SEED = strtoull(optarg, NULL, 10); break;
            case 'i': MAX_ITERS = atoll(optarg); break;
            case 'R': MAX_RESTARTS = atoi(optarg); break;
            case 'T': TIME_LIMIT = atoi(optarg); break;
            case 'p': PALEY_MODE = 1; break;
            case 'o': OUT_FILE = optarg; break;
            case 'q': QUIET = 1; break;
            default: usage(argv[0]);
        }
    }
    if (N_RUNS < 4 || (N_RUNS & 1) || ((N_RUNS * N_RUNS - 1) % 3 != 0)) {
        fprintf(stderr, "error: N must be even with 3 | (N^2 - 1) (e.g. 16, 28, 40, 52, 88)\n");
        return 1;
    }
    P_MOD = N_RUNS + 1;
    if (!is_prime(P_MOD) || (P_MOD % 4 != 1)) {
        fprintf(stderr, "error: p = N + 1 = %d must be prime and 1 (mod 4)\n", P_MOD);
        return 1;
    }
    Q = (N_RUNS - 2) / 2;
    H = (Q - 1) / 2;
    if (Q >= MAXQ) { fprintf(stderr, "error: Q=%d >= MAXQ=%d\n", Q, MAXQ); return 1; }
    if (PALEY_MODE && (!is_prime(Q) || (Q % 4 != 3))) {
        fprintf(stderr, "error: -p (Paley lock) requires q = (N-2)/2 = %d to be prime and 3 (mod 4)\n", Q);
        return 1;
    }

    int64_t C_full = 2LL * ((int64_t)N_RUNS * N_RUNS - 1) / 3;
    if (U_VAL == 0 && R_VAL == 0) {
        for (int u = 1; u < N_RUNS; u += 2) {
            int64_t r2 = C_full - (int64_t)u * u;
            if (r2 <= (int64_t)u * u) break;
            int r = (int)llround(sqrt((double)r2));
            if ((int64_t)r * r == r2 && (r & 1)) { U_VAL = u; R_VAL = r; break; }
        }
    }
    if ((int64_t)U_VAL * U_VAL + (int64_t)R_VAL * R_VAL != C_full || (U_VAL & 1) == 0 || (R_VAL & 1) == 0) {
        fprintf(stderr, "error: invalid odd border (u=%d, r=%d) for u^2+r^2 = %lld\n", U_VAL, R_VAL, (long long)C_full);
        return 1;
    }

    C_UV = (N_RUNS - 1) / 3;
    S_UV = (real_t)((double)N_RUNS * (N_RUNS - 1) / 6.0);
    POLISH_THRESH = (N_RUNS <= 40) ? 8 : ((N_RUNS <= 52) ? 16 : 48);

    I_MOD = -1;
    for (int i = 1; i < P_MOD; i++) {
        if ((i * i) % P_MOD == P_MOD - 1) {
            int chk = (i * (-R_VAL)) % P_MOD; if (chk < 0) chk += P_MOD;
            if (chk == U_VAL % P_MOD) { I_MOD = i; break; }
        }
    }
    ALPHA = -1;
    for (int a = 1; a * a < P_MOD; a++) {
        int b2 = P_MOD - a * a; int b = (int)round(sqrt((double)b2));
        if (b * b == b2) {
            if ((I_MOD * a - b) % P_MOD == 0) { ALPHA = a; BETA_G = b; break; }
            if ((I_MOD * a + b) % P_MOD == 0) { ALPHA = a; BETA_G = -b; break; }
        }
    }
    if (I_MOD < 0 || ALPHA < 0) { fprintf(stderr, "error: failed to factor p=%d in Z[i]\n", P_MOD); return 1; }

    int wx = (-R_VAL * ALPHA + U_VAL * BETA_G) / P_MOD;
    int wy = ( U_VAL * ALPHA + R_VAL * BETA_G) / P_MOD;
    W0U = (wx + wy) / 2; W0V = (wy - wx) / 2;

    int sa0 = mod4_sign(-R_VAL), sb0 = mod4_sign(U_VAL);
    int seen[512] = {0}; seen[abs(R_VAL)] = 1; seen[abs(U_VAL)] = 1;
    int nq = 0;
    for (int m = 1; m < N_RUNS; m += 2) {
        if (seen[m]) continue;
        int b = map_odd(m); seen[m] = 1; seen[abs(b)] = 1;
        int xk = (m * ALPHA + b * BETA_G) / P_MOD;
        int yk = (b * ALPHA - m * BETA_G) / P_MOD;
        QU[nq] = (xk + yk) / 2; QV[nq] = (yk - xk) / 2;
        if (PALEY_MODE) {
            int ra[4] = {m, -m, -b, b}, rb[4] = {b, -b, m, -m};
            for (int d = 0; d < 4; d++) {
                if (mod4_sign(ra[d]) == sa0 && mod4_sign(rb[d]) == sb0) {
                    int px = (ra[d] * ALPHA + rb[d] * BETA_G) / P_MOD;
                    int py = (rb[d] * ALPHA - ra[d] * BETA_G) / P_MOD;
                    PU_PAL[nq] = (px + py) / 2; PV_PAL[nq] = (py - px) / 2;
                    break;
                }
            }
        }
        nq++;
    }
    if (PALEY_MODE) {
        int is_qr[MAXQ] = {0};
        for (int t = 1; t < Q; t++) is_qr[(t * t) % Q] = 1;
        int i1 = 0, i2 = 0;
        for (int t = 1; t < Q; t++) { if (is_qr[t]) QR_POS[i1++] = t; else NQR_POS[i2++] = t; }
    }
    for (int i = 0; i < Q; i++) for (int s = 0; s <= H; s++) {
        PLUS[i][s] = (i + s) % Q; MINUS[i][s] = (i - s + Q) % Q;
    }
    for (int k = 0; k <= H; k++) for (int t = 0; t < Q; t++) {
        double ang = 2.0 * M_PI * k * t / Q;
        real_t c = (real_t)cos(ang), s = (real_t)sin(ang);
        COS_F[k][t] = c; SIN_F[k][t] = s;
        COS_I[t][k] = c; SIN_I[t][k] = s;
    }

    if (!QUIET) {
        printf("# gauss_rrr n=%d q=%d p=%d pi=(%d%+di) border=(u=%d,r=%d) w0=(%d,%d) C_uv=%lld paley=%d beta=%.2f threads=%d seed=%llu\n",
               N_RUNS, Q, P_MOD, ALPHA, BETA_G, U_VAL, R_VAL, W0U, W0V, (long long)C_UV, PALEY_MODE, BETA_ARG, NTHREADS, (unsigned long long)USER_SEED);
        fflush(stdout);
    }

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    atomic_store(&ACTIVE_THREADS, NTHREADS);
    pthread_t th[128]; warg_t wa[128];
    double betas[8] = {0.42, 0.48, 0.52, 0.58, 0.65, 0.72, 0.80, 0.90};
    for (int i = 0; i < NTHREADS; i++) {
        wa[i].tid = i; wa[i].restarts = MAX_RESTARTS;
        wa[i].beta = (BETA_ARG < 0) ? betas[i % 8] : BETA_ARG;
        pthread_create(&th[i], NULL, worker, &wa[i]);
    }

    int last_p = 0;
    while (!atomic_load(&STOP_FLAG) && atomic_load(&ACTIVE_THREADS) > 0) {
        usleep(20000);
        clock_gettime(CLOCK_MONOTONIC, &ts1);
        double dt = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
        if (TIME_LIMIT > 0 && dt >= TIME_LIMIT) { atomic_store(&STOP_FLAG, 1); break; }
        if (!QUIET && (int)dt >= last_p + 10) {
            last_p = (int)dt;
            long long it = atomic_load(&TOTAL_ITERS);
            printf("# [t=%ds] n=%d best_L1_uv=%lld near=%lld iters=%lld rate=%.2fM/s\n",
                   (int)dt, N_RUNS, (long long)atomic_load(&BEST_L1), (long long)atomic_load(&NEAR_HITS), it, it / (dt * 1e6));
            fflush(stdout);
        }
    }
    for (int i = 0; i < NTHREADS; i++) pthread_join(th[i], NULL);
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double dt = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    long long iters = atomic_load(&TOTAL_ITERS);
    printf("SUMMARY n=%d u=%d r=%d paley=%d beta=%.2f found=%d best_L1_uv=%lld near=%lld iters=%lld time=%.3fs rate=%.2fM/s\n",
           N_RUNS, U_VAL, R_VAL, PALEY_MODE, BETA_ARG, atomic_load(&FOUND),
           (long long)atomic_load(&BEST_L1), (long long)atomic_load(&NEAR_HITS), iters, dt,
           dt > 0 ? iters / (dt * 1e6) : 0.0);
    return atomic_load(&FOUND) ? 0 : 1;
}
