/* Grid designs (Section 4.1 of the paper): designs of Proposition 1 with a border of two rows in which
   b_t is the level congruent to I a_t modulo p = n + 1, where p is prime and I^2 = -1 (mod p).
   The levels are the non-zero residues modulo p, each once; lev maps a residue to its level.
   a_0 = -r, b_0 = u, I = u / (-r) mod p.  The other levels fall into quads {y, -y, lev(Iy), -lev(Iy)};
   each quad sits on two places with opposite signs.  Equations: P_a(s) + P_b(s) = -C, s = 1..h, C = u^2 + r^2.

     cc -O3 -march=native -o grid_family grid_family.c -lm
     ./grid_family n u r count              all grid designs, places up to the multipliers t -> ct (small n);
                                            prints each as a SOLUTION line and the count at the end
     ./grid_family n u r anneal secs seed T Metropolis search at temperature T (in units of 4p)

   Counts: 16 runs, borders (1,13), (13,1), (7,11), (11,7): 18 designs each among 960 arrangements;
   28 runs, border (9,21): 133 designs among 2 554 675 200 arrangements (about two minutes).
   The designs designs/olh16_14.txt and designs/olh28_26.txt are those with the smallest largest second-order
   correlation among these (grid_family.py select; at 16 runs two designs share the smallest value, and the
   one with the border (1,13) is taken).  The design designs/olh40_38.txt was found by
   ./grid_family 40 21 25 anneal 270 11 3.0   (2.6e9 moves).
   The idea of the family is due to a note of 1 December 2026 ("Gaussian factorization"). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#include <stdint.h>
static int n, q, h, p, Im, C, u0, r0;
static int lev(int x) { x %= p; if (x < 0) x += p; return (x & 1) ? x : x - p; }
static int a[64], b[64];
static long energy(void) {
    long e = 0; int y[128], z[128];
    for (int t = 0; t < q; t++) { y[t] = y[t + q] = a[t]; z[t] = z[t + q] = b[t]; }
    for (int s = 1; s <= h; s++) { long v = C; for (int t = 0; t < q; t++) v += y[t] * y[t + s] + z[t] * z[t + s]; e += labs(v); }
    return e;
}
static uint64_t rs;
static inline uint32_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (uint32_t)(rs >> 11); }
int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: grid_family n u r count | grid_family n u r anneal secs seed T\n"); return 1; }
    n = atoi(argv[1]); u0 = atoi(argv[2]); r0 = atoi(argv[3]); q = (n - 2) / 2; h = (q - 1) / 2; p = n + 1; C = u0 * u0 + r0 * r0;
    int inv = 1; for (int x = 1; x < p; x++) if (((long)x * ((-r0 % p + p) % p)) % p == 1) inv = x;
    Im = (int)(((long)((u0 % p + p) % p) * inv) % p);
    if (((long)Im * Im + 1) % p) { printf("I^2 != -1\n"); return 1; }
    int ym[32], K = 0; char used[512]; memset(used, 0, sizeof used);
    used[abs(u0)] = used[abs(r0)] = 1;
    for (int m = 1; m < n; m += 2) if (!used[m]) { int m2 = abs(lev(Im * m)); used[m] = used[m2] = 1; ym[K++] = m; }
    if (2 * K != q - 1) { printf("quads %d\n", K); return 1; }
    a[0] = -r0; b[0] = u0;
    if (!strcmp(argv[4], "count")) {
        long total = 0, cand = 0;
        for (int mask = 0; mask < (1 << K); mask++) {
            int vals[64], m = 0;
            for (int k = 0; k < K; k++) { int y = (mask >> k & 1) ? abs(lev(Im * ym[k])) : ym[k]; vals[m++] = y; vals[m++] = -y; }
            /* place 1 holds vals[0]; Heap's algorithm on the other q - 2 values */
            int N = q - 2, c[64]; memset(c, 0, sizeof c); int *v = vals + 1;
            a[1] = vals[0]; b[1] = lev(Im * a[1]);
            int i = 0;
            for (;;) {
                for (int t = 0; t < N; t++) { a[2 + t] = v[t]; b[2 + t] = lev(Im * v[t]); }
                cand++;
                if (energy() == 0) { total++; { printf("SOLUTION n=%d u=%d r=%d a=[", n, u0, r0); for (int t = 0; t < q; t++) printf("%d%s", a[t], t < q - 1 ? "," : ""); printf("] b=["); for (int t = 0; t < q; t++) printf("%d%s", b[t], t < q - 1 ? "," : ""); printf("]\n"); } }
                while (i < N && c[i] >= i) { c[i] = 0; i++; }
                if (i >= N) break;
                { int x = (i & 1) ? c[i] : 0; int tmp = v[x]; v[x] = v[i]; v[i] = tmp; }
                c[i]++; i = 0;
            }
        }
        printf("n=%d border (u,r)=(%d,%d) I=%d quads=%d: candidates %ld, solutions %ld (places up to multipliers)\n", n, u0, r0, Im, K, cand, total);
        return 0;
    }
    double secs = atof(argv[5]); rs = 88172645463325252ULL ^ (uint64_t)atol(argv[6]) * 0x9E3779B97F4A7C15ULL; double T = atof(argv[7]) * 4 * p;
    for (int k = 0; k < K; k++) { a[1 + 2 * k] = ym[k]; a[2 + 2 * k] = -ym[k]; }
    for (int t = 1; t < q; t++) { int j = 1 + rnd() % (q - 1); int tmp = a[t]; a[t] = a[j]; a[j] = tmp; }
    for (int t = 1; t < q; t++) b[t] = lev(Im * a[t]);
    long e = energy(), best = e, moves = 0, found = 0; clock_t t0 = clock();
    /* partner place of each value: find by scanning (q is small) */
    for (;;) {
        if ((moves & 0xfffff) == 0 && (double)(clock() - t0) / CLOCKS_PER_SEC > secs) break;
        moves++;
        int i = 1 + rnd() % (q - 1), j, kind = rnd() % 4, sa[2], sb[2], pi[2];
        if (kind) { j = 1 + rnd() % (q - 1); if (i == j) continue;
            int ta = a[i], tb = b[i]; a[i] = a[j]; b[i] = b[j]; a[j] = ta; b[j] = tb;
            long e2 = energy();
            if (e2 <= e || exp((e - e2) / T) * 2097152.0 > (double)(rnd() & 0x1fffff)) e = e2;
            else { ta = a[i]; tb = b[i]; a[i] = a[j]; b[i] = b[j]; a[j] = ta; b[j] = tb; }
        } else {   /* turn a quad: (a, b) -> (b, -a) on its two places */
            for (j = 1; j < q; j++) if (a[j] == -a[i]) break;
            pi[0] = i; pi[1] = j;
            for (int z = 0; z < 2; z++) { sa[z] = a[pi[z]]; sb[z] = b[pi[z]]; a[pi[z]] = sb[z]; b[pi[z]] = -sa[z]; }
            long e2 = energy();
            if (e2 <= e || exp((e - e2) / T) * 2097152.0 > (double)(rnd() & 0x1fffff)) e = e2;
            else for (int z = 0; z < 2; z++) { a[pi[z]] = sa[z]; b[pi[z]] = sb[z]; }
        }
        if (e < best) best = e;
        if (e == 0) { found++; printf("SOLUTION n=%d u=%d r=%d a=[", n, u0, r0); for (int t = 0; t < q; t++) printf("%d%s", a[t], t < q - 1 ? "," : ""); printf("] b=["); for (int t = 0; t < q; t++) printf("%d%s", b[t], t < q - 1 ? "," : ""); printf("] moves=%ld\n", moves); fflush(stdout);
            if (found >= 3) break;
            for (int t = 1; t < q; t++) { int jj = 1 + rnd() % (q - 1); int ta = a[t], tb = b[t]; a[t] = a[jj]; b[t] = b[jj]; a[jj] = ta; b[jj] = tb; } e = energy(); }
    }
    printf("n=%d (u,r)=(%d,%d) I=%d T=%s seed=%s: moves %ld, best residual %ld units of 4p, solutions %ld, %.1f s\n", n, u0, r0, Im, argv[7], argv[6], moves, best / (4 * p), found, (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
}
