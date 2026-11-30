// brute.c -- reference count for sieve.c: the same split, plain meet in the middle over ALL arrangements.
// Counts the pairs (a, b) with a[1] < a[q-1], b[1] < b[q-1] and P_a(s) + P_b(s) = -(u^2+r^2) for all s.
// Only for n = 16 and n = 28.   Build: cc -O3 -DN=28 -o brute28 brute.c -lm ;  run: ./brute28 <seed>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#ifndef N
#define N 28
#endif
#define Q ((N - 2) / 2)
#define H ((Q - 1) / 2)
#define NP (Q - 1)
static inline uint64_t mix(uint64_t z) {
    z += 0x9E3779B97F4A7C15ULL;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static int U, R, Tneg, nb, bu[64], br[64], va[NP], vb[NP];
static uint64_t *tab, mask; static int wb;
static uint64_t count, stored;
static int mode, cur[Q + H], used[NP]; static const int *vals; static int x0;
static uint64_t *tab2, *cnt2, mask2 = (1 << 22) - 1, pairs;
static uint64_t keyhash(const int *a, int isb) {
    uint64_t h = 0;
    for (int s = 1; s <= H; s++) { int p = 0; for (int t = 0; t < Q; t++) p += a[t] * a[t + s]; h = mix(h ^ (uint64_t)(uint32_t)(isb ? Tneg - p : p)); }
    return h ? h : 1;
}
static void rec(int t) {
    if (t == Q) {
        if (cur[1] > cur[Q - 1]) return;
        for (int i = 0; i < H; i++) cur[Q + i] = cur[i];
        uint64_t h = keyhash(cur, mode == 1), i = h >> (64 - wb);
        if (mode == 0) { while (tab[i] && tab[i] != h) i = (i + 1) & mask; if (!tab[i]) { tab[i] = h; stored++; } }
        else if (mode == 1) {
            while (tab[i]) {
                if (tab[i] == h) { count++; uint64_t j = h & mask2; while (tab2[j] && tab2[j] != h) j = (j + 1) & mask2; tab2[j] = h; cnt2[j]++; break; }
                i = (i + 1) & mask;
            }
        } else { uint64_t j = h & mask2; while (tab2[j]) { if (tab2[j] == h) { pairs += cnt2[j]; break; } j = (j + 1) & mask2; } }
        return;
    }
    for (int k = 0; k < NP; k++) if (!used[k]) { used[k] = 1; cur[t] = vals[k]; rec(t + 1); used[k] = 0; }
}
int main(int argc, char **argv) {
    uint64_t seed = argc > 1 ? strtoull(argv[1], NULL, 10) : 1;
    int T = 2 * (N * N - 1) / 3;
    for (int u = 1; u < N; u += 2) for (int r = -(N - 1); r < N; r += 2) if (u * u + r * r == T) { bu[nb] = u; br[nb] = r; nb++; }
    uint64_t s = mix(seed ^ 0x51ED27ULL); int i = (int)(s % (uint64_t)nb); s = mix(s);
    int v[Q + 1], m = 0; U = bu[i]; R = br[i]; Tneg = -(U * U + R * R);
    for (int x = 1; x < N; x += 2) if (x != U && x != abs(R)) v[m++] = x;
    for (int k = m - 1; k > 0; k--) { s = mix(s); int j = (int)(s % (uint64_t)(k + 1)); int t = v[k]; v[k] = v[j]; v[j] = t; }
    for (int k = 0; k < H; k++) { va[2 * k] = v[k]; va[2 * k + 1] = -v[k]; vb[2 * k] = v[H + k]; vb[2 * k + 1] = -v[H + k]; }
    double tot = 1; for (int k = 2; k <= NP; k++) tot *= k;
    wb = 4; while ((double)((uint64_t)1 << wb) < tot) wb++;          // at least twice the number of stored keys
    mask = ((uint64_t)1 << wb) - 1; tab = calloc((size_t)1 << wb, 8);
    tab2 = calloc(mask2 + 1, 8); cnt2 = calloc(mask2 + 1, 8);
    if (!tab) { fprintf(stderr, "no memory\n"); return 1; }
    mode = 0; vals = va; x0 = -R; cur[0] = x0; rec(1);
    mode = 1; vals = vb; x0 = U; cur[0] = x0; rec(1);
    mode = 2; vals = va; x0 = -R; cur[0] = x0; rec(1);
    printf("n=%d seed=%llu u=%d r=%d: different keys of a %llu, arrangements of b with a partner %llu, PAIRS %llu\n",
           N, (unsigned long long)seed, U, R, (unsigned long long)stored, (unsigned long long)count, (unsigned long long)pairs);
    return 0;
}
