// solve_exact_triples.c -- Exact 2-signing partition + MITM solver for weighted complementary
// triples (x1, x2, x3) with weights {1, 2, ..., 2^(m-1)} and P_x1(s)+P_x2(s)+P_x3(s) = 0.
//
// Modes:
//   cyclic = 0: Aperiodic length L. Uses exact 2-signing (x(1), x(-1)) parity split + MITM.
//               Proves non-existence of aperiodic real triples for m = 6 and m = 10 (multi = 0),
//               and finds T(7), T(11) in milliseconds.
//   cyclic = 1: Cyclic mod d (odd divisor of 2^(m-2) - 1). Uses all 1-signing partitions + MITM.
//               Finds cyclic mod-5 triples T_5(10) for m = 10 in < 0.01s.
//
// Compile: cc -O3 -march=native -Wall -Wextra -o solve_exact_triples solve_exact_triples.c -lm
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define MAXM 20
#define MAXL 32

typedef struct {
    uint32_t m0, m1, m2;
    uint32_t sgn0, sgn1, sgn2;
    int64_t s0, s1, s2;
} sol_t;

static sol_t *SOLS = NULL;
static size_t NSOLS = 0, CAPSOLS = 0;
static int M_BITS = 11;
static int64_t TARGET = 0;
static int64_t SKIPPED = 0;

static void add_sol(uint32_t m0, uint32_t m1, uint32_t m2,
                    uint32_t g0, uint32_t g1, uint32_t g2,
                    int64_t s0, int64_t s1, int64_t s2) {
    if (m2) {
        int low = __builtin_ctz(m2);
        if (!((g2 >> low) & 1U)) { g2 ^= m2; s2 = -s2; }
    }
    if (NSOLS == CAPSOLS) {
        CAPSOLS = CAPSOLS ? CAPSOLS * 2 : 65536;
        SOLS = realloc(SOLS, CAPSOLS * sizeof(sol_t));
    }
    SOLS[NSOLS++] = (sol_t){m0, m1, m2, g0, g1, g2, s0, s1, s2};
}

// 2-adic constraints mod 16: 1 in B0 (+1 WLOG), 2 in B1 (+2 WLOG), 4 not in B0.
static void dfs_part(int k, int64_t s0, int64_t s1, int64_t s2,
                     uint32_t m0, uint32_t m1, uint32_t m2,
                     uint32_t g0, uint32_t g1, uint32_t g2) {
    if (k < 2) {
        if (s0 * s0 + s1 * s1 + s2 * s2 == TARGET) add_sol(m0, m1, m2, g0, g1, g2, s0, s1, s2);
        return;
    }
    int64_t rem = (1LL << (k + 1)) - 4;
    int64_t a0 = s0 < 0 ? -s0 : s0;
    int64_t a1 = s1 < 0 ? -s1 : s1;
    int64_t a2 = s2 < 0 ? -s2 : s2;
    int64_t mx = a0 > a1 ? (a0 > a2 ? a0 : a2) : (a1 > a2 ? a1 : a2);
    if ((mx + rem) * (mx + rem) + (a0 * a0 + a1 * a1 + a2 * a2 - mx * mx) < TARGET) return;
    int64_t sum_a = a0 + a1 + a2;
    if (sum_a > rem) {
        int64_t l0 = a0 > rem ? a0 - rem : 0;
        int64_t l1 = a1 > rem ? a1 - rem : 0;
        int64_t l2 = a2 > rem ? a2 - rem : 0;
        if (l0 * l0 + l1 * l1 + l2 * l2 > TARGET) return;
        int64_t d = sum_a - rem;
        if (d * d > 3 * TARGET) return;
    }
    int64_t w = 1LL << k;
    uint32_t bit = 1U << k;
    if (k != 2) {
        dfs_part(k - 1, s0 + w, s1, s2, m0 | bit, m1, m2, g0 | bit, g1, g2);
        dfs_part(k - 1, s0 - w, s1, s2, m0 | bit, m1, m2, g0, g1, g2);
    }
    dfs_part(k - 1, s0, s1 + w, s2, m0, m1 | bit, m2, g0, g1 | bit, g2);
    dfs_part(k - 1, s0, s1 - w, s2, m0, m1 | bit, m2, g0, g1, g2);
    dfs_part(k - 1, s0, s1, s2 + w, m0, m1, m2 | bit, g0, g1, g2 | bit);
    dfs_part(k - 1, s0, s1, s2 - w, m0, m1, m2 | bit, g0, g1, g2);
}

static int cmp_sol(const void *a, const void *b) {
    const sol_t *x = (const sol_t *)a, *y = (const sol_t *)b;
    if (x->m0 != y->m0) return x->m0 < y->m0 ? -1 : 1;
    if (x->m1 != y->m1) return x->m1 < y->m1 ? -1 : 1;
    if (x->m2 != y->m2) return x->m2 < y->m2 ? -1 : 1;
    if (x->sgn0 != y->sgn0) return x->sgn0 < y->sgn0 ? -1 : 1;
    if (x->sgn1 != y->sgn1) return x->sgn1 < y->sgn1 ? -1 : 1;
    if (x->sgn2 != y->sgn2) return x->sgn2 < y->sgn2 ? -1 : 1;
    return 0;
}

typedef struct {
    int64_t paf[MAXL];
    uint8_t pos[MAXM];
} blk_entry_t;

typedef struct {
    int n;
    int64_t w[MAXM];
    int par[MAXM];
} blk_spec_t;

typedef struct {
    const blk_spec_t *sp;
    int L, cyclic, max_out, count, npaf;
    blk_entry_t *out;
    int used[MAXL];
    uint8_t cur_pos[MAXM];
} enum_ctx_t;

static void enum_rec(enum_ctx_t *ctx, int idx, int min_p) {
    if (ctx->count >= ctx->max_out) return;
    if (idx == ctx->sp->n) {
        if (!ctx->cyclic && ctx->sp->n > 0 && min_p >= 2) return;
        blk_entry_t *e = &ctx->out[ctx->count++];
        memset(e->paf, 0, sizeof(int64_t) * (size_t)(ctx->npaf + 1));
        for (int i = 0; i < ctx->sp->n; i++) e->pos[i] = ctx->cur_pos[i];
        if (ctx->cyclic) {
            int d = ctx->L;
            for (int i = 0; i < ctx->sp->n; i++) {
                for (int j = i + 1; j < ctx->sp->n; j++) {
                    int diff = (int)ctx->cur_pos[i] - (int)ctx->cur_pos[j];
                    if (diff < 0) diff += d;
                    int s = (diff <= d - diff) ? diff : (d - diff);
                    e->paf[s] += ctx->sp->w[i] * ctx->sp->w[j];
                }
            }
        } else {
            for (int i = 0; i < ctx->sp->n; i++) {
                for (int j = i + 1; j < ctx->sp->n; j++) {
                    int s = (int)ctx->cur_pos[i] - (int)ctx->cur_pos[j];
                    if (s < 0) s = -s;
                    e->paf[s] += ctx->sp->w[i] * ctx->sp->w[j];
                }
            }
        }
        return;
    }
    if (ctx->cyclic) {
        if (idx == 0) {
            ctx->used[0] = 1;
            ctx->cur_pos[0] = 0;
            enum_rec(ctx, 1, 0);
            ctx->used[0] = 0;
            return;
        }
        for (int t = 1; t < ctx->L; t++) {
            if (ctx->used[t]) continue;
            ctx->used[t] = 1;
            ctx->cur_pos[idx] = (uint8_t)t;
            enum_rec(ctx, idx + 1, 0);
            ctx->used[t] = 0;
        }
    } else {
        int p = ctx->sp->par[idx];
        for (int t = p; t < ctx->L; t += 2) {
            if (ctx->used[t]) continue;
            ctx->used[t] = 1;
            ctx->cur_pos[idx] = (uint8_t)t;
            enum_rec(ctx, idx + 1, t < min_p ? t : min_p);
            ctx->used[t] = 0;
        }
    }
}

static int enum_block(const blk_spec_t *sp, int L, int cyclic, blk_entry_t *out, int max_out) {
    enum_ctx_t ctx;
    ctx.sp = sp; ctx.L = L; ctx.cyclic = cyclic; ctx.max_out = max_out; ctx.count = 0;
    ctx.npaf = cyclic ? (L / 2) : (L - 1);
    ctx.out = out;
    memset(ctx.used, 0, sizeof(ctx.used));
    enum_rec(&ctx, 0, L);
    return ctx.count;
}

static uint64_t hash_paf(const int64_t *paf, int npaf) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (int s = 1; s <= npaf; s++) {
        h ^= (uint64_t)paf[s];
        h *= 0x100000001b3ULL;
    }
    return h;
}

static int solve_assignment(const blk_spec_t sp[3], int L, int cyclic, int *found_total) {
    int npaf = cyclic ? (L / 2) : (L - 1);
    int64_t est[3];
    for (int b = 0; b < 3; b++) {
        if (cyclic) {
            if (sp[b].n > L) return 0;
            int64_t c = 1;
            for (int i = 1; i < sp[b].n; i++) {
                c *= (L - i);
                if (c > 10000000LL) break;
            }
            est[b] = c;
        } else {
            int n_even = (L + 1) / 2, n_odd = L / 2;
            int ce = 0, co = 0;
            for (int i = 0; i < sp[b].n; i++) if (sp[b].par[i] == 0) ce++; else co++;
            if (ce > n_even || co > n_odd) return 0;
            int64_t c = 1;
            for (int i = 0; i < ce; i++) { c *= (n_even - i); if (c > 10000000LL) break; }
            for (int i = 0; i < co; i++) { c *= (n_odd - i); if (c > 10000000LL) break; }
            est[b] = c;
        }
    }
    int ord[3] = {0, 1, 2};
    if (est[ord[0]] > est[ord[1]]) { int t = ord[0]; ord[0] = ord[1]; ord[1] = t; }
    if (est[ord[1]] > est[ord[2]]) { int t = ord[1]; ord[1] = ord[2]; ord[2] = t; }
    if (est[ord[0]] > est[ord[1]]) { int t = ord[0]; ord[0] = ord[1]; ord[1] = t; }

    int b0 = ord[0], b1 = ord[1], b2 = ord[2];
    if (est[b2] > 2000000LL || est[b0] * est[b1] > 50000000LL) {
        SKIPPED++;
        return 0;
    }

    blk_entry_t *e0 = malloc(sizeof(blk_entry_t) * (size_t)(est[b0] + 1));
    blk_entry_t *e1 = malloc(sizeof(blk_entry_t) * (size_t)(est[b1] + 1));
    blk_entry_t *e2 = malloc(sizeof(blk_entry_t) * (size_t)(est[b2] + 1));
    int n0 = enum_block(&sp[b0], L, cyclic, e0, (int)est[b0] + 1);
    int n1 = enum_block(&sp[b1], L, cyclic, e1, (int)est[b1] + 1);
    int n2 = enum_block(&sp[b2], L, cyclic, e2, (int)est[b2] + 1);

    size_t hsz = 1;
    while (hsz < (size_t)n2 * 3 + 16) hsz <<= 1;
    int *ht = malloc(hsz * sizeof(int));
    memset(ht, -1, hsz * sizeof(int));
    size_t hmask = hsz - 1;
    for (int i = 0; i < n2; i++) {
        size_t slot = hash_paf(e2[i].paf, npaf) & hmask;
        while (ht[slot] != -1) slot = (slot + 1) & hmask;
        ht[slot] = i;
    }

    int hit = 0;
    int64_t need[MAXL];
    for (int i = 0; i < n0 && !hit; i++) {
        for (int j = 0; j < n1 && !hit; j++) {
            for (int s = 1; s <= npaf; s++) need[s] = -(e0[i].paf[s] + e1[j].paf[s]);
            size_t slot = hash_paf(need, npaf) & hmask;
            while (ht[slot] != -1) {
                int k = ht[slot];
                int ok = 1;
                for (int s = 1; s <= npaf; s++) {
                    if (e2[k].paf[s] != need[s]) { ok = 0; break; }
                }
                if (ok) {
                    hit = 1;
                    (*found_total)++;
                    const blk_entry_t *res[3];
                    res[b0] = &e0[i]; res[b1] = &e1[j]; res[b2] = &e2[k];
                    printf("FOUND! m=%d %s=%d (n=%lld, k=%lld)\n",
                           M_BITS, cyclic ? "cyclic_d" : "L", L, 1LL << M_BITS, (1LL << M_BITS) - 4);
                    for (int b = 0; b < 3; b++) {
                        printf("  x%d = {", b + 1);
                        for (int idx = 0; idx < sp[b].n; idx++) {
                            printf("%s%d: %lld", idx ? ", " : "", (int)res[b]->pos[idx], (long long)sp[b].w[idx]);
                        }
                        printf("}\n");
                    }
                    fflush(stdout);
                    break;
                }
                slot = (slot + 1) & hmask;
            }
        }
    }
    free(ht); free(e0); free(e1); free(e2);
    return hit;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s m L cyclic(0|1) [max_hits=3]\n", argv[0]);
        return 1;
    }
    M_BITS = atoi(argv[1]);
    int L = atoi(argv[2]);
    int cyclic = atoi(argv[3]);
    int max_hits = (argc > 4) ? atoi(argv[4]) : 3;
    TARGET = ((1LL << (2 * M_BITS)) - 1) / 3;

    dfs_part(M_BITS - 1, 1, 2, 0, 1, 2, 0, 1, 2, 0);
    qsort(SOLS, NSOLS, sizeof(sol_t), cmp_sol);
    size_t u = 0;
    for (size_t i = 0; i < NSOLS; i++) {
        if (i == 0 || cmp_sol(&SOLS[i], &SOLS[u - 1]) != 0) SOLS[u++] = SOLS[i];
    }
    NSOLS = u;

    int n_parts = 0, n_multi = 0, found = 0;
    if (cyclic) {
        for (size_t a = 0; a < NSOLS && found < max_hits; a++) {
            uint32_t masks[3] = {SOLS[a].m0, SOLS[a].m1, SOLS[a].m2};
            uint32_t ga[3] = {SOLS[a].sgn0, SOLS[a].sgn1, SOLS[a].sgn2};
            blk_spec_t sp[3];
            for (int blk = 0; blk < 3; blk++) {
                sp[blk].n = 0;
                for (int k = 0; k < M_BITS; k++) {
                    if ((masks[blk] >> k) & 1U) {
                        int idx = sp[blk].n++;
                        int64_t w = 1LL << k;
                        sp[blk].w[idx] = ((ga[blk] >> k) & 1U) ? w : -w;
                        sp[blk].par[idx] = -1;
                    }
                }
            }
            solve_assignment(sp, L, 1, &found);
        }
    } else {
        size_t i = 0;
        while (i < NSOLS && found < max_hits) {
            size_t j = i + 1;
            while (j < NSOLS && SOLS[j].m0 == SOLS[i].m0 && SOLS[j].m1 == SOLS[i].m1 && SOLS[j].m2 == SOLS[i].m2) j++;
            n_parts++;
            if (j - i >= 2) {
                n_multi++;
                uint32_t masks[3] = {SOLS[i].m0, SOLS[i].m1, SOLS[i].m2};
                for (size_t a = i; a < j && found < max_hits; a++) {
                    for (size_t b = a; b < j && found < max_hits; b++) {
                        for (int flip = 0; flip < 8 && found < max_hits; flip++) {
                            if (a == b && flip == 0) continue;
                            uint32_t ga[3] = {SOLS[a].sgn0, SOLS[a].sgn1, SOLS[a].sgn2};
                            uint32_t gb[3] = {SOLS[b].sgn0, SOLS[b].sgn1, SOLS[b].sgn2};
                            for (int blk = 0; blk < 3; blk++) if ((flip >> blk) & 1) gb[blk] ^= masks[blk];
                            blk_spec_t sp[3];
                            int any_odd = 0;
                            for (int blk = 0; blk < 3; blk++) {
                                sp[blk].n = 0;
                                uint32_t diff = (ga[blk] ^ gb[blk]) & masks[blk];
                                if (diff && diff != masks[blk]) any_odd = 1;
                                for (int k = 0; k < M_BITS; k++) {
                                    if ((masks[blk] >> k) & 1U) {
                                        int idx = sp[blk].n++;
                                        int64_t w = 1LL << k;
                                        sp[blk].w[idx] = ((ga[blk] >> k) & 1U) ? w : -w;
                                        sp[blk].par[idx] = (int)((diff >> k) & 1U);
                                    }
                                }
                            }
                            if (!any_odd) continue;
                            solve_assignment(sp, L, 0, &found);
                        }
                    }
                }
            }
            i = j;
        }
    }
    printf("DONE m=%d %s=%d: total_sols=%zu parts=%d multi=%d skipped=%lld found=%d\n",
           M_BITS, cyclic ? "cyclic_d" : "L", L, NSOLS, n_parts, n_multi, (long long)SKIPPED, found);
    free(SOLS);
    return found ? 0 : 1;
}
