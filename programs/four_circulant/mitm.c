// Meet-in-the-middle (four-list) search for arrangements of four sequences a,b,c,d of length q with
//   PAF_a(s)+PAF_b(s)+PAF_c(s)+PAF_d(s) = -rho   for s = 1..floor(q/2).
// The value multiset of each sequence is fixed (read from the spec file); only the order is searched.
// spec file:  q rho  then four lines of q integers.
// usage: mitm spec L m1 seed [trials]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXQ 40
#define MAXD 6
static int q, d, dp, m1, m2;
static long rho;
static int val[4][MAXQ];
typedef struct { int32_t p[MAXD]; uint32_t id; } ent;
typedef struct { int32_t r[MAXD]; uint32_t ia, ib; } pr;
static uint64_t base;
static void arrange(int k, uint32_t id, int *x){
  uint64_t s = base ^ ((uint64_t)(k+1) << 56) ^ ((uint64_t)id * 0x9E3779B97F4A7C15ULL); if (!s) s = 1;
  for (int i = 0; i < 6; i++){ s ^= s << 13; s ^= s >> 7; s ^= s << 17; }
  for (int i = 0; i < q; i++) x[i] = val[k][i];
  for (int i = q-1; i > 1; i--){ s ^= s << 13; s ^= s >> 7; s ^= s << 17; int j = 1 + (int)((s >> 20) % (uint64_t)i); int t = x[i]; x[i] = x[j]; x[j] = t; }
}
static void paf(const int *x, int32_t *p, int upto){
  for (int s = 1; s <= upto; s++){ long t = 0; for (int i = 0; i < q; i++){ int j = i+s; if (j >= q) j -= q; t += (long)x[i]*x[j]; } p[s-1] = (int32_t)t; }
}
static int cmp_ent(const void *A, const void *B){ const ent *a = A, *b = B; for (int i = 0; i < m1; i++){ if (a->p[i] < b->p[i]) return -1; if (a->p[i] > b->p[i]) return 1; } return 0; }
static int cmp_pr(const void *A, const void *B){ const pr *a = A, *b = B; for (int i = 0; i < m2; i++){ if (a->r[i] < b->r[i]) return -1; if (a->r[i] > b->r[i]) return 1; } return 0; }
static long lower_ent(const ent *L, long n, const int32_t *key){ long lo = 0, hi = n; while (lo < hi){ long mid = (lo+hi)/2; int c = 0; for (int i = 0; i < m1; i++){ if (L[mid].p[i] < key[i]) { c = -1; break; } if (L[mid].p[i] > key[i]) { c = 1; break; } } if (c < 0) lo = mid+1; else hi = mid; } return lo; }
static int eq_ent(const ent *e, const int32_t *key){ for (int i = 0; i < m1; i++) if (e->p[i] != key[i]) return 0; return 1; }
static long lower_pr(const pr *L, long n, const int32_t *key){ long lo = 0, hi = n; while (lo < hi){ long mid = (lo+hi)/2; int c = 0; for (int i = 0; i < m2; i++){ if (L[mid].r[i] < key[i]) { c = -1; break; } if (L[mid].r[i] > key[i]) { c = 1; break; } } if (c < 0) lo = mid+1; else hi = mid; } return lo; }
int main(int argc, char **argv){
  FILE *f = fopen(argv[1], "r"); if (!f) return 9;
  if (fscanf(f, "%d %ld", &q, &rho) != 2) return 9;
  for (int k = 0; k < 4; k++) for (int i = 0; i < q; i++) if (fscanf(f, "%d", &val[k][i]) != 1) return 9;
  fclose(f);
  long L = atol(argv[2]); m1 = atoi(argv[3]); base = strtoull(argv[4], 0, 10) * 0xD1B54A32D192ED03ULL + 12345;
  int trials = argc > 5 ? atoi(argv[5]) : 20;
  d = q/2; dp = d-1; m2 = dp - m1; if (m2 < 1 || m1 < 1) { fprintf(stderr, "bad split\n"); return 9; }
  ent *Ls[4];
  for (int k = 0; k < 4; k++){
    Ls[k] = malloc(sizeof(ent)*L); if (!Ls[k]) { fprintf(stderr, "no memory\n"); return 9; }
    int x[MAXQ];
    for (long i = 0; i < L; i++){ arrange(k, (uint32_t)i, x); paf(x, Ls[k][i].p, dp); Ls[k][i].id = (uint32_t)i; }
  }
  qsort(Ls[1], L, sizeof(ent), cmp_ent); qsort(Ls[3], L, sizeof(ent), cmp_ent);
  fprintf(stderr, "q=%d eqs=%d (matching on %d+%d) rho=%ld L=%ld lists ready\n", q, d, m1, m2, rho, L);
  long cap = 20000000; pr *Lab = malloc(sizeof(pr)*cap); if (!Lab) return 9;
  uint64_t rs = base | 1;
  for (int tr = 0; tr < trials; tr++){
    rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; long ia0 = (long)((rs >> 11) % (uint64_t)L);
    rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; long ib0 = (long)((rs >> 11) % (uint64_t)L);
    int32_t tau[MAXD], key[MAXD];
    for (int i = 0; i < m1; i++) tau[i] = Ls[0][ia0].p[i] + Ls[1][ib0].p[i];
    long nab = 0;
    for (long i = 0; i < L && nab < cap; i++){
      const ent *a = &Ls[0][i]; for (int t = 0; t < m1; t++) key[t] = tau[t] - a->p[t];
      for (long j = lower_ent(Ls[1], L, key); j < L && eq_ent(&Ls[1][j], key) && nab < cap; j++){
        const ent *b = &Ls[1][j]; pr *e = &Lab[nab++]; e->ia = a->id; e->ib = b->id;
        for (int t = 0; t < m2; t++) e->r[t] = a->p[m1+t] + b->p[m1+t];
      }
    }
    qsort(Lab, nab, sizeof(pr), cmp_pr);
    long ncd = 0;
    for (long i = 0; i < L; i++){
      const ent *c = &Ls[2][i]; for (int t = 0; t < m1; t++) key[t] = (int32_t)(-rho) - tau[t] - c->p[t];
      for (long j = lower_ent(Ls[3], L, key); j < L && eq_ent(&Ls[3][j], key); j++){
        const ent *dd = &Ls[3][j]; ncd++; int32_t need[MAXD];
        for (int t = 0; t < m2; t++) need[t] = (int32_t)(-rho) - c->p[m1+t] - dd->p[m1+t];
        long h = lower_pr(Lab, nab, need);
        if (h < nab){ int ok = 1; for (int t = 0; t < m2; t++) if (Lab[h].r[t] != need[t]) ok = 0;
          if (ok){
            int x[4][MAXQ]; arrange(0, Lab[h].ia, x[0]); arrange(1, Lab[h].ib, x[1]); arrange(2, c->id, x[2]); arrange(3, dd->id, x[3]);
            int good = 1; int32_t p[4][MAXD];
            for (int k = 0; k < 4; k++) paf(x[k], p[k], d);
            for (int s = 0; s < d; s++) if ((long)p[0][s]+p[1][s]+p[2][s]+p[3][s] != -rho) good = 0;
            if (good){
              printf("{\"q\":%d,\"rho\":%ld,\"seqs\":[", q, rho);
              for (int k = 0; k < 4; k++){ printf("["); for (int i2 = 0; i2 < q; i2++) printf("%d%s", x[k][i2], i2<q-1?",":""); printf("]%s", k<3?",":""); }
              printf("]}\n"); fprintf(stderr, "trial %d: pairs ab=%ld cd=%ld -> solution\n", tr, nab, ncd); return 0;
            }
          }
        }
      }
    }
    fprintf(stderr, "trial %d: pairs ab=%ld cd=%ld, no solution\n", tr, nab, ncd);
  }
  printf("none\n"); return 2;
}
