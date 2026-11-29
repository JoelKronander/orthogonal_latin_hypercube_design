// Four circulant blocks (Goethals-Seidel array) with a four-row quaternion border.
// n = 4q+4 (even case, levels = odd numbers 1..n-1) or n = 4q+5 (odd case, levels 1..(n-1)/2, plus a zero row).
// Each of a,b,c,d : (q-1)/2 plus/minus pairs and one singleton; need
//   PAF_a(s)+PAF_b(s)+PAF_c(s)+PAF_d(s) = -rho  for s = 1..(q-1)/2,  rho = sum of squares of the singletons.
// usage: fc n seed [seconds]
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
#define MAXQ 64
static int q, h, n;
static long rho;
static int x[4][MAXQ];
static unsigned long long rs;
static inline unsigned long long rnd(void){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void){ return (rnd() >> 11) * (1.0/9007199254740992.0); }
static long paf[MAXQ];
static long cost(void){
  long c = 0;
  for (int s = 1; s <= h; s++){
    long t = rho;
    for (int k = 0; k < 4; k++){ int *v = x[k]; for (int i = 0; i < q; i++){ int j = i + s; if (j >= q) j -= q; t += (long)v[i]*v[j]; } }
    paf[s] = t; c += t*t;
  }
  return c;
}
int main(int argc, char **argv){
  n = atoi(argv[1]); rs = 88172645463325252ULL ^ (strtoull(argv[2],0,10)*0x9E3779B97F4A7C15ULL); for(int i=0;i<10;i++) rnd();
  double secs = argc > 3 ? atof(argv[3]) : 60;
  int odd = n & 1;
  q = odd ? (n-5)/4 : (n-4)/4; h = (q-1)/2;
  int m = 2*q+2; int lev[4*MAXQ];
  for (int i = 0; i < m; i++) lev[i] = odd ? i+1 : 2*i+1;
  long N = 0; for (int i = 0; i < m; i++) N += 2L*lev[i]*lev[i];
  if (N % (q+1)) { printf("no: N not divisible by q+1\n"); return 1; }
  rho = N/(q+1);
  // all singleton quadruples
  int (*quad)[4] = malloc(sizeof(int[4])*2000000); int nq = 0;
  for (int i = 0; i < m; i++) for (int j = i+1; j < m; j++) for (int k = j+1; k < m; k++) for (int l = k+1; l < m; l++)
    if ((long)lev[i]*lev[i]+(long)lev[j]*lev[j]+(long)lev[k]*lev[k]+(long)lev[l]*lev[l] == rho){ quad[nq][0]=i;quad[nq][1]=j;quad[nq][2]=k;quad[nq][3]=l; nq++; }
  fprintf(stderr, "n=%d q=%d eqs=%d rho=%ld singleton sets=%d\n", n, q, h, rho, nq);
  if (!nq){ printf("no singleton set\n"); return 1; }
  clock_t t0 = clock();
  long restarts = 0;
  while ((double)(clock()-t0)/CLOCKS_PER_SEC < secs){
    restarts++;
    int *Q = quad[rnd()%nq]; int used[4*MAXQ] = {0}; int rest[4*MAXQ], nr = 0;
    int sg[4]; for (int k = 0; k < 4; k++){ sg[k] = Q[k]; used[Q[k]] = 1; }
    for (int k = 3; k > 0; k--){ int j = rnd()%(k+1); int t = sg[k]; sg[k]=sg[j]; sg[j]=t; }
    for (int i = 0; i < m; i++) if (!used[i]) rest[nr++] = lev[i];
    for (int i = nr-1; i > 0; i--){ int j = rnd()%(i+1); int t = rest[i]; rest[i]=rest[j]; rest[j]=t; }
    for (int k = 0; k < 4; k++){ x[k][0] = lev[sg[k]]; for (int i = 0; i < h; i++){ x[k][1+2*i] = rest[k*h+i]; x[k][2+2*i] = -rest[k*h+i]; }
      for (int i = q-1; i > 1; i--){ int j = 1 + rnd()%i; int t = x[k][i]; x[k][i]=x[k][j]; x[k][j]=t; } }
    long c = cost(); double T = (double)rho*rho*0.05, Tend = 0.5; long steps = 400000L*q; double alpha = pow(Tend/T, 1.0/steps);
    for (long it = 0; it < steps && c; it++, T *= alpha){
      int mv = rnd()%3;
      if (mv < 2){ // swap two positions (not the singleton) inside one sequence
        int k = rnd()%4, i = 1 + rnd()%(q-1), j = 1 + rnd()%(q-1); if (i == j) continue;
        int t = x[k][i]; x[k][i]=x[k][j]; x[k][j]=t; long c2 = cost();
        if (c2 <= c || urand() < exp((c-c2)/T)) c = c2; else { t = x[k][i]; x[k][i]=x[k][j]; x[k][j]=t; }
      } else { // exchange a pair value between two sequences
        int k1 = rnd()%4, k2 = rnd()%4; if (k1 == k2) continue;
        int i = 1 + rnd()%(q-1), j = 1 + rnd()%(q-1); int v1 = abs(x[k1][i]), v2 = abs(x[k2][j]);
        for (int p = 1; p < q; p++){ if (abs(x[k1][p]) == v1) x[k1][p] = x[k1][p] > 0 ? v2 : -v2; if (abs(x[k2][p]) == v2) x[k2][p] = x[k2][p] > 0 ? v1 : -v1; }
        long c2 = cost();
        if (c2 <= c || urand() < exp((c-c2)/T)) c = c2; else {
          for (int p = 1; p < q; p++){ if (abs(x[k1][p]) == v2) x[k1][p] = x[k1][p] > 0 ? v1 : -v1; if (abs(x[k2][p]) == v1) x[k2][p] = x[k2][p] > 0 ? v2 : -v2; } }
      }
    }
    c = cost();
    if (c == 0){
      printf("{\"n\":%d,\"q\":%d,\"rho\":%ld,\"restarts\":%ld,\"seqs\":[", n, q, rho, restarts);
      for (int k = 0; k < 4; k++){ printf("["); for (int i = 0; i < q; i++) printf("%d%s", x[k][i], i<q-1?",":""); printf("]%s", k<3?",":""); }
      printf("]}\n"); return 0;
    }
  }
  printf("none after %ld restarts\n", restarts); return 2;
}
