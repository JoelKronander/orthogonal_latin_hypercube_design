// Exhaustive search for orthogonal Latin hypercubes with n runs.
//   usage: exh n kknown part nparts [skip]
// Column 1 is fixed as the levels in increasing order (any design can be brought to this form by
// reordering runs).  E = all Latin hypercube columns orthogonal to column 1, one per +/- pair, in
// lexicographic order.  Two columns of E are joined when they are orthogonal, so a design with k
// columns is column 1 plus a clique of size k-1 in E.
// For each v in E (those with index = part mod nparts; the first `skip` of them are skipped, to
// resume an interrupted run) the program lists EVERY column later than v that is orthogonal to
// column 1 and to v (meet in the middle, exact), and enumerates all cliques of size kknown-2 among
// them.  Each such clique, with column 1 and v, is a design with kknown columns; it is counted once,
// at its earliest column v, and written to list_n<n>_k<kknown>_p<part>_of_<nparts>.txt.
// For each one the program also counts the later columns orthogonal to all of it: these are the
// designs with kknown+1 columns.  If that count is 0 over all v, no design with kknown+1 columns exists.
// Levels: n odd -> -(n-1)/2..(n-1)/2 ; n even -> the odd integers -(n-1)..(n-1) (twice the centred levels).
// Compile: gcc -O3 -mavx2 -o exh exh.c        (n <= 16)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <immintrin.h>
#define MAXN 20
#define MAXB 10
typedef unsigned __int128 u128;
static uint64_t st[2];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t rnd(void){uint64_t s0=st[0],s1=st[1],r=s0+s1;s1^=s0;st[0]=rotl(s0,24)^s1^(s1<<16);st[1]=rotl(s1,37);return r;}
int n,a,b,nb; int lev[MAXN]; int base[MAXB][MAXN];
// ---------- hash table for the left half
typedef struct {u128 key; uint32_t stamp; int8_t x[9];} ent;
static ent *tab; static uint32_t cap, stampv=0;
static inline uint32_t hsh(u128 k){uint64_t x=(uint64_t)k^((uint64_t)(k>>64)*0x9E3779B97F4A7C15ULL);x^=x>>29;x*=0xBF58476D1CE4E5B9ULL;x^=x>>32;return (uint32_t)x&(cap-1);}
static inline u128 pack(const int*s){u128 k=0;for(int t=0;t<nb;t++)k=(k<<14)|(u128)(uint32_t)(s[t]+8192);return k;}
// ---------- solution store
static int8_t *sol; static long nsol,capsol; static int normalize; static long limit;
static void push(const int8_t*x){
  if(normalize){int sg=0;for(int r=n-1;r>=0&&!sg;r--)sg=x[r];if(sg<0)return;}
  if(nsol==capsol){capsol=capsol?capsol*2:1<<16;sol=realloc(sol,(size_t)capsol*16);}
  memset(sol+nsol*16,0,16);memcpy(sol+nsol*16,x,n);nsol++;}
static int items[MAXN],nit; static int8_t cur[MAXN]; static int used[MAXN];
static void left(int r,int*s){
  if(r==a){u128 k=pack(s);uint32_t h=hsh(k);while(tab[h].stamp==stampv)h=(h+1)&(cap-1);tab[h].stamp=stampv;tab[h].key=k;memcpy(tab[h].x,cur,a);return;}
  for(int i=0;i<nit;i++){if(used[i])continue;used[i]=1;int v=items[i];cur[r]=v;int s2[MAXB];for(int t=0;t<nb;t++)s2[t]=s[t]+base[t][r]*v;left(r+1,s2);used[i]=0;}}
static void right(int r,int*s){
  if(limit&&nsol>=limit)return;
  if(r==n){int ns[MAXB];for(int t=0;t<nb;t++)ns[t]=-s[t];u128 k=pack(ns);uint32_t h=hsh(k);
    while(tab[h].stamp==stampv){if(tab[h].key==k){int8_t x[MAXN];memcpy(x,tab[h].x,a);memcpy(x+a,cur+a,b);push(x);}h=(h+1)&(cap-1);}return;}
  for(int i=0;i<nit;i++){if(used[i])continue;used[i]=1;int v=items[i];cur[r]=v;int s2[MAXB];for(int t=0;t<nb;t++)s2[t]=s[t]+base[t][r]*v;right(r+1,s2);used[i]=0;}}
// enumerate columns orthogonal to the nb base columns; order = 1 -> subsets in random order, stop at first hit
static void enumerate(int random_first){
  nsol=0;int tot=0;static uint32_t *subs;static int nsubs=0;
  if(!nsubs){subs=malloc(sizeof(uint32_t)*200000);for(uint32_t m=0;m<(1u<<n);m++)if(__builtin_popcount(m)==a)subs[nsubs++]=m;}
  if(random_first)for(int i=nsubs-1;i>0;i--){int j=rnd()%(i+1);uint32_t t=subs[i];subs[i]=subs[j];subs[j]=t;}
  for(int q=0;q<nsubs;q++){uint32_t m=subs[q];int z[MAXB]={0};
    stampv++;nit=0;for(int i=0;i<n;i++)if(m>>i&1)items[nit++]=lev[i];memset(used,0,sizeof used);left(0,z);
    nit=0;for(int i=0;i<n;i++)if(!(m>>i&1))items[nit++]=lev[i];memset(used,0,sizeof used);right(a,z);
    if(random_first&&nsol>0)return; if(limit&&nsol>=limit)return; (void)tot;}
}
static int16_t *sol16;
static inline int dot16w(const int16_t*x,const int16_t*y){__m256i p=_mm256_madd_epi16(_mm256_loadu_si256((const __m256i*)x),_mm256_loadu_si256((const __m256i*)y));
  __m128i s=_mm_add_epi32(_mm256_castsi256_si128(p),_mm256_extracti128_si256(p,1));s=_mm_hadd_epi32(s,s);s=_mm_hadd_epi32(s,s);return _mm_cvtsi128_si32(s);}

// ---------- exhaustive search: every clique is found at its smallest vertex
static int **adj,*deg; static long cnt6=0,cnt7=0; static int clique[16]; static int saved[16]; static int have7=0;
static int KS; static FILE*fd; static int8_t *Ecur;   // clique size (among later neighbours) that corresponds to the known column count
static void rec(int depth,int*cand,int nc){
  if(depth==KS){cnt6++; if(fd){for(int r=0;r<n;r++)fprintf(fd,"%d ",Ecur[r]);for(int c=0;c<KS;c++)for(int r=0;r<n;r++)fprintf(fd,"%d ",sol[(long)clique[c]*16+r]);fprintf(fd,"\n");fflush(fd);} if(nc>0){cnt7+=nc; if(!have7){memcpy(saved,clique,sizeof(int)*KS);saved[KS]=cand[0];have7=1;}} return;}
  if(nc<KS-depth)return;
  for(int i=0;i<nc;i++){int v=cand[i];clique[depth]=v;
    int *nw=malloc(sizeof(int)*(nc-i+1));int m=0;int p=0;
    for(int q=i+1;q<nc;q++){int u=cand[q];while(p<deg[v]&&adj[v][p]<u)p++;if(p<deg[v]&&adj[v][p]==u)nw[m++]=u;}
    rec(depth+1,nw,m);free(nw);}
}
static int lexcmp(const void*x,const void*y){const int8_t*a=x,*b=y;for(int r=0;r<16;r++){if(a[r]!=b[r])return a[r]<b[r]?-1:1;}return 0;}
int main(int argc,char**argv){
  n=atoi(argv[1]);int kknown=atoi(argv[2]);int part=atoi(argv[3]);int nparts=atoi(argv[4]);
  // kknown = number of columns already known to exist; we count designs with kknown columns and look for kknown+1
  KS=kknown-2;                      // c1 + smallest vertex v + KS later neighbours = kknown columns
  a=n/2;b=n-a; if(n%2){int h=(n-1)/2;for(int i=0;i<n;i++)lev[i]=i-h;}else for(int i=0;i<n;i++)lev[i]=2*i-(n-1);
  st[0]=12345;st[1]=67890;
  cap=1;long fa=1;for(int i=2;i<=a;i++)fa*=i;while(cap<2*fa)cap<<=1;tab=calloc(cap,sizeof(ent));
  clock_t t0=clock(); {char fn[64];sprintf(fn,"list_n%d_k%d_p%d_of_%d.txt",n,kknown,part,nparts);fd=fopen(fn,"w");}
  for(int r=0;r<n;r++)base[0][r]=lev[r];
  nb=1;normalize=1;limit=0;enumerate(0);
  long NE=nsol;int8_t *E=malloc((size_t)NE*16);memcpy(E,sol,(size_t)NE*16);qsort(E,NE,16,lexcmp);
  fprintf(stderr,"n=%d: %ld columns orthogonal to the sorted column (one per +/- pair)\n",n,NE);
  long done=0,maxE=0;double edges=0;
  long skip=argc>5?atol(argv[5]):0; done=skip;
  for(long v=part+skip*(long)nparts;v<NE;v+=nparts){
    for(int r=0;r<n;r++)base[1][r]=E[v*16+r];
    nb=2;normalize=1;limit=0;enumerate(0);
    // keep only columns after v in the fixed order
    long m=0;for(long i=0;i<nsol;i++)if(lexcmp(sol+i*16,E+v*16)>0){if(i!=m)memcpy(sol+m*16,sol+i*16,16);m++;}
    long Ev=m;if(Ev>maxE)maxE=Ev;
    sol16=malloc((size_t)(Ev?Ev:1)*32);for(long i=0;i<Ev;i++)for(int r=0;r<16;r++)sol16[i*16+r]=sol[i*16+r];
    adj=malloc(sizeof(int*)*(Ev?Ev:1));deg=calloc(Ev?Ev:1,sizeof(int));int *tmp=malloc(sizeof(int)*(Ev?Ev:1));
    for(long i=0;i<Ev;i++){int d=0;const int16_t*xi=sol16+i*16;for(long j=i+1;j<Ev;j++)if(dot16w(xi,sol16+j*16)==0)tmp[d++]=(int)j;adj[i]=malloc(sizeof(int)*(d?d:1));memcpy(adj[i],tmp,sizeof(int)*d);deg[i]=d;edges+=d;}
    free(tmp);
    int had=have7; Ecur=E+v*16;
    int *all=malloc(sizeof(int)*(Ev?Ev:1));for(long i=0;i<Ev;i++)all[i]=(int)i;rec(0,all,(int)Ev);free(all);
    if(have7&&!had){
      printf("FOUND n=%d k=%d (smallest vertex index %ld)\n",n,kknown+1,v);
      for(int r=0;r<n;r++){printf("%d %d ",lev[r],E[v*16+r]);for(int c=0;c<=KS;c++)printf("%d ",sol[(long)saved[c]*16+r]);printf("\n");}
      fflush(stdout);}
    for(long i=0;i<Ev;i++)free(adj[i]);free(adj);free(deg);free(sol16);
    done++;
    if(done%20000==0){fprintf(stderr,"part %d/%d: %ld of %ld vertices done, %ld designs with %d columns, %ld with %d   [%.0fs]\n",part,nparts,done,(NE-part+nparts-1)/nparts,cnt6,kknown,cnt7,kknown+1,(double)(clock()-t0)/CLOCKS_PER_SEC);}
  }
  printf("RESULT n=%d part %d/%d: vertices_total=%ld processed=%ld max_later_columns=%ld designs_with_%d_columns=%ld extensions_to_%d_columns=%ld cpu=%.0fs\n",
         n,part,nparts,NE,done,maxE,kknown,cnt6,kknown+1,cnt7,(double)(clock()-t0)/CLOCKS_PER_SEC);
  return 0;
}
