// Orthogonal Latin hypercubes by exact extension + clique search.
//   usage: ext n nbase textra maxbases seed
// 1. Build a random base of nbase mutually orthogonal columns (column 1 = sorted levels).
// 2. Enumerate EVERY Latin-hypercube column orthogonal to all base columns (meet in the middle,
//    exact), keeping one of each +/- pair.
// 3. Join two such columns when they are orthogonal to each other and look for textra columns that
//    are pairwise joined.  Base + clique = orthogonal Latin hypercube with nbase+textra columns.
// Levels: n odd -> -(n-1)/2..(n-1)/2 ; n even -> the odd integers -(n-1)..(n-1) (twice the centred levels).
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
// ---------- clique search on adjacency lists (neighbours with larger index only)
static int **adj,*deg; static int target; static int clique[16]; static long ncl;
static int found_clique[16]; static int have=0;
static void rec(int depth,int*cand,int nc){
  if(depth==target){ncl++;if(!have){memcpy(found_clique,clique,sizeof(int)*target);have=1;}return;}
  if(nc<target-depth)return;
  for(int i=0;i<nc;i++){int v=cand[i];clique[depth]=v;
    // intersect cand[i+1..] with adj[v]
    int *nw=malloc(sizeof(int)*(nc-i));int m=0;int p=0;
    for(int q=i+1;q<nc;q++){int u=cand[q];while(p<deg[v]&&adj[v][p]<u)p++;if(p<deg[v]&&adj[v][p]==u)nw[m++]=u;}
    rec(depth+1,nw,m);free(nw);}
}
int main(int argc,char**argv){
  n=atoi(argv[1]);int nbase=atoi(argv[2]);target=atoi(argv[3]);int maxbases=atoi(argv[4]);uint64_t seed=strtoull(argv[5],0,10);
  a=n/2;b=n-a; if(n%2){int h=(n-1)/2;for(int i=0;i<n;i++)lev[i]=i-h;}else for(int i=0;i<n;i++)lev[i]=2*i-(n-1);
  st[0]=seed*0x9E3779B97F4A7C15ULL+1;st[1]=seed^0xD1B54A32D192ED03ULL;for(int i=0;i<20;i++)rnd();
  cap=1;long fa=1;for(int i=2;i<=a;i++)fa*=i;while(cap<2*fa)cap<<=1;tab=calloc(cap,sizeof(ent));
  clock_t t0=clock();
  for(int bi=1;bi<=maxbases;bi++){
    // random base
    for(int r=0;r<n;r++)base[0][r]=lev[r];
    int ok=1;
    for(nb=1;nb<nbase;nb++){normalize=0;limit=0;enumerate(1);if(nsol==0){ok=0;break;}long pick=rnd()%nsol;for(int r=0;r<n;r++)base[nb][r]=sol[pick*16+r];}
    if(!ok)continue;
    nb=nbase;normalize=1;limit=0;enumerate(0);
    long E=nsol;
    // adjacency
    sol16=malloc((size_t)E*32);for(long i=0;i<E;i++)for(int r=0;r<16;r++)sol16[i*16+r]=sol[i*16+r];
    adj=malloc(sizeof(int*)*E);deg=calloc(E,sizeof(int));long edges=0;
    int *tmp=malloc(sizeof(int)*E);
    for(long i=0;i<E;i++){int d=0;const int16_t*xi=sol16+i*16;for(long j=i+1;j<E;j++)if(dot16w(xi,sol16+j*16)==0)tmp[d++]=(int)j;adj[i]=malloc(sizeof(int)*(d?d:1));memcpy(adj[i],tmp,sizeof(int)*d);deg[i]=d;edges+=d;}
    free(tmp);
    ncl=0;have=0;int *all=malloc(sizeof(int)*E);for(long i=0;i<E;i++)all[i]=(int)i;rec(0,all,(int)E);free(all);
    printf("base %d: %ld extension columns, %ld orthogonal pairs, %ld cliques of size %d   [%.0fs]\n",bi,E,edges,ncl,target,(double)(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);
    if(have){
      printf("FOUND n=%d k=%d\n",n,nbase+target);
      for(int r=0;r<n;r++){for(int c=0;c<nbase;c++)printf("%d ",base[c][r]);for(int c=0;c<target;c++)printf("%d ",sol[(long)found_clique[c]*16+r]);printf("\n");}
      return 0;}
    for(long i=0;i<E;i++)free(adj[i]);free(adj);free(deg);free(sol16);
  }
  printf("no design found\n");return 1;
}
