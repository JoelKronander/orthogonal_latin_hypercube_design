// Cross-check of another program's exhaustive search (a Rust program, mode full) on a range of
// starting columns, using that program's vertex order:
//   E = columns orthogonal to the sorted column, representative of each +/- pair = the one whose
//   first non-zero entry is negative, in lexicographic order.
//   usage: exh_ord n first_root last_root_exclusive block
// For each block of roots prints the number of cliques of size 2, 3, 6, 7, 8 whose smallest vertex
// lies in the block (size s = s columns besides the sorted one), and every clique of size 7 as
// vertex indices.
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
  if(normalize){int sg=0;for(int r=0;r<n&&!sg;r++)sg=x[r];if(sg>0)return;}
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
static long c6=0,c7=0,c8=0; static long vcur; static int8_t *Eall; static long NEall;
static int lexcmp(const void*x,const void*y);
static long gidx(int local){ // index in E of a listed column
  long lo=0,hi=NEall-1;const int8_t*t=sol+(long)local*16;
  while(lo<=hi){long m=(lo+hi)/2;int c=lexcmp(Eall+m*16,t);if(c==0)return m;if(c<0)lo=m+1;else hi=m-1;}
  return -1;}
static int isadj(int u,int w){ // u<w local
  int lo=0,hi=deg[u]-1;while(lo<=hi){int m=(lo+hi)/2;if(adj[u][m]==w)return 1;if(adj[u][m]<w)lo=m+1;else hi=m-1;}return 0;}
static void rec(int depth,int*cand,int nc){
  if(depth==KS){c6++; c7+=nc;
    for(int i=0;i<nc;i++){printf("K 7 %ld",vcur);for(int c=0;c<KS;c++)printf(" %ld",gidx(clique[c]));printf(" %ld\n",gidx(cand[i]));}
    for(int i=0;i<nc;i++)for(int j=i+1;j<nc;j++)if(isadj(cand[i],cand[j]))c8++;
    return;}
  if(nc<KS-depth)return;
  for(int i=0;i<nc;i++){int v=cand[i];clique[depth]=v;
    int *nw=malloc(sizeof(int)*(nc-i+1));int m=0;int p=0;
    for(int q=i+1;q<nc;q++){int u=cand[q];while(p<deg[v]&&adj[v][p]<u)p++;if(p<deg[v]&&adj[v][p]==u)nw[m++]=u;}
    rec(depth+1,nw,m);free(nw);}
}
static int lexcmp(const void*x,const void*y){const int8_t*a=x,*b=y;for(int r=0;r<16;r++){if(a[r]!=b[r])return a[r]<b[r]?-1:1;}return 0;}
int main(int argc,char**argv){
  n=atoi(argv[1]);long first=atol(argv[2]),last=atol(argv[3]);long block=atol(argv[4]);
  KS=5;
  a=n/2;b=n-a; if(n%2){int h=(n-1)/2;for(int i=0;i<n;i++)lev[i]=i-h;}else for(int i=0;i<n;i++)lev[i]=2*i-(n-1);
  cap=1;long fa=1;for(int i=2;i<=a;i++)fa*=i;while(cap<2*fa)cap<<=1;tab=calloc(cap,sizeof(ent));
  clock_t t0=clock();
  for(int r=0;r<n;r++)base[0][r]=lev[r];
  nb=1;normalize=1;limit=0;enumerate(0);
  long NE=nsol;int8_t *E=malloc((size_t)NE*16);memcpy(E,sol,(size_t)NE*16);qsort(E,NE,16,lexcmp);
  Eall=E;NEall=NE;
  fprintf(stderr,"n=%d: %ld columns orthogonal to the sorted column (one per +/- pair)\n",n,NE);
  long s2=0,s3=0;
  for(long v=first;v<last&&v<NE;v++){
    for(int r=0;r<n;r++)base[1][r]=E[v*16+r];
    nb=2;normalize=1;limit=0;enumerate(0);
    long m=0;for(long i=0;i<nsol;i++)if(lexcmp(sol+i*16,E+v*16)>0){if(i!=m)memcpy(sol+m*16,sol+i*16,16);m++;}
    long Ev=m; qsort(sol,Ev,16,lexcmp);
    sol16=malloc((size_t)(Ev?Ev:1)*32);for(long i=0;i<Ev;i++)for(int r=0;r<16;r++)sol16[i*16+r]=sol[i*16+r];
    adj=malloc(sizeof(int*)*(Ev?Ev:1));deg=calloc(Ev?Ev:1,sizeof(int));int *tmp=malloc(sizeof(int)*(Ev?Ev:1));
    for(long i=0;i<Ev;i++){int d=0;const int16_t*xi=sol16+i*16;for(long j=i+1;j<Ev;j++)if(dot16w(xi,sol16+j*16)==0)tmp[d++]=(int)j;adj[i]=malloc(sizeof(int)*(d?d:1));memcpy(adj[i],tmp,sizeof(int)*d);deg[i]=d;s3+=d;}
    free(tmp); s2+=Ev; vcur=v;
    int *all=malloc(sizeof(int)*(Ev?Ev:1));for(long i=0;i<Ev;i++)all[i]=(int)i;rec(0,all,(int)Ev);free(all);
    for(long i=0;i<Ev;i++)free(adj[i]);free(adj);free(deg);free(sol16);
    if((v+1)%block==0||v+1==last){printf("B %ld size2=%ld size3=%ld size6=%ld size7=%ld size8=%ld  [%.0fs]\n",v/block,s2,s3,c6,c7,c8,(double)(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);s2=s3=c6=c7=c8=0;}
  }
  return 0;
}
