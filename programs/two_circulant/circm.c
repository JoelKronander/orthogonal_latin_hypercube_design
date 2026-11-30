// Orthogonal Latin hypercubes with a cyclic group of order k on the k columns: exact search by
// meeting in the middle over the orbits.
//   usage: circm n k trials seed cap d1 d2 ...     (orbit sizes of the runs, each dividing k, sum n)
// One generator column g; column j is g with every orbit rotated by j places.  Columns i and i+s have
// inner product F(s) = sum over orbits o of C_o(s), C_o(s) = sum_t a_t a_{t+s mod d}, and the design
// is orthogonal exactly when F(s) = 0 for s = 1..floor(k/2).
// One trial: (1) deal the levels to the orbits at random and repair the deal until
//   sum_o (k/d_o) (sum of orbit o)^2 = sum of all squares   (the sum over s of the equations);
// (2) for every orbit of full size k list its arrangements (all (k-1)! with the first entry fixed, or
//   a random sample of `cap` of them) with their vectors C_o(1..m);
// (3) split the full orbits into a left and a right group, put the left sums in a hash table and
//   look up minus the right sums minus the constant part from the small orbits.
// Levels: n odd -> -(n-1)/2..(n-1)/2 ; n even -> the odd integers -(n-1)..(n-1).
// A design that is found is rebuilt in full and checked before it is printed.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#define MAXN 160
#define MAXK 40
#define MAXO 64
static uint64_t st[2];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t rnd(void){uint64_t s0=st[0],s1=st[1],r=s0+s1;s1^=s0;st[0]=rotl(s0,24)^s1^(s1<<16);st[1]=rotl(s1,37);return r;}
int n,k,m,no; int osz[MAXO],ostart[MAXO]; int g[MAXN],lev[MAXN],orb_of[MAXN];
static void orbC(const int*a,int d,int*out){for(int s=1;s<=m;s++){long v=0;int sh=s%d;for(int t=0;t<d;t++){int u=t+sh;if(u>=d)u-=d;v+=(long)a[t]*a[u];}out[s-1]=(int)v;}}
static inline uint64_t hvec(const int*v){uint64_t h=0x243F6A8885A308D3ULL;for(int s=0;s<m;s++){h^=(uint64_t)(uint32_t)v[s];h*=0x9E3779B97F4A7C15ULL;h^=h>>29;}return h;}
// arrangements of one full orbit
typedef struct {long cnt; int8_t *perm; int *vec;} arrs;   // perm: cnt*k indices into the orbit's value list; vec: cnt*m
static void make_arrs(arrs*A,const int*vals,long cap){
  long fact=1;for(int i=2;i<k;i++){fact*=i;if(fact>cap)break;}
  int full=(fact<=cap); long cnt=full?fact:cap;
  A->cnt=cnt;A->perm=malloc((size_t)cnt*k);A->vec=malloc((size_t)cnt*m*sizeof(int));
  int8_t p[MAXK];for(int i=0;i<k;i++)p[i]=i; int a[MAXK];
  if(full){ // all permutations of positions 1..k-1 (Heap's algorithm, iterative)
    int c[MAXK]={0};long idx=0;
    #define EMIT {memcpy(A->perm+idx*k,p,k);for(int t=0;t<k;t++)a[t]=vals[p[t]];orbC(a,k,A->vec+idx*m);idx++;}
    EMIT
    int i=0;int nn=k-1;int8_t*q=p+1;
    while(i<nn){ if(c[i]<i){ if(i%2==0){int8_t t=q[0];q[0]=q[i];q[i]=t;}else{int8_t t=q[c[i]];q[c[i]]=q[i];q[i]=t;} EMIT c[i]++;i=0;} else {c[i]=0;i++;} }
  } else {
    for(long idx=0;idx<cnt;idx++){for(int i=k-1;i>1;i--){int j=1+rnd()%i;int8_t t=p[i];p[i]=p[j];p[j]=t;}
      memcpy(A->perm+idx*k,p,k);for(int t=0;t<k;t++)a[t]=vals[p[t]];orbC(a,k,A->vec+idx*m);}
  }
}
int main(int argc,char**argv){
  if(argc<7){fprintf(stderr,"usage: circm n k trials seed cap d1 d2 ...\n");return 2;}
  n=atoi(argv[1]);k=atoi(argv[2]);long trials=atol(argv[3]);uint64_t seed=strtoull(argv[4],0,10);long cap=atol(argv[5]);m=k/2;
  no=argc-6;int tot=0;for(int o=0;o<no;o++){osz[o]=atoi(argv[6+o]);if(k%osz[o]){fprintf(stderr,"orbit size must divide k\n");return 2;}ostart[o]=tot;for(int t=0;t<osz[o];t++)orb_of[tot+t]=o;tot+=osz[o];}
  if(tot!=n){fprintf(stderr,"orbit sizes sum to %d, not n\n",tot);return 2;}
  int nf=0,fo[MAXO];for(int o=0;o<no;o++)if(osz[o]==k)fo[nf++]=o;
  if(nf<1){fprintf(stderr,"need an orbit of size k\n");return 2;}
  for(int i=0;i<n;i++)lev[i]=(n%2)?(i-(n-1)/2):(2*i-(n-1));
  long N=0;for(int i=0;i<n;i++)N+=(long)lev[i]*lev[i];
  st[0]=seed*0x9E3779B97F4A7C15ULL+1;st[1]=seed^0xD1B54A32D192ED03ULL;for(int i=0;i<20;i++)rnd();
  clock_t t0=clock(); long deals=0,goodDeals=0;
  int nL=(nf+1)/2,nR=nf-nL;
  for(long tr=0;tr<trials;tr++){
    // (1) deal and repair
    for(int i=0;i<n;i++)g[i]=lev[i];
    for(int i=n-1;i>0;i--){int j=rnd()%(i+1);int t=g[i];g[i]=g[j];g[j]=t;}
    long sig[MAXO];for(int o=0;o<no;o++){sig[o]=0;for(int t=0;t<osz[o];t++)sig[o]+=g[ostart[o]+t];}
    long T=-N;for(int o=0;o<no;o++)T+=(long)(k/osz[o])*sig[o]*sig[o];
    for(long it=0;it<200000&&T!=0;it++){
      int p=rnd()%n,q=rnd()%n;int op=orb_of[p],oq=orb_of[q];if(op==oq)continue;
      long sp=sig[op]-g[p]+g[q],sq=sig[oq]-g[q]+g[p];
      long T2=T-(long)(k/osz[op])*sig[op]*sig[op]-(long)(k/osz[oq])*sig[oq]*sig[oq]+(long)(k/osz[op])*sp*sp+(long)(k/osz[oq])*sq*sq;
      if(labs(T2)<=labs(T)||rnd()%64==0){T=T2;sig[op]=sp;sig[oq]=sq;int t=g[p];g[p]=g[q];g[q]=t;}
    }
    deals++; if(T!=0)continue; goodDeals++;
    // constant part from the small orbits
    int K[MAXK]={0};for(int o=0;o<no;o++)if(osz[o]!=k){int c[MAXK];orbC(g+ostart[o],osz[o],c);for(int s=0;s<m;s++)K[s]+=c[s];}
    // (2) arrangements
    static arrs A[MAXO];
    for(int f=0;f<nf;f++)make_arrs(&A[f],g+ostart[fo[f]],cap);
    // (3) left table
    double prodL=1;for(int f=0;f<nL;f++)prodL*=A[f].cnt; long cntL=(prodL<=(double)cap*4)?(long)prodL:cap*4; int fullL=(prodL<=(double)cap*4);
    int *LV=malloc((size_t)cntL*m*sizeof(int)); int *LI=malloc((size_t)cntL*nL*sizeof(int));
    uint64_t tsize=1;while(tsize<(uint64_t)cntL*2)tsize<<=1; int *tab=malloc(tsize*sizeof(int));memset(tab,0xff,tsize*sizeof(int));
    long ctr[MAXO]={0};
    for(long e=0;e<cntL;e++){
      int *v=LV+e*m;for(int s=0;s<m;s++)v[s]=0;
      for(int f=0;f<nL;f++){long idx=fullL?ctr[f]:(long)(rnd()%A[f].cnt);LI[e*nL+f]=(int)idx;const int*w=A[f].vec+idx*m;for(int s=0;s<m;s++)v[s]+=w[s];}
      if(fullL){for(int f=0;f<nL;f++){if(++ctr[f]<A[f].cnt)break;ctr[f]=0;}}
      uint64_t h=hvec(v)&(tsize-1);while(tab[h]>=0)h=(h+1)&(tsize-1);tab[h]=(int)e;
    }
    // right side
    double prodR=1;for(int f=nL;f<nf;f++)prodR*=A[f].cnt; long cntR=nR?((prodR<=(double)cap*16)?(long)prodR:cap*16):1; int fullR=(!nR)||(prodR<=(double)cap*16);
    long ctr2[MAXO]={0}; int found=0; int ri[MAXO]; long hitE=-1;
    for(long e=0;e<cntR&&!found;e++){
      int v[MAXK];for(int s=0;s<m;s++)v[s]=-K[s];
      for(int f=nL;f<nf;f++){long idx=fullR?ctr2[f]:(long)(rnd()%A[f].cnt);ri[f]=(int)idx;const int*w=A[f].vec+idx*m;for(int s=0;s<m;s++)v[s]-=w[s];}
      if(fullR&&nR){for(int f=nL;f<nf;f++){if(++ctr2[f]<A[f].cnt)break;ctr2[f]=0;}}
      uint64_t h=hvec(v)&(tsize-1);
      while(tab[h]>=0){const int*u=LV+(long)tab[h]*m;int eq=1;for(int s=0;s<m;s++)if(u[s]!=v[s]){eq=0;break;}if(eq){found=1;hitE=tab[h];break;}h=(h+1)&(tsize-1);}
    }
    if(found){
      int gg[MAXN];memcpy(gg,g,sizeof(int)*n);
      for(int f=0;f<nf;f++){long idx=(f<nL)?LI[hitE*nL+f]:ri[f];const int8_t*p=A[f].perm+idx*k;const int*vals=g+ostart[fo[f]];for(int t=0;t<k;t++)gg[ostart[fo[f]]+t]=vals[p[t]];}
      static int X[MAXN][MAXK];
      for(int j=0;j<k;j++)for(int o=0;o<no;o++){int d=osz[o];for(int t=0;t<d;t++)X[ostart[o]+t][j]=gg[ostart[o]+((t-j)%d+d)%d];}
      int ok=1;
      for(int j=0;j<k&&ok;j++){int seen[2*MAXN+4]={0};for(int r=0;r<n;r++){int v=X[r][j]+n;if(seen[v])ok=0;seen[v]=1;}}
      for(int i=0;i<k&&ok;i++)for(int j=i+1;j<k;j++){long dsum=0;for(int r=0;r<n;r++)dsum+=(long)X[r][i]*X[r][j];if(dsum)ok=0;}
      printf("FOUND n=%d k=%d orbits",n,k);for(int o=0;o<no;o++)printf(" %d",osz[o]);printf(" check=%s deals=%ld usable=%ld time=%.1fs\n",ok?"ok":"FAIL",deals,goodDeals,(double)(clock()-t0)/CLOCKS_PER_SEC);
      printf("GEN");for(int i=0;i<n;i++)printf(" %d",gg[i]);printf("\n");
      for(int r=0;r<n;r++){for(int j=0;j<k;j++)printf("%d ",X[r][j]);printf("\n");}
      return ok?0:3;
    }
    for(int f=0;f<nf;f++){free(A[f].perm);free(A[f].vec);} free(LV);free(LI);free(tab);
  }
  printf("none n=%d k=%d orbits",n,k);for(int o=0;o<no;o++)printf(" %d",osz[o]);printf(" deals=%ld usable=%ld time=%.1fs\n",deals,goodDeals,(double)(clock()-t0)/CLOCKS_PER_SEC);
  return 1;
}
