/* The search engine of brute11.c without a vector s, as a check against known values: all columns are
   permutations of the levels of n runs; the first column is the levels in ascending order (a reordering
   of the runs); of a column and its negative only one is tried; plain depth-first search for K mutually
   orthogonal columns.   cc -O3 -o brute brute.c ; ./brute <n> <K> [first] [last]   (a range of the second column)
   Known: k*(8) = 4 and k*(9) = 5 (Prescott 2009; Evangelaras 2016). */
#include <stdio.h>
#include <stdlib.h>
static int N, K; static signed char *A; static long nA=0, capA=0; static int lev[16];
static void emit(const int *x){ if(nA==capA){capA=capA?2*capA:1<<20;A=realloc(A,capA*N);} for(int i=0;i<N;i++)A[nA*N+i]=(signed char)x[i]; nA++; }
static void gen(int *x,int pos,int used,int dot){
  if(pos==N){ if(dot==0){ int lead=0; for(int i=0;i<N&&!lead;i++) lead=x[i]; if(lead>0) emit(x);} return; }
  for(int v=0;v<N;v++) if(!(used>>v&1)){ x[pos]=lev[v]; gen(x,pos+1,used|1<<v,dot+lev[pos]*lev[v]); }
}
static long long nodes=0; static int found=0; static int *idx[16];
static int dot(const signed char *a,const signed char *b){int d=0;for(int i=0;i<N;i++)d+=a[i]*b[i];return d;}
static long P0=0,P1=-1;
static void dfs(int depth,const int *cand,int nc,const signed char **chosen){
  nodes++;
  if(depth==K){ found++; return; }
  int need=K-depth;
  for(int p=(depth==1?(int)P0:0);p+need<=nc&&(depth!=1||P1<0||p<P1);p++){
    if(depth==1&&p%2000==0){fprintf(stderr,"  top level %d/%d nodes %lld\n",p,nc,nodes);}
    const signed char *x=A+(long)cand[p]*N; int *nxt=idx[depth]; int m=0;
    for(int q=p+1;q<nc;q++){ const signed char *y=A+(long)cand[q]*N; if(dot(x,y)==0) nxt[m++]=cand[q]; }
    if(m>=need-1){ chosen[depth]=x; dfs(depth+1,nxt,m,chosen); if(found) return; }
  }
}
int main(int argc,char**argv){
  N=atoi(argv[1]); K=atoi(argv[2]); if(argc>3)P0=atol(argv[3]); if(argc>4)P1=atol(argv[4]);
  for(int i=0;i<N;i++) lev[i]=(N%2)? i-(N-1)/2 : 2*i-(N-1);
  int x[16]; gen(x,0,0,0);                       /* all columns orthogonal to the first one */
  for(int d=0;d<16;d++) idx[d]=malloc(sizeof(int)*(nA+1));
  int *cand=malloc(sizeof(int)*(nA+1)); for(long a=0;a<nA;a++)cand[a]=(int)a;
  signed char c1[16]; for(int i=0;i<N;i++)c1[i]=(signed char)lev[i];
  const signed char *chosen[16]; chosen[0]=c1; dfs(1,cand,(int)nA,chosen);
  printf("n = %d, K = %d, top level %ld..%ld: columns orthogonal to the first %ld, %s, nodes %lld\n",N,K,P0,P1,nA,found?"a design exists":"no design",nodes);
  return 0;
}
