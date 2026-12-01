/* Independent check of search11.py.  For a vector s (11 integers), all permutations x of the levels
   -5..5 with s.x = 0 are listed; the first column is taken ascending inside each class of equal s_i
   (a reordering of the runs inside the classes), and a depth-first search looks for 8 more columns,
   mutually orthogonal, by plain enumeration with increasing indices; of a column and its negative only
   the one whose first non-zero entry is positive is tried.  No use is made of the lengths of the runs.   cc -O3 -march=native -o brute11 brute11.c ;  ./brute11 <pattern 0|1|2> [first c1] [last c1] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 11
#define K 9
static const int PAT[3][N] = {{2,1,1,-1,-1,-1,-1,0,0,0,0},{2,-2,1,-1,0,0,0,0,0,0,0},{1,1,1,1,1,-1,-1,-1,-1,-1,0}};
static signed char *A; static long nA = 0, capA = 0;
static const int *s;
static void emit(const int *x){ if(nA==capA){capA=capA?2*capA:1<<20;A=realloc(A,capA*N);} for(int i=0;i<N;i++)A[nA*N+i]=(signed char)x[i]; nA++; }
static void gen(int *x,int pos,int used,int dot){
  if(pos==N){ if(dot==0) emit(x); return; }
  for(int v=0;v<N;v++) if(!(used>>v&1)){ x[pos]=v-5; gen(x,pos+1,used|1<<v,dot+s[pos]*(v-5)); }
}
static long long nodes=0; static int found=0;
static signed char *lvl[K]; static int *idx[K];
static int dot(const signed char *a,const signed char *b){int d=0;for(int i=0;i<N;i++)d+=a[i]*b[i];return d;}
static void dfs(int depth,const int *cand,int nc,const signed char **chosen){
  nodes++;
  if(depth==K){ found++; printf("FOUND\n"); for(int i=0;i<N;i++){for(int l=0;l<K;l++)printf("%3d",chosen[l][i]);printf("\n");} fflush(stdout); return; }
  int need=K-depth;
  for(int p=0;p+need<=nc;p++){
    const signed char *x=A+(long)cand[p]*N; int *nxt=idx[depth]; int m=0;
    for(int q=p+1;q<nc;q++){ const signed char *y=A+(long)cand[q]*N; if(dot(x,y)==0) nxt[m++]=cand[q]; }
    if(m>=need-1){ chosen[depth]=x; dfs(depth+1,nxt,m,chosen); if(found) return; }
  }
}
int main(int argc,char**argv){
  int pi=atoi(argv[1]); s=PAT[pi]; int x[N]; gen(x,0,0,0);
  long n1=0; long *c1=malloc(sizeof(long)*nA);
  for(long a=0;a<nA;a++){ int ok=1; for(int i=0;i<N&&ok;i++)for(int j=i+1;j<N;j++) if(s[i]==s[j]&&A[a*N+i]>A[a*N+j]){ok=0;break;} if(ok)c1[n1++]=a; }
  long first=argc>2?atol(argv[2]):0, last=argc>3?atol(argv[3]):n1; if(last>n1)last=n1;
  fprintf(stderr,"pattern %d: %ld admissible columns, %ld first columns, doing %ld..%ld\n",pi,nA,n1,first,last);
  for(int d=0;d<K;d++) idx[d]=malloc(sizeof(int)*nA);
  int *cand=malloc(sizeof(int)*nA); const signed char *chosen[K];
  for(long t=first;t<last;t++){
    const signed char *c=A+c1[t]*N; int nc=0;
    for(long a=0;a<nA;a++){ const signed char *y=A+a*N; int lead=y[0]?y[0]:y[1]; if(lead>0&&dot(c,y)==0) cand[nc++]=(int)a; }
    chosen[0]=c; dfs(1,cand,nc,chosen);
    if(found) break;
    if((t-first)%50==49) fprintf(stderr,"  first column %ld/%ld, candidates %d, nodes %lld\n",t+1,n1,nc,nodes);
  }
  printf("pattern %d first columns %ld..%ld: designs found %d, nodes %lld\n",pi,first,last,found,nodes);
  return 0;
}
