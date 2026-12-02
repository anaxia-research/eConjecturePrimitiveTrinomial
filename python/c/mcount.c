/* mcount: max clique / clique counting for the checks v11, v12 (binary adjacency input).
   Max clique by bitset branch and bound with greedy colouring (Tomita style).
   Usage: mc file [mode] [target]
   file: int32 n, then n*n bytes adjacency (0/1).
   mode 0: find maximum clique size (prints size and one clique)
   mode 1: count all cliques of size exactly target (maximal not required), print them to stdout if count small */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int n, W;
static u64 *adj;
static int best = 0; static int *bestc, *cur;
static long long cnt = 0; static int target = 0; static int mode = 0; static int printlim = 2000;
#define ADJ(v) (adj + (size_t)(v) * W)
static int popc(const u64 *s){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(s[i]);return c;}
static void expand(u64 *P, int depth){
  /* colour vertices of P greedily */
  int np = popc(P);
  if(np==0){
    if(mode==0){ if(depth>best){best=depth;memcpy(bestc,cur,sizeof(int)*depth); fprintf(stderr,"new best %d\n",best);} }
    return;
  }
  int *order = malloc(sizeof(int)*np), *col = malloc(sizeof(int)*np);
  u64 *Q = malloc(sizeof(u64)*W), *R = malloc(sizeof(u64)*W);
  memcpy(Q,P,sizeof(u64)*W);
  int k=0, c=0;
  while(k<np){
    c++;
    memcpy(R,Q,sizeof(u64)*W);
    for(int i=0;i<W;i++){
      while(R[i]){
        int b=__builtin_ctzll(R[i]); int v=i*64+b;
        R[i]&=R[i]-1;
        /* remove neighbours of v from R */
        u64 *a=ADJ(v);
        for(int j=0;j<W;j++) R[j]&=~a[j];
        Q[i]&=~(1ULL<<b);
        order[k]=v; col[k]=c; k++;
      }
    }
  }
  u64 *NP = malloc(sizeof(u64)*W);
  for(int idx=np-1; idx>=0; idx--){
    int bound = (mode==0)? best : target-1;
    if(depth+col[idx] <= bound && mode==0) break;
    if(mode==1 && depth+col[idx] < target) break;
    int v=order[idx];
    cur[depth]=v;
    u64 *a=ADJ(v);
    for(int j=0;j<W;j++) NP[j]=P[j]&a[j];
    if(mode==1 && depth+1==target){
      cnt++;
      if(cnt<=printlim){ for(int t=0;t<target;t++) printf("%d ",cur[t]); printf("\n"); }
    } else expand(NP, depth+1);
    P[v>>6]&=~(1ULL<<(v&63));
  }
  free(NP); free(order); free(col); free(Q); free(R);
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); int32_t nn; if(fread(&nn,4,1,f)!=1) return 1; n=nn; W=(n+63)/64;
  adj=calloc((size_t)n*W,sizeof(u64));
  unsigned char *row=malloc(n);
  for(int i=0;i<n;i++){ if(fread(row,1,n,f)!=(size_t)n) return 2; for(int j=0;j<n;j++) if(row[j]&&i!=j) ADJ(i)[j>>6]|=1ULL<<(j&63); }
  fclose(f);
  if(argc>2) mode=atoi(argv[2]); if(argc>3) target=atoi(argv[3]); if(argc>4) printlim=atoi(argv[4]);
  if(mode==0 && argc>3) best = target-1; /* lower bound hint: look for > target-1 */
  bestc=malloc(sizeof(int)*(n+1)); cur=malloc(sizeof(int)*(n+1));
  u64 *P=malloc(sizeof(u64)*W); memset(P,0,sizeof(u64)*W); for(int v=0;v<n;v++) P[v>>6]|=1ULL<<(v&63);
  expand(P,0);
  if(mode==0){ printf("MAX %d\n",best); for(int i=0;i<best;i++) printf("%d ",bestc[i]); printf("\n"); }
  else printf("COUNT %lld\n",cnt);
  return 0;
}
