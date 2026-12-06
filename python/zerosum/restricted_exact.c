/* Restricted Erdos-Ginzburg-Ziv constants s^(k)(Z_n) (Section "Zero sums in restricted
   sequences", Proposition zs-small).
   s^(k)(Z_n) is the least m such that every sequence of length m over Z_n in which every
   element occurs at most k times has n terms with sum 0.
   exists(n,k,L) decides whether some such sequence of length L has no n-term zero sum.
   By translation (which changes every n-term sum by n*g = 0) we may assume 0 has the largest
   multiplicity.  Multiplicity vectors are built one element at a time; R[x][c] is the bitmask of
   sums of c-term subsequences, and a partial vector is discarded once 0 is an n-term sum.
   Usage: ./restricted_exact N1 N2    prints s^(k)(Z_n) - (n+k) for N1<=n<=N2, 2<=k<=n-1
          ./restricted_exact n k L    prints whether an n-zero-free sequence of length L exists,
                                      and one such multiplicity vector                        */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// For given n,k,L: does there exist a k-restricted multiset of size L over Z_n with no n-term zero-sum?
// WLOG v_0 = max multiplicity (translation). Incremental DP: R[c] bitmask of reachable sums with c terms.
typedef unsigned long long u64;
int n,k,L; int v[64]; long long cnt;
u64 R[64][65]; // R[depth][c] bitmask over sums (n<=63)
u64 rot(u64 m,int s){ s%=n; if(!s) return m; u64 full=(n==64)?~0ULL:((1ULL<<n)-1); return ((m<<s)|(m>>(n-s)))&full; }
int found;
void rec(int x,int size,int maxv){
  if(found) return;
  if(size==L){ if(!((R[x][n])&1ULL)){found=1; for(int i=0;i<n;i++) v[i]=(i<x)?v[i]:0; } return; }
  if(x==n) return;
  int rem=n-x; if(size+rem*maxv<L) return;
  int hi=maxv; if(hi>L-size) hi=L-size;
  for(int u=hi;u>=0;u--){
    // update DP
    for(int c=0;c<=n;c++) R[x+1][c]=R[x][c];
    if(u){ for(int c=n;c>=0;c--){ u64 acc=R[x][c]; // already included
        for(int t=1;t<=u && t<=c;t++) acc|=rot(R[x][c-t],(t*x)%n);
        R[x+1][c]=acc; } }
    if(R[x+1][n]&1ULL) continue; // already has zero-sum: adding more can't remove it
    v[x]=u; rec(x+1,size+u,maxv); if(found) return;
  }
}
int exists(int nn,int kk,int LL){
  n=nn;k=kk;L=LL;found=0;
  for(int m0=k;m0>=1;m0--){ // v_0 = m0 = max multiplicity
    memset(R,0,sizeof R); R[0][0]=1ULL;
    // include element 0 with multiplicity m0
    for(int c=0;c<=n;c++){ u64 acc=0; for(int t=0;t<=m0&&t<=c;t++) acc|=R[0][c-t]; R[1][c]=acc; }
    if(R[1][n]&1ULL) continue;
    v[0]=m0; rec(1,m0,m0); if(found) return 1;
  }
  return 0;
}

int main(int argc,char**argv){
  if(argc==4){
    int nn=atoi(argv[1]),kk=atoi(argv[2]),LL=atoi(argv[3]);
    int e=exists(nn,kk,LL); printf("n=%d k=%d L=%d zero-free sequence exists: %d",nn,kk,LL,e);
    if(e){ printf("  multiplicities of 0..n-1:"); for(int i=0;i<nn;i++) printf(" %d",v[i]); }
    printf("\n"); return 0;
  }
  int N1=atoi(argv[1]),N2=atoi(argv[2]);
  for(int nn=N1;nn<=N2;nn++){ printf("n=%d:",nn);
    for(int kk=2;kk<=nn-1;kk++){
      int L;
      if(exists(nn,kk,nn+kk-1)){ L=nn+kk-1; while(exists(nn,kk,L+1)) L++; }
      else { L=nn+kk-2; while(L>0 && !exists(nn,kk,L)) L--; }
      /* now sequences of length L exist and none of length L+1, so s = L+1 */
      printf(" k%d:%+d",kk,L+1-nn-kk); fflush(stdout);
    } printf("\n"); fflush(stdout); }
  return 0;
}
