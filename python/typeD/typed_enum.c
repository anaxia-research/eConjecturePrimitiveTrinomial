/* Direct enumeration of D_n^+(t), D_n^-(t) (Dey-Sivasubramanian):
   D_n = signed permutations of [n] with an even number of negative entries;
   des_D(w) = #{1<=i<n : w_i > w_{i+1}} + [w_1 + w_2 < 0];
   sign (-1)^{l(w)} = det(w) = sgn(|w|) for w in D_n.
   For each permutation u=|w| a DP over positions sums t^{des_D} over sign vectors
   with an even number of minus signs.  Output: n, then coefficients of D_n^+ and D_n^-. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
int n; int u[16]; ll Pp[17], Pm[17];
static void addperm(int par){
  /* dp[s][q][d]: s = sign of current entry (0:+,1:-), q = parity of #negatives, d = descents */
  static ll dp[2][2][17], nd[2][2][17];
  memset(dp,0,sizeof dp);
  /* first two entries handled jointly because of the D-descent at 0 */
  for(int s1=0;s1<2;s1++) for(int s2=0;s2<2;s2++){
    int a = s1? -u[0]:u[0], b = s2? -u[1]:u[1];
    int d = (a>b) + (a+b<0);
    dp[s2][(s1+s2)&1][d] += 1;
  }
  for(int i=2;i<n;i++){
    memset(nd,0,sizeof nd);
    for(int s=0;s<2;s++) for(int q=0;q<2;q++) for(int d=0;d<=n;d++) if(dp[s][q][d]){
      int a = s? -u[i-1]:u[i-1];
      for(int s2=0;s2<2;s2++){ int b = s2? -u[i]:u[i]; nd[s2][(q+s2)&1][d+(a>b)] += dp[s][q][d]; }
    }
    memcpy(dp,nd,sizeof dp);
  }
  for(int s=0;s<2;s++) for(int d=0;d<=n;d++){ if(par==0) Pp[d]+=dp[s][0][d]; else Pm[d]+=dp[s][0][d]; }
}
int main(int argc,char**argv){
  n=atoi(argv[1]);
  int c[16]; for(int i=0;i<n;i++){u[i]=i+1;c[i]=0;}
  int par=0; memset(Pp,0,sizeof Pp); memset(Pm,0,sizeof Pm);
  addperm(par);
  int i=1; /* Heap's algorithm; each swap flips parity */
  while(i<n){
    if(c[i]<i){ int j=(i%2==0)?0:c[i]; int tmp=u[j];u[j]=u[i];u[i]=tmp; par^=1; addperm(par); c[i]++; i=1; }
    else { c[i]=0; i++; }
  }
  printf("%d",n); for(int d=0;d<=n;d++) printf(" %lld",Pp[d]); printf(" |"); for(int d=0;d<=n;d++) printf(" %lld",Pm[d]); printf("\n");
}
