"""Theorems steiner-peak and steiner-asym: the 2-Steiner distance matrix D_n of the path on n vertices.

Order of the basis: e1, f1, e2, f2, ..., f_{n-2}, e_{n-1} (edges e_i = {i,i+1}, pairs f_i = {i,i+2});
the 2-Steiner distance of two of these sets is max - min of their union.  Exact integer arithmetic.
Checks, for 3 <= n <= N:
  * D_n ((n-1)(-L) + v v^T) = (n-1) I, i.e. D_n^{-1} = -L + v v^T/(n-1), L the path Laplacian,
    v = (0, 1, -1, ..., 1, 0);
  * the closed formula for the sum of all entries and the bound (sum)/(2n-3) >= n^2/2;
  * the exact characteristic polynomial: the index l of the largest |coefficient| is unique and
    lies strictly between 2*kappa*n - 5 and 2*kappa*n (kappa = 1 - 1/sqrt 5), and |a_n| > |a_{n-1}|
    for n >= 16 (so the peak is not at n-1).
Usage: python3 v16_steiner_peak.py 150   (needs python-flint)
"""
from flint import fmpz_mat, fmpq_mat, fmpq
import math, sys
def Dmat(n):
    # ordered basis e1,f1,e2,f2,...,f_{n-2},e_{n-1}
    S=[]
    for i in range(1,n):
        S.append((i,i+1))
        if i<=n-2: S.append((i,i+2))
    m=len(S); assert m==2*n-3
    return [[max(S[a]+S[b])-min(S[a]+S[b]) for b in range(m)] for a in range(m)], S
def check_inverse(n):
    M,S=Dmat(n); m=len(S)
    L=[[0]*m for _ in range(m)]
    for i in range(m):
        L[i][i]=1 if i in (0,m-1) else 2
        if i+1<m: L[i][i+1]=L[i+1][i]=-1
    v=[0 if i in (0,m-1) else (1 if i%2==1 else -1) for i in range(m)]
    # check D*((n-1)(-L)+v v^T) == (n-1) I
    Dm=fmpz_mat(M); X=fmpz_mat([[-(n-1)*L[i][j]+v[i]*v[j] for j in range(m)] for i in range(m)])
    P=Dm*X
    return all(P[i,j]==((n-1) if i==j else 0) for i in range(m) for j in range(m))
N=int(sys.argv[1]) if len(sys.argv)>1 else 120
kap=1-1/math.sqrt(5)
for n in range(3,N+1):
    assert check_inverse(n), n
print("inverse formula D^{-1} = -L + vv^T/(n-1) verified for 3<=n<=%d"%N)
# sum of entries lower bound c >= n^2/2
for n in range(3,N+1):
    M,_=Dmat(n); m=2*n-3; Stot=sum(map(sum,M))
    Ne=n-1; Nf=n-2
    formula=Ne*(Ne*Ne-1)//3+Ne*Ne + Nf*(Nf*Nf-1)//3+2*Nf*Nf + 2*((n-1)*n*(n+1)//3-2*(n-1))
    assert Stot==formula,(n,Stot,formula)
    assert Stot>=m*n*n/2, n
print("sum of entries formula and S/m >= n^2/2 verified")
bad=[]
for n in range(3,N+1):
    M,_=Dmat(n); cp=[int(x) for x in fmpz_mat(M).charpoly().coeffs()]
    ab=[abs(x) for x in cp[:2*n-3]]
    mx=max(ab); idx=[i for i,x in enumerate(ab) if x==mx]; l=idx[0]
    assert len(idx)==1
    lo=2*kap*n-5; hi=2*kap*n
    ok = lo<l<hi
    inc = ab[n]>ab[n-1] if n<=2*n-4 else None
    if n>=16: assert ab[n]>ab[n-1], n
    if not ok: bad.append((n,l,lo,hi))
    if n%10==0 or n<20: print(n,'peak',l,'l-n',l-n,'window',round(lo,2),round(hi,2))
print("window violations:",bad)
