#!/usr/bin/env python3
"""Check Q_k(1) (data/Qk_k.txt) against Shankar's multisum (eq. canon-multisum) for k<=K."""
import sys
from math import comb
def C(n,j): return comb(n,j) if 0<=j<=n else 0
def multisum(k):
    s=comb(2*k,k)//(k+1)
    for b in range(1,k):
        for c in range(0,b+1):
            q,r=divmod((b-c+1)*C(2*k-b-c,k-b),k-c+1); assert r==0
            t3=[C(k-1-rr+c,c)*(C(rr+b-1,b-1)-C(rr+b-1,b-2)) for rr in range(b,k)]
            s+=q*sum(t3)
    return s
K=int(sys.argv[1])
for k in range(1,K+1):
    assert sum(int(x) for x in open(f"data/Qk_{k}.txt").read().split())==multisum(k),k
print("Q_k(1) equals the multisum for all k <=",K)
