#!/usr/bin/env python3
"""Classes of forbidden sets whose words all have a forced block (1^k at the start or 4^k at
the end) or a forced split w = vv' (v on {1,2}, v' on {3,4}): A(Omega) contained in the 11
atoms S with {2134,1243,1324} not a subset of S.  Count of each such class as a combination
of 1, C, B, Q, T (atom formulas a(S)), checked against the data for k <= 16."""
import json
from itertools import permutations
from math import comb, factorial
P=["".join(map(str,p)) for p in permutations((1,2,3,4))]
F=[int(l.split()[0],16) for l in open('data4/M_4.txt')]
def bits(S): return {P[t] for t in range(24) if (S>>t)&1}
key={"2134","1243","1324"}
U=[i for i,S in enumerate(F) if not key <= bits(S)]
assert len(U)==11
# atom formulas as vectors over (1, C, C^2, B, Q, T)
def atom(S):
    b=bits(S)
    n=len(b)
    if b=={"1234"}: return (1,0,0,0,0,0)
    if n==2: return (-1,1,0,0,0,0)
    if n==3: return (1,-2,0,1,0,0)
    if n==4: return (1,-2,1,0,0,0)        # {1234,1243,2134,2143}: (C-1)^2
    if n==5: return (0,0,0,-1,1,0)
    if n==6: return (0,0,0,0,-1,1)
    raise ValueError(b)
cls=json.load(open("classes.json"))
def cat(k): return comb(2*k,k)//(k+1)
def syt(n,k):
    p=1
    for i in range(n):
        for j in range(k): p*=(k-1-j)+(n-1-i)+1
    return factorial(n*k)//p
def B(k):
    if k==1: return 1
    s=0
    for m in range(k+1):
        q=(k*k-k+4)*m*m+(3*k*k-13*k+2)*m+8*k*k-4*k
        s+=comb(2*k,m)*comb(k,m)*q//(2*k*(2*k-1)*(m+1)*(m+2))
    return s
Qs=[None]+[sum(int(x) for x in open(f"data/Qk_{k}.txt").read().split()) for k in range(1,17)]
names=["1","C","C^2","B","Q","T"]
out=[]
for c in cls:
    A=c["A"]
    idx=[i for i in range(len(F)) if (A>>i)&1]
    if not set(idx)<=set(U): continue
    v=[0]*6
    for i in idx:
        a=atom(F[i]); v=[v[j]+a[j] for j in range(6)]
    for k in range(1,17):
        val=v[0]+v[1]*cat(k)+v[2]*cat(k)**2+v[3]*B(k)+v[4]*Qs[k]+v[5]*syt(3,k)
        assert val==c["seq"][k-1],(c["omega"],k)
    expr=" ".join(f"{'+' if x>0 else '-'}{abs(x) if abs(x)!=1 or n=='1' else ''}{n if n!='1' else ''}" for x,n in zip(v,names) if x)
    out.append((c["omega"],expr.lstrip('+'),c["seq"][:6]))
print(len(out),"classes with forced block or split (formulas checked k<=16):")
for o in out: print("  %-36s %-14s %s"%o)
print("distinct sequences:",len(set(o[1] for o in out)))
