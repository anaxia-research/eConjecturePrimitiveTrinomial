"""Remark eul-typeD: real zeros of D_n^+(t) and D_n^-(t), the descent polynomials of type D over the
elements of even and odd length (conjecture of Dey and Sivasubramanian).
  * Reads typed_enum.out (direct enumeration of D_n for n <= 11, produced by typed_enum.c) and checks
    2 D_n^{+-} = B_n - n 2^{n-1} t A_{n-1} +- (1-t)^{n-j} (1+t)^j, j = n mod 2, in that range.
  * For 3 <= n <= N computes D_n^{+-} by this formula and certifies that D_n^+ has n and D_n^- has n-1 real
    zeros, counted with multiplicity: the zero at t=0 and the factor (1+t)^e are divided out, the rest is
    checked to be squarefree, and its zeros are certified by exact sign changes at rational points
    between arb approximations of the roots.
Usage: gcc -O2 -o typed_enum typed_enum.c && for n in 2 3 4 5 6 7 8 9 10 11; do ./typed_enum $n; done > typed_enum.out
       python3 typed_cert.py 100        (needs python-flint)
"""
# (see docstring)
# Exact real-rootedness certificate for D_n^{+-}(t) = (D_n(t) +- (1-t)^{n-j}(1+t)^j)/2, j = n mod 2,
# with D_n(t) = B_n(t) - n 2^{n-1} t A_{n-1}(t).  Checks the formula against direct enumeration
# for n <= 11, then certifies n real zeros (with multiplicity) by exact sign changes at rational points.
import sys
from fractions import Fraction
import flint
def eulerA(m):          # A_m(t) = sum_{pi in S_m} t^{des pi}, coefficients
    a=[1]
    for k in range(2,m+1):
        b=[0]*k
        for i,c in enumerate(a):
            b[i]+=(i+1)*c; b[i+1]+=(k-i-1)*c
        a=b
    return a
def eulerB(m):
    b=[1]
    for k in range(1,m+1):
        nb=[0]*(k+1)
        for i,c in enumerate(b):
            nb[i]+=(2*i+1)*c; nb[i+1]+=(2*k-1-2*i)*c
        b=nb
    return b
P=flint.fmpz_poly
def Dpm(n):
    D=P(eulerB(n)) - P([0]+eulerA(n-1))*(n*2**(n-1))
    j=n%2
    R=P([1,-1])**(n-j)*P([1,1])**j
    return (D+R)/2, (D-R)/2
enum={}
for line in open('typed_enum.out'):
    a,b=line.split('|'); a=a.split(); enum[int(a[0])]=(list(map(int,a[1:])),list(map(int,b.split())))
def strip(c):
    while c and c[-1]==0: c=c[:-1]
    return c
def nreal_certified(f):
    """number of real zeros with multiplicity, certified, for f with all zeros in (-inf,0]"""
    c=[int(x) for x in f.coeffs()]
    z=0
    while c[0]==0: c=c[1:]; z+=1          # zero at t=0
    g=P(c); deg=g.degree()
    # repeated factor (1+t)^e : divide out
    e=0
    while int(g(-1))==0: g=g/P([1,1]); e+=1
    sq=g.gcd(g.derivative())
    if sq.degree()>0: return None
    if g.degree()==0: return z+e, z+e
    def fr(a):
        m,e=a.mid().man_exp(); m=int(m); e=int(e)
        return Fraction(m*2**e) if e>=0 else Fraction(m,2**(-e))
    roots=sorted(fr(r.real) for r,_ in g.complex_roots())
    if any(r>=0 for r in roots): return None
    pts=[roots[0]-1]+[ (roots[i]+roots[i+1])/2 for i in range(len(roots)-1)]+[Fraction(0)]
    def ev(x):
        v=Fraction(0)
        for coef in reversed([int(q) for q in g.coeffs()]): v=v*x+coef
        return v
    signs=[ev(x) for x in pts]
    if any(s==0 for s in signs): return None
    ch=sum(1 for i in range(len(signs)-1) if (signs[i]>0)!=(signs[i+1]>0))
    return z+e+ch, z+e+g.degree()
N=int(sys.argv[1])
bad=[]
for n in range(3,N+1):
    p,m=Dpm(n)
    if n in enum:
        assert strip([int(x) for x in p.coeffs()])==strip(enum[n][0]) and strip([int(x) for x in m.coeffs()])==strip(enum[n][1]), n
    for name,f in (('+',p),('-',m)):
        r=nreal_certified(f)
        if r is None or r[0]!=r[1]: bad.append((n,name,r))
    if n%10==0: print('checked up to',n,'bad',bad,flush=True)
print('done',N,'bad',bad)
