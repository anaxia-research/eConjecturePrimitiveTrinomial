"""Theorem eul-typeD (conjecture of Dey and Sivasubramanian, type D), the finite range 5 <= n <= NMAX.

    2 D_n^{+-}(t) = D_n(t) +- (1-t)^{n-j} (1+t)^j,   D_n(t) = B_n(t) - n 2^{n-1} t A_{n-1}(t),   j = n mod 2.

For each n the script takes the test points x_k of Lemma eul-domD,
    x_k = n/(2k+1)                    (1 <= k <= K, K largest with (2K+1)^2 <= n),
    x_k = (pi/2) cot((2k+1)pi/(2n+2)) (K < k <= floor(n/2)),
replaces t_k = -exp(-2 x_k) by a rational number t'_k with |t'_k - t_k| < 1e-30 |t_k| (t'_k = -1 when
x_k = 0, i.e. n even and k = n/2), and checks in exact integer arithmetic
    (1) the ordering 0 > t'_1 > t'_2 > ... > t'_m >= -1,
    (2) the inequality (-1)^k D_n(t'_k) > (1 - t'_k)^n for 1 <= k <= m,         [inequality (eul-D3)]
    (3) as a consequence, the sign changes of D_n^+ and of D_n^-/t at the points
        0, t'_1, ..., t'_m, 1/t'_m, ..., 1/t'_1, and a point beyond every zero:
        n of them for D_n^+ and n-2 for D_n^-/t.
(3) is the conclusion of the proof of Theorem eul-typeD and is recounted directly as a check.
Usage: python3 typed_dominance.py NMIN NMAX     (the paper uses 5 140)
"""
import sys, math, time, json
from fractions import Fraction as Fr
from math import comb
import mpmath as mp
mp.mp.dps = 50

def eulerA(n):                       # A_n, degree n-1, A_n(0) = 1; A_0 = 1
    a = [1]
    for m in range(1, n+1):
        b = [0]*m
        for k in range(m):
            b[k] = (k+1)*(a[k] if k < len(a) else 0) + (m-k)*(a[k-1] if 1 <= k <= len(a) else 0)
        a = b
    return a
def eulerB(n):                       # B_n(t)/(1-t)^(n+1) = sum (2k+1)^n t^k
    return [sum((-1)**(k-i)*comb(n+1, k-i)*(2*i+1)**n for i in range(k+1)) for k in range(n+1)]
def typeD(n):
    D = eulerB(n)[:]
    for k, c in enumerate(eulerA(n-1)): D[k+1] -= n*2**(n-1)*c
    return D
def Epoly(n):                        # (1-t)^(n-j) (1+t)^j
    j = n % 2; p = [1]
    for _ in range(n-j): p = [a-b for a, b in zip(p+[0], [0]+p)]
    for _ in range(j):   p = [a+b for a, b in zip(p+[0], [0]+p)]
    return p
def hom(p, t):
    """q^deg * p(a/q) for t = a/q with q > 0: an integer with the sign of p(t)."""
    a, q = t.numerator, t.denominator
    d = len(p) - 1
    v, qq = 0, [1]*(d+1)
    for i in range(1, d+1): qq[i] = qq[i-1]*q
    for i, c in enumerate(reversed(p)): v = v*a + c*qq[i]
    return v
def sgn(v): return (v > 0) - (v < 0)
def testpoints(n):
    K = (math.isqrt(n) - 1)//2
    m = n//2
    ts = []
    for k in range(1, m+1):
        if k <= K:
            x = mp.mpf(n)/(2*k+1)
        elif 2*k+1 == n+1:
            ts.append(Fr(-1)); continue
        else:
            x = mp.pi/2*mp.cot((2*k+1)*mp.pi/(2*n+2))
        ts.append(Fr(mp.nstr(-mp.exp(-2*x), 34)))
    return K, ts
def changes(p, points):
    s = [x for x in (sgn(hom(p, t)) for t in points) if x != 0]
    return sum(1 for a, b in zip(s, s[1:]) if a != b)
def check(n):
    D, E = typeD(n), Epoly(n)
    Pp = [a+b for a, b in zip(D, E)]            # 2 D_n^+
    Pm = [a-b for a, b in zip(D, E)]            # 2 D_n^- = t * Q
    assert Pp[0] == 2 and Pp[-1] == 2 and Pm[0] == 0 and Pm[-1] == 0
    Q = Pm[1:-1]
    K, ts = testpoints(n)
    order = all(a > b for a, b in zip([Fr(0)]+ts, ts)) and ts[-1] >= -1
    margin = None; ineq = True
    for k, t in enumerate(ts, start=1):
        a, q = t.numerator, t.denominator
        lhs, rhs = (-1)**k*hom(D, t), (q-a)**n          # q^n * ((-1)^k D_n(t))  vs  q^n (1-t)^n
        if not lhs > rhs: ineq = False
        r = mp.log(mp.mpf(lhs))-mp.log(mp.mpf(rhs)) if lhs > 0 else mp.mpf('-inf')
        margin = r if margin is None else min(margin, r)
    far = Fr(-(1 + sum(abs(c) for c in Pp)))          # beyond every zero of Pp and Q
    pts = [Fr(0)] + ts + [1/t for t in reversed(ts) if t != -1] + [far]
    cp, cq = changes(Pp, pts), changes(Q, pts[1:])
    return dict(n=n, K=K, order=order, inequality=ineq, log_margin=float(margin),
                changes_plus=cp, changes_minus=cq, certified=(order and ineq and cp == n and cq == n-2))
if __name__ == '__main__':
    NMIN, NMAX = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time(); rows = [check(n) for n in range(NMIN, NMAX+1)]
    bad = [r['n'] for r in rows if not r['certified']]
    worst = min(rows, key=lambda r: r['log_margin'])
    print('Theorem eul-typeD, finite range: n = %d..%d (%.1f s)' % (NMIN, NMAX, time.time()-t0))
    print('ordering, inequality (eul-D3) and sign changes (n for D_n^+, n-2 for D_n^-/t) hold for all n'
          if not bad else 'FAILED for n = %s' % bad)
    print('smallest log((-1)^k D_n(t_k) / (1-t_k)^n) over all n, k: %.3f at n = %d'
          % (worst['log_margin'], worst['n']))
    # n = 3, 4 by the explicit factorisations
    for n in (3, 4):
        D, E = typeD(n), Epoly(n)
        print('n=%d: 2D^+ =' % n, [a+b for a, b in zip(D, E)], ' 2D^- =', [a-b for a, b in zip(D, E)])
    json.dump(rows, open('typed_dominance.json', 'w'), indent=0)
