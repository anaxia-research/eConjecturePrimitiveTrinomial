#!/usr/bin/env python3
"""Analysis of the exact data data/Qk_k.txt:
 - totals against Shankar's multisum (Theorem 7.1 of arXiv:2608.30002) and the list in the paper
 - degree and leading coefficients
 - log-concavity (exact integer test), minimum ratio q_j^2/(q_{j-1}q_{j+1}) and its location
 - ultra-log-concavity test
"""
import sys
from math import comb
from fractions import Fraction

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def catalan(k):
    return comb(2 * k, k) // (k + 1)

def multisum(k):
    if k == 0:
        return 1
    s = catalan(k)
    for b in range(1, k):
        for c in range(0, b + 1):
            for r in range(b, k):
                n1, n2, n3 = 2 * k - b - c, r + b - 1, k - 1 - r + c
                t1 = Fraction(b - c + 1, k - c + 1) * C(n1, k - b)
                t2 = C(n2, b - 1) - C(n2, b - 2)
                s += t1 * t2 * C(n3, c)
    assert s.denominator == 1
    return int(s)

PAPER = [1, 1, 5, 33, 234, 1706, 12618, 94157, 706878, 5330403, 40332881, 306023196,
         2327290506, 17734226120, 135376087792, 1035065812309, 7925664456804,
         60771825678389, 466587436417569, 3586731522598141, 27604168028694252,
         212685629040409758, 1640473066548280308, 12666272996480868428,
         97894846717057492194]

def load(k):
    return [int(x) for x in open(f"data/Qk_{k}.txt").read().split()]

if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 120
    for k in range(1, 25):
        assert sum(load(k)) == PAPER[k], k
    for k in range(1, 41):
        assert sum(load(k)) == multisum(k), k
    print("totals agree with the paper (k<=24) and with Shankar's multisum (k<=40)")
    allLC = True
    for k in range(2, K + 1):
        q = load(k)
        d = len(q) - 1
        assert d == (3 * k) // 2 - 1, (k, d)
        lead = 1 if k % 2 == 0 else 2 * k
        assert q[-1] == lead, (k, q[-1])
        assert all(c > 0 for c in q)
        worst = None
        ulc_fail = []
        for j in range(1, d):
            lhs, rhs = q[j] * q[j], q[j - 1] * q[j + 1]
            if lhs < rhs:
                allLC = False
                print("LC FAILS", k, j)
            r = Fraction(lhs, rhs)
            if worst is None or r < worst[0]:
                worst = (r, j)
            # ULC: q_j^2 / C(d,j)^2 >= q_{j-1}q_{j+1}/(C(d,j-1)C(d,j+1))
            if lhs * C(d, j - 1) * C(d, j + 1) < rhs * C(d, j) ** 2:
                ulc_fail.append(j)
        if k <= 30 or k % 10 == 0:
            print(k, "deg", d, "min ratio %.6f at j=%d" % (float(worst[0]), worst[1]),
                  "(k*(ratio-1)=%.4f)" % (k * (float(worst[0]) - 1)),
                  "ULC fails at", ulc_fail[:6], "..." if len(ulc_fail) > 6 else "")
    print("log-concave for all 2<=k<=%d:" % K, allLC)
