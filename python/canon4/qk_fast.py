#!/usr/bin/env python3
"""Fast exact computation of Q_k(x) with python-flint (fmpz_poly), by the three-phase
formula.  Writes data/Qk_<k>.txt (coefficients, one per line) for k in a range.
Usage: qk_fast.py KMIN KMAX
"""
import sys, os
from math import comb
import flint

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def P(lst):
    return flint.fmpz_poly(lst)

def ballot_U(u, d):
    if u < 1 or d < 0 or d > u:
        return P([0])
    return P([C(u - 1, j) * C(d, j) - C(u, j) * C(d - 1, j) for j in range(d + 2)])

def ballot_D(u, d):
    if u < 1 or d < 0 or d > u:
        return P([0])
    return P([C(u - 1, j) * C(d - 1, j) - C(u - 1, j - 1) * C(d - 1, j + 1) for j in range(d + 2)])

def W(m, c):
    if m == 0:
        return P([0, 1])
    res = [0] * (m + c + 3)
    for j in range(0, m + c + 1):
        e3 = C(c - 1, j) * C(m - 1, j - 1)
        e1 = C(c - 1, j - 1) * C(m - 1, j - 1)
        res[j + 1] += e3
        res[j] += e1
    return P(res)

def Qpoly(k):
    if k == 0:
        return P([1])
    tot = ballot_U(k, k) + ballot_D(k, k)
    PI = {}
    for a in range(1, k + 1):
        for b in range(1, min(a, k - 1) + 1):
            PI[(a, b)] = ballot_U(a, b) + ballot_D(a, b)
    Wc = {}
    for m in range(0, k):
        for c in range(1, k):
            Wc[(m, c)] = W(m, c)
    for b in range(1, k):
        for c in range(1, b + 1):
            A = P([0])
            for a in range(b, k + 1):
                A += PI[(a, b)] * Wc[(k - a, c)]
            tot += A * ballot_D(k - c, k - b)
    return tot

if __name__ == "__main__":
    k0, k1 = int(sys.argv[1]), int(sys.argv[2])
    os.makedirs("data", exist_ok=True)
    for k in range(k0, k1 + 1):
        q = Qpoly(k)
        co = [int(c) for c in q.coeffs()]
        with open(f"data/Qk_{k}.txt", "w") as f:
            f.write("\n".join(str(c) for c in co) + "\n")
        print(k, len(co) - 1, sum(co) % 10**12, flush=True)
