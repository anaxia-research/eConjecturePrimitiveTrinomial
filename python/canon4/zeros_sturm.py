#!/usr/bin/env python3
"""Exact count of real zeros of Q_k by Sturm sequences (sympy count_roots); nonreal = deg - real."""
import sys
from sympy import Poly, symbols
x = symbols('x')
def load(k): return [int(t) for t in open(f"data/Qk_{k}.txt").read().split()]
K0, K1 = int(sys.argv[1]), int(sys.argv[2])
for k in range(K0, K1+1):
    q = load(k)
    P = Poly(list(reversed(q)), x)
    nreal = P.count_roots()          # real roots counted with multiplicity
    sqf = P.sqf_part().degree() == P.degree()
    print(k, len(q)-1, "real", nreal, "nonreal", len(q)-1-nreal, "squarefree", sqf, flush=True)
