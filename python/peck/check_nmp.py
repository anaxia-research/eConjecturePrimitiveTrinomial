#!/usr/bin/env python3
"""Normalized matching test for Shankar's posets Q_{n,l} between all pairs of
consecutive ranks, by exact max flow (nmflow).  Uses the S_l symmetry that
permutes coordinates: base elements are grouped into orbits, which is exact
for this flow problem (an S_l-invariant maximum flow exists).

Usage: check_nmp.py n l
"""
import sys, subprocess, itertools, os
from math import gcd
from qposet import minima_sets, L, partitions_with_minima, merge

HERE = os.path.dirname(os.path.abspath(__file__))


def orbit_rep(tup):
    return tuple(sorted(tup))


def orbit_size(tup):
    from collections import Counter
    from math import factorial
    c = Counter(tup)
    s = factorial(len(tup))
    for v in c.values():
        s //= factorial(v)
    return s


def rank_orbits(n, l, k):
    """dict orbit_rep -> total weight (orbit size * L(B)^l), for rank k."""
    out = {}
    for B in minima_sets(n):
        if len(B) - 1 != k:
            continue
        w = L(B, n) ** l
        parts = partitions_with_minima(B, n)
        for tup in itertools.combinations_with_replacement(parts, l):
            out[(B, tup)] = w * orbit_size(tup)
    return out


def lower_orbits(y):
    B, tup = y
    res = set()
    for idx in range(1, len(B)):
        b = B[idx]
        earlier = B[:idx]
        Bx = B[:idx] + B[idx + 1:]
        for ms in itertools.product(earlier, repeat=len(tup)):
            res.add((Bx, orbit_rep(tuple(merge(phi, b, m) for phi, m in zip(tup, ms)))))
    return res


def check(n, l, verbose=True):
    ranks = [rank_orbits(n, l, k) for k in range(n)]
    N = [sum(r.values()) for r in ranks]
    results = []
    for k in range(n - 1):
        X, Y = ranks[k], ranks[k + 1]
        xi = {x: i for i, x in enumerate(X)}
        yi = {y: j for j, y in enumerate(Y)}
        g = gcd(N[k], N[k + 1])
        edges = []
        for y, j in yi.items():
            for x in lower_orbits(y):
                edges.append((xi[x], j))
        lines = [f"{len(X)} {len(Y)} {len(edges)}"]
        lines.append(" ".join(str(X[x] * (N[k + 1] // g)) for x in X))
        lines.append(" ".join(str(Y[y] * (N[k] // g)) for y in Y))
        lines.extend(f"{i} {j}" for i, j in edges)
        r = subprocess.run([os.path.join(HERE, "nmflow")], input="\n".join(lines) + "\n",
                           capture_output=True, text=True)
        ok = r.stdout.strip().endswith("OK")
        results.append(ok)
        if verbose:
            print(f"n={n} l={l} ranks {k}->{k+1}: orbits {len(X)}->{len(Y)}, edges {len(edges)}: "
                  f"{'NM holds' if ok else 'NM FAILS'}", flush=True)
    return N, results


if __name__ == "__main__":
    n, l = int(sys.argv[1]), int(sys.argv[2])
    N, res = check(n, l)
    print(f"n={n} l={l} rank sizes {N}; normalized matching at all consecutive ranks: {all(res)}")
