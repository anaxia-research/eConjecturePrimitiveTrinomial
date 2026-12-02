"""Odd families of 2^n paths from (0,0) to (n+1,n) (Section 4 of the paper).

    python3 v12_oddcat.py 5      # n <= 5 (a few seconds); n = 6 takes several minutes

For each n: the number of odd families of size 2^n (no family of size 2^n + 1 exists) is the
Catalan number C_{n+1} = 2, 5, 14, 42, 132, 429; every such family satisfies B(x, ybar) = 0 (so it
is a family R_M, Proposition rect-oddclass), has an index j at which all its members change
direction (Corollary cor:rect-delete), and every deletion F_(j) is an odd family of 2^(n-1)
paths to (n,n-1) (Proposition rect-delete).
"""
import sys, time
from math import comb
import numpy as np
from latticelib import rectpaths, Bmat, B, maxclique, cliques


def check(n):
    P = rectpaths(n + 1, n)
    A = (Bmat(P) == 1).astype(np.uint8)
    np.fill_diagonal(A, 0)
    t = time.time()
    s = maxclique(A)
    cnt, cls = cliques(A, 2 ** n)
    catalan = comb(2 * n + 2, n + 1) // (n + 2)
    bad = 0
    for cl in cls:
        F = [tuple(P[i]) for i in cl]
        if any(B(x, tuple(1 - c for c in y)) for x in F for y in F):
            bad += 1
            continue
        common = [j for j in range(2 * n) if all(x[j] != x[j + 1] for x in F)]
        if not common:
            bad += 1
            continue
        for j in range(2 * n):
            D = {x[:j] + x[j + 2:] for x in F if x[j] != x[j + 1]}
            if len(D) != 2 ** (n - 1) or any(B(x, y) != 1 for x in D for y in D if x != y):
                bad += 1
                break
    print('n=%d: maximum %d, families of size 2^n: %d (C_{n+1} = %d), failures %d  %.1fs'
          % (n, s, cnt, catalan, bad, time.time() - t), flush=True)
    assert s == 2 ** n and cnt == catalan and bad == 0


if __name__ == '__main__':
    for n in range(int(sys.argv[2]) if len(sys.argv) > 2 else 1, int(sys.argv[1]) + 1):
        check(n)
