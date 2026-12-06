"""Theorem zs-composite: for k >= 2, 0 <= t <= k-2, q = 2k-1, h = 2t+1, n = q h, the sequence in which
every element of H u (1+H), H = qZ_n, occurs k times has length n+h and no n terms with sum 0.
Checked here by exact subset-sum propagation for 3 <= k <= K (default 6).  Usage: python3 composite_family.py 6
"""
import sys
from check_small import has_zero_nsum
K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
for k in range(3, K + 1):
    for t in range(0, k - 1):
        h = 2 * t + 1; q = 2 * k - 1; n = q * h
        v = [0] * n
        for x in range(0, n, q): v[x] = k; v[x + 1] = k
        L = sum(v); assert L == n + h and not has_zero_nsum(n, v)
        print(f"k={k} t={t} n={n}: zero-free sequence of length {L}, so s^(k)(Z_n) >= {L+1} = n+k{L+1-n-k:+d}")
