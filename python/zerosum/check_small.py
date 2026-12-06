"""Independent check (pure Python) of Proposition zs-small for 4 <= n <= N (default 9):
prints s^(k)(Z_n) - (n+k) for 2 <= k <= n-1, and checks the lower bound 2 f_k(n-1) + 1 of
Lemma zs-twosided.  s^(k)(Z_n) is the least m such that every sequence of length m over Z_n
with all multiplicities <= k has n terms with sum 0.  By translation, 0 has the largest
multiplicity.  Usage: python3 check_small.py 9
"""
import sys
def vecs(n, m, k):
    def rec(i, rem, cap, pre):
        if i == n:
            if rem == 0: yield pre
            return
        for x in range(min(rem, cap), -1, -1):
            if rem - x > (n - i - 1) * cap: break
            yield from rec(i + 1, rem - x, cap, pre + [x])
    for v0 in range(min(k, m), 0, -1):
        for rest in rec(1, m - v0, v0, []):
            yield [v0] + rest
def has_zero_nsum(n, v):
    reach = [0] * (n + 1); reach[0] = 1; full = (1 << n) - 1
    for g, mult in enumerate(v):
        for _ in range(mult):
            for c in range(n, 0, -1):
                r = reach[c - 1]
                reach[c] |= (((r << g) | (r >> (n - g))) & full) if g else r
    return reach[n] & 1
def exact(n, k):
    for m in range(2 * n - 1, 0, -1):
        if any(not has_zero_nsum(n, v) for v in vecs(n, m, k)):
            return m + 1
def f(k, N):   # most positive integers, each value at most k times, with sum <= N
    c = s = 0; v = 1
    while True:
        for _ in range(k):
            if s + v > N: return c
            s += v; c += 1
        v += 1
if __name__ != "__main__": N = 0
else: N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
for n in range(4, N + 1):
    row = []
    for k in range(2, n):
        s = exact(n, k); assert s >= 2 * f(k, n - 1) + 1
        row.append(f"k{k}:{s - n - k:+d}")
    print(f"n={n}:", " ".join(row), flush=True)
