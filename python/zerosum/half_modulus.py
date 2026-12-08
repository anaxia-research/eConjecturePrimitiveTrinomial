"""Theorem zs-quarter (version 6): s^(k)(Z_n) = n + k - 1 for n = 0 mod 4 and k = n/2.

Two checks of the proof, independent of it:
 (1) Lemma zs-triples: in Z_n, n = 2k, k >= 4, the sumset {0,a,a+1} + {0,b,b+1} with a, b not in {0,-1}
     has exactly five elements iff a = b in {1, -2, k, k-1} or {a,b} = {1,-2}; checked for 8 <= n <= 200.
 (2) The configurations of Step 2 of the proof, S = 0^k d^k R with |R| = k-1 and R avoiding {0, d}:
     an n-term zero sum exists for every d and every R when k is even, and fails for some R (with d = 1)
     when k is odd; checked for 2 <= k <= 11 by exhaustive search over R with pruning.
Usage: python3 half_modulus.py
"""
def pairs(kmax=100):
    for k in range(4, kmax + 1):
        n = 2 * k
        found = set()
        for a in range(1, n - 1):
            for b in range(a, n - 1):
                s = {(x + y) % n for x in (0, a, a + 1) for y in (0, b, b + 1)}
                if len(s) == 5:
                    found.add((a, b))
        if found != {(1, 1), (n - 2, n - 2), (k, k), (k - 1, k - 1), (1, n - 2)}:
            return False, n
    return True, None

def half(k):
    n = 2 * k
    full = (1 << n) - 1
    rot = lambda m, a: ((m << (a % n)) | (m >> (n - a % n))) & full
    for d in range(1, n, 2):                      # d even: k zeros and k copies of d sum to 0
        elems = [r for r in range(n) if r not in (0, d)]
        target = (-k * d) % n
        def dfs(start, depth, reach):
            if depth == k - 1:
                return not (reach >> target) & 1
            for i in range(start, len(elems)):
                r = elems[i]
                new = reach | rot(reach, r - d) | rot(reach, r)
                if (new >> target) & 1:
                    continue                      # every extension keeps the zero sum
                if dfs(i, depth + 1, new):
                    return True
            return False
        if dfs(0, 0, 1):
            return d                              # a zero-sum-free configuration exists
    return None

if __name__ == '__main__':
    ok, n = pairs()
    print('Lemma zs-triples verified for 8 <= n <= 200:', ok)
    for k in range(2, 12):
        bad = half(k)
        print('k = %2d, n = %2d: %s' % (k, 2 * k, 'every configuration has a zero sum' if bad is None
              else 'zero-sum free configuration with d = %d' % bad))
