#!/usr/bin/env python3
"""Exact distribution of M(w) (set of S_4-patterns contained) over Lat_4^k, by a transfer
over prefixes.  State: (n1,n2,n3,n4, S) where S is the set of injective words over [4]
(length 1..4) occurring as subsequences of the prefix.  Output: data4/M_k.txt with lines
"<24-bit mask hex> <count>", same bit convention as lat4_brute.c (lexicographic rank).
Usage: lat4_dp.py KMAX
"""
import sys, os
from itertools import permutations
from collections import defaultdict

PERMS = list(permutations((1, 2, 3, 4)))          # lexicographic
PIDX = {p: i for i, p in enumerate(PERMS)}
WORDS = []
for L in range(1, 5):
    for p in permutations((1, 2, 3, 4), L):
        WORDS.append(p)
WIDX = {u: i for i, u in enumerate(WORDS)}
EXT = [[-1] * 5 for _ in WORDS]
for u in WORDS:
    for a in range(1, 5):
        if a not in u and len(u) < 4:
            EXT[WIDX[u]][a] = WIDX[u + (a,)]
SINGLE = {a: WIDX[(a,)] for a in range(1, 5)}
P4BITS = [(WIDX[p], PIDX[p]) for p in PERMS]

_cache = {}
def step(S, a):
    key = (S, a)
    r = _cache.get(key)
    if r is not None:
        return r
    T = S | (1 << SINGLE[a])
    R = S
    while R:
        low = R & -R
        u = low.bit_length() - 1
        R ^= low
        v = EXT[u][a]
        if v >= 0:
            T |= 1 << v
    _cache[key] = T
    return T

def Mmask(S):
    m = 0
    for wi, pi in P4BITS:
        if (S >> wi) & 1:
            m |= 1 << pi
    return m

def run(k):
    cur = {(0, 0, 0, 0, 0): 1}
    for pos in range(4 * k):
        nxt = defaultdict(int)
        for (n1, n2, n3, n4, S), c in cur.items():
            n = [n1, n2, n3, n4]
            for a in range(1, 5):
                if n[a - 1] >= k:
                    continue
                if a > 1 and n[a - 2] <= n[a - 1]:
                    continue
                m = list(n); m[a - 1] += 1
                nxt[(m[0], m[1], m[2], m[3], step(S, a))] += c
        cur = nxt
    dist = defaultdict(int)
    for (n1, n2, n3, n4, S), c in cur.items():
        dist[Mmask(S)] += c
    return dist, len(cur)

if __name__ == "__main__":
    K = int(sys.argv[1])
    os.makedirs("data4", exist_ok=True)
    for k in range(1, K + 1):
        dist, ns = run(k)
        with open(f"data4/M_{k}.txt", "w") as f:
            for m in sorted(dist):
                f.write("%06x %d\n" % (m, dist[m]))
        print(k, "distinct M(w):", len(dist), "total", sum(dist.values()), "final states", ns, flush=True)
