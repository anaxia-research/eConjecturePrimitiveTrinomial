#!/usr/bin/env python3
"""Classes of forbidden sets Omega subset S_4 for lattice words on four letters.
Omega ~ Omega' iff they meet the same sets M(w) (w in Lat_4^k).  Uses data4/M_k.txt.
For each class: a minimal forbidden set (fewest patterns, then lexicographic), the allowed
family A(Omega) = {S in F : S cap Omega = empty}, and |Lat_4^k(Omega)| for k = 1..K.
Output: classes.txt (human readable) and classes.json.
"""
import sys, json
from itertools import permutations

PERMS = ["".join(map(str, p)) for p in permutations((1, 2, 3, 4))]
K = int(sys.argv[1]) if len(sys.argv) > 1 else 16

def load(k):
    d = {}
    for line in open(f"data4/M_{k}.txt"):
        m, c = line.split()
        d[int(m, 16)] = int(c)
    return d

D = [None] + [load(k) for k in range(1, K + 1)]
F = sorted(D[4].keys())
for k in range(4, K + 1):
    assert sorted(D[k].keys()) == F
FULL = (1 << 24) - 1

# A(Omega) as bitmask over the 92 sets.  Enumerate all 2^24 Omega efficiently:
# A(Omega) = AND over tau in Omega of avoid[tau], avoid[tau] = {S : tau notin S}.
avoid = []
for t in range(24):
    b = 0
    for i, S in enumerate(F):
        if not (S >> t) & 1:
            b |= 1 << i
    avoid.append(b)
ALL = (1 << len(F)) - 1

# iterate over Omega via Gray code to get every class, keep minimal representative
classes = {}
cur = ALL
# A(Omega) for Omega in increasing popcount, then lexicographic: do BFS by size using memo of
# reachable A values: A(Omega) depends only on Omega; enumerate all 2^24 with incremental AND
# along a DFS over taus.
best = {}
def dfs(t, omega, A, size):
    # omega: bitmask of chosen taus among 0..t-1
    if t == 24:
        key = A
        if key not in best or (size, omega) < best[key]:
            best[key] = (size, omega)
        return
    dfs(t + 1, omega, A, size)
    dfs(t + 1, omega | (1 << t), A & avoid[t], size + 1)
sys.setrecursionlimit(100)
dfs(0, 0, ALL, 0)

def omega_str(om):
    return "{" + ",".join(PERMS[t] for t in range(24) if (om >> t) & 1) + "}"

rows = []
for A, (size, om) in best.items():
    seq = []
    for k in range(1, K + 1):
        s = 0
        for i, S in enumerate(F):
            if (A >> i) & 1:
                s += D[k].get(S, 0)
        # k<4: F_k is contained in F_4 (doubling first occurrences), so .get is exact;
        # cross-check with the direct count
        assert s == sum(c for S, c in D[k].items() if not (S & om))
        seq.append(s)
    rows.append((seq, size, om, A))
rows.sort()
nseq = len(set(tuple(r[0]) for r in rows))
with open("classes.txt", "w") as f:
    f.write(f"{len(rows)} classes of forbidden sets, {nseq} distinct sequences (k=1..{K})\n")
    for seq, size, om, A in rows:
        f.write(f"{omega_str(om):40s} |A|={bin(A).count('1'):3d}  {seq[:10]}\n")
json.dump([{"omega": omega_str(om), "size": size, "A": A, "seq": seq} for seq, size, om, A in rows],
          open("classes.json", "w"))
print(len(rows), "classes;", nseq, "distinct sequences")
