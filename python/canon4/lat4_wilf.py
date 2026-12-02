#!/usr/bin/env python3
"""Group the 146 classes by counting sequence; explain coincidences by the reverse-complement
symmetry rc(w)_i = 5 - w_{N+1-i}, which preserves Lat_4^k and maps tau to rc(tau)."""
import json
from itertools import permutations
from collections import defaultdict
PERMS = ["".join(map(str, p)) for p in permutations((1, 2, 3, 4))]
F = [int(l.split()[0], 16) for l in open('data4/M_4.txt')]
def rc(t): return "".join(str(5 - int(c)) for c in reversed(t))
def rcmask(S):
    r = 0
    for i, t in enumerate(PERMS):
        if (S >> i) & 1: r |= 1 << PERMS.index(rc(t))
    return r
# rc maps F to F
assert sorted(rcmask(S) for S in F) == sorted(F)
cls = json.load(open("classes.json"))
def Aof(om):
    ob = sum(1 << PERMS.index(t) for t in om)
    return sum(1 << i for i, S in enumerate(F) if not S & ob)
byA = {c["A"]: c for c in cls}
groups = defaultdict(list)
for c in cls: groups[tuple(c["seq"])].append(c)
nontriv = 0
for seq, cs in groups.items():
    if len(cs) < 2: continue
    # rc-orbits inside the group
    orbits = []
    seen = set()
    for c in cs:
        if c["A"] in seen: continue
        om = [t for t in c["omega"].strip("{}").split(",") if t]
        A2 = Aof([rc(t) for t in om])
        orb = {c["A"], A2}
        seen |= orb
        orbits.append([byA[a]["omega"] for a in orb])
    if len(orbits) > 1:
        nontriv += 1
        print("NONTRIVIAL Wilf class", seq[:7], orbits)
print("groups with >1 rc-orbit:", nontriv)
self_rc = sum(1 for c in cls if Aof([rc(t) for t in c["omega"].strip("{}").split(",") if t]) == c["A"])
print("self-rc classes:", self_rc, " rc-pairs:", (len(cls) - self_rc) // 2)
