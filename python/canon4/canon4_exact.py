#!/usr/bin/env python3
"""Exact (hash-free) version of canon4_classify2.py.  For every Lambda in S_4 (2^24 sets) the
multiset of the 24 classes of sigma^{-1}Lambda is computed exactly (sorted rows of class ids,
np.unique).  For each distinct multiset: the exact reduced vector (integer vector) and the exact
sequence for k <= KMAX.  Reports: #distinct class multisets, #distinct reduced vectors,
#distinct sequences, and whether reduced vectors and sequences are in bijection."""
import json, os
import numpy as np
from itertools import permutations

PERMS = list(permutations((1, 2, 3, 4)))
PSTR = ["".join(map(str, p)) for p in PERMS]
PIDX = {p: i for i, p in enumerate(PERMS)}
F = [int(l.split()[0], 16) for l in open("data4/M_4.txt")]
nF = len(F); ALL = (1 << nF) - 1
avoid = [sum(1 << i for i, S in enumerate(F) if not (S >> t) & 1) for t in range(24)]
src = os.environ.get("CLS", "classes.json")
cls = json.load(open(src)); KMAX = len(cls[0]["seq"])
Aid = {c["A"]: i for i, c in enumerate(cls)}
def bits(S): return {PSTR[t] for t in range(24) if (S >> t) & 1}
def rc(t): return "".join(str(5 - int(c)) for c in reversed(t))
def rcS(S):
    r = 0
    for t in bits(S): r |= 1 << PSTR.index(rc(t))
    return r
key3 = {"2134", "1243", "1324"}
FORM = {1: (1,0,0,0,0,0), 2: (-1,1,0,0,0,0), 3: (1,-2,0,1,0,0), 4: (1,-2,1,0,0,0),
        5: (0,0,0,-1,1,0), 6: (0,0,0,0,-1,1)}
orbits = sorted({min(S, rcS(S)) for S in F if key3 <= bits(S)})
oidx = {o: i for i, o in enumerate(orbits)}
dim = 6 + len(orbits)
def atomvec(S):
    v = [0] * dim
    if not key3 <= bits(S):
        for c, x in enumerate(FORM[len(bits(S))]): v[c] = x
    else:
        v[6 + oidx[min(S, rcS(S))]] = 1
    return v
AV = [atomvec(S) for S in F]
CV = []
for c in cls:
    v = [0] * dim
    for i in range(nF):
        if (c["A"] >> i) & 1:
            v = [a + b for a, b in zip(v, AV[i])]
    CV.append(v)
trans = np.zeros((len(cls), 24), dtype=np.uint8)
for i, c in enumerate(cls):
    for t in range(24): trans[i, t] = Aid[c["A"] & avoid[t]]
N = 1 << 24
classid = np.zeros(N, dtype=np.uint8); classid[0] = Aid[ALL]
for t in range(24):
    lo = 1 << t; classid[lo:2 * lo] = trans[classid[0:lo], t]
def compose(s, t): return tuple(s[t[i] - 1] for i in range(4))
def inverse(s):
    r = [0] * 4
    for i, v in enumerate(s): r[v - 1] = i + 1
    return tuple(r)
lam = np.arange(N, dtype=np.uint32)
M = np.zeros((N, 24), dtype=np.uint8)
for si_, s in enumerate(PERMS):
    si = inverse(s)
    perm = [PIDX[compose(si, PERMS[t])] for t in range(24)]
    mapped = np.zeros(N, dtype=np.uint32)
    for t in range(24):
        mapped |= ((lam >> np.uint32(t)) & np.uint32(1)) << np.uint32(perm[t])
    M[:, si_] = classid[mapped]
del lam, mapped
M.sort(axis=1)
rows = np.ascontiguousarray(M).view(np.dtype((np.void, 24))).ravel()
uq = np.unique(rows)
ms = [np.frombuffer(u.tobytes(), dtype=np.uint8) for u in uq]
print("distinct multisets of classes:", len(ms))
red = {}; sq = {}
for m in ms:
    v = tuple(sum(CV[c][d] for c in m) for d in range(dim))
    s = tuple(sum(cls[c]["seq"][k] for c in m) for k in range(KMAX))
    red.setdefault(v, set()).add(s)
    sq.setdefault(s, set()).add(v)
print("distinct reduced vectors:", len(red))
print("distinct sequences (k <= %d):" % KMAX, len(sq))
print("each reduced vector has one sequence:", all(len(x) == 1 for x in red.values()))
print("each sequence has one reduced vector:", all(len(x) == 1 for x in sq.values()))
json.dump({"KMAX": KMAX, "multisets": len(ms), "reduced": len(red), "sequences": len(sq)},
          open(f"canon4_exact_k{KMAX}.json", "w"))
