"""Check of Proposition hi-perm8: every odd family of permutations of [7] has at most 48 members.

A permutation x of {0,...,6} is the word x[0] x[1] ... x[6]; B(x,y) counts common edges of the
two lattice paths in the box (1,...,1).  The file perm7_certificate.npz holds an integer matrix U
(144 x 5040); row j is a function u_j on S_7, indexed in the order of itertools.permutations.
With h(g) = sum_j sum_x u_j(x) u_j(x o g), the lemma in the paper gives
|A| <= 1 + h(e) / (-max_{g in S_odd} h(g)) for every odd family A.
Everything below is exact integer arithmetic.
"""
import itertools, os, sys
from fractions import Fraction
import numpy as np

d = 7
G = list(itertools.permutations(range(d)))
idx = {g: i for i, g in enumerate(G)}
ident = tuple(range(d))

def common_edges(x, y):
    c = 0; sx = set(); sy = set()
    for i in range(d):
        if sx == sy and x[i] == y[i]:
            c += 1
        sx.add(x[i]); sy.add(y[i])
    return c

def compose(x, g):            # (x o g)(i) = x(g(i))
    return tuple(x[g[i]] for i in range(d))

S_odd = [g for g in G if g != ident and common_edges(ident, g) % 2 == 1]
path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'perm7_certificate.npz')
U = np.load(path)['U'].astype(np.int64)
assert U.shape[1] == len(G)
assert int(np.abs(U).max()) ** 2 * len(G) * U.shape[0] < 2 ** 62     # no overflow in int64

def h(g):
    perm = np.array([idx[compose(x, g)] for x in G])
    return int((U * U[:, perm]).sum())

he = h(ident)
M = max(h(g) for g in S_odd)
assert M < 0
bound = 1 + Fraction(he, -M)
print('functions:', U.shape[0], ' |S_odd| =', len(S_odd))
print('h(e) =', he, '  max over S_odd of h =', M)
print('odd families in the box 1^7 have at most', bound, '=', float(bound), 'members')
assert bound < 49
print('hence M_od(1^7) <= 48')

# sanity check of the group description on a sample: B(x,y) = B(e, x^{-1} o y)
inv = lambda x: tuple(sorted(range(d), key=lambda i: x[i]))
for a in range(0, len(G), 97):
    for b in range(0, len(G), 89):
        x, y = G[a], G[b]
        assert common_edges(x, y) == common_edges(ident, compose(inv(x), y))
print('group description of common edges checked on a sample')
