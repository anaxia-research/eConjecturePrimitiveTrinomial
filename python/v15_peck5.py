"""Theorem eul-peck5: symmetric chain decomposition of Q_{5,l} for every l, from seven product routes.

Part 1 (exact, all l): the seven one-coordinate flows on chains f<g<h of Q_{5,1}
have the stated end sums (1 at every lower map, u at every upper map) and middle loads <= v.
Part 2 (exact, all l): the coefficient identities and the middle inequalities.
Part 3 (l = 1, 2 by default): build the product flow on Q_{5,l}, check it, extract integral disjoint
chains by max flow, and check that they give a symmetric chain decomposition.
"""
import itertools, sys
from fractions import Fraction as Fr

n = 5
def subexceedant(n):
    return list(itertools.product(*[range(1, i + 1) for i in range(1, n + 1)]))
def kernel(f):
    bl = {}
    for i, v in enumerate(f, 1): bl.setdefault(v, []).append(i)
    return frozenset(frozenset(b) for b in bl.values())
def minima(k): return frozenset(min(b) for b in k)
def covers(K, k):  # K covers k: k = K with the block of b merged into a block of smaller minimum
    if len(K) != len(k) + 1: return False
    for X in K:
        for Y in K:
            if Y is not X and min(Y) < min(X) and (K - {X, Y}) | {X | Y} == k: return True
    return False
def P(s):  # parse '134|2|5'
    return frozenset(frozenset(int(c) for c in b) for b in s.split('|'))
maps = subexceedant(n)
ker = {f: kernel(f) for f in maps}
def fibre(B): return [f for f in maps if minima(ker[f]) == B]
def S(*a): return frozenset(a)
w = {}
for f in maps: w[ker[f]] = w.get(ker[f], 0) + 1   # twins per kernel

# one-coordinate flows, kernel level: (lower, middle, upper, weight); weight in units where
# each lower kernel sends w(lower) in total.
R = {}
R[1] = (S(1,5), S(1,3,5), S(1,2,3,5), Fr(2,3), Fr(4,9), [
    ('1234|5','124|3|5','14|2|3|5',Fr(4,3)), ('1234|5','124|3|5','1|24|3|5',Fr(4,3)),
    ('1234|5','12|34|5','1|2|34|5',Fr(4,3))])
R[2] = (S(1,2), S(1,2,5), S(1,2,3,5), Fr(4,3), Fr(2,3), [
    ('1345|2','134|2|5','14|2|3|5',Fr(1,3)), ('1345|2','134|2|5','1|2|34|5',Fr(2,3)),
    ('134|25','134|2|5','14|2|3|5',Fr(1,3)), ('134|25','134|2|5','1|2|34|5',Fr(2,3)),
    ('135|24','13|24|5','1|24|3|5',Fr(1)), ('13|245','13|24|5','1|24|3|5',Fr(1)),
    ('145|23','14|23|5','14|2|3|5',Fr(1)), ('14|235','14|23|5','14|2|3|5',Fr(1)),
    ('15|234','1|234|5','1|24|3|5',Fr(1,3)), ('15|234','1|234|5','1|2|34|5',Fr(2,3)),
    ('1|2345','1|234|5','1|24|3|5',Fr(1,3)), ('1|2345','1|234|5','1|2|34|5',Fr(2,3))])
R[3] = (S(1,3), S(1,3,4), S(1,2,3,4), Fr(2), Fr(1), [
    ('1245|3','125|3|4','15|2|3|4',Fr(1)), ('1245|3','125|3|4','1|25|3|4',Fr(1)),
    ('125|34','125|3|4','15|2|3|4',Fr(1)), ('125|34','125|3|4','1|25|3|4',Fr(1)),
    ('124|35','12|35|4','1|2|35|4',Fr(2)), ('12|345','12|3|45','1|2|3|45',Fr(2))])
R[4] = (S(1,2), S(1,2,4), S(1,2,4,5), Fr(1), Fr(1), [
    ('1345|2','135|2|4','13|2|4|5',Fr(1)), ('135|24','135|2|4','13|2|4|5',Fr(1)),
    ('134|25','13|25|4','13|2|4|5',Fr(1)), ('13|245','13|25|4','13|2|4|5',Fr(1)),
    ('145|23','15|23|4','1|23|4|5',Fr(1)), ('15|234','15|23|4','1|23|4|5',Fr(1)),
    ('14|235','1|235|4','1|23|4|5',Fr(1)), ('1|2345','1|235|4','1|23|4|5',Fr(1))])
R[5] = (S(1,3), S(1,3,5), S(1,3,4,5), Fr(1), Fr(2,3), [
    ('1245|3','124|3|5','12|3|4|5',Fr(2)), ('124|35','124|3|5','12|3|4|5',Fr(2)),
    ('125|34','12|34|5','12|3|4|5',Fr(2)), ('12|345','12|34|5','12|3|4|5',Fr(2))])
R[6] = (S(1,4), S(1,4,5), S(1,2,4,5), Fr(3,4), Fr(2,3), [
    ('1235|4','123|4|5','13|2|4|5',Fr(3,2)), ('1235|4','123|4|5','1|23|4|5',Fr(3,2)),
    ('123|45','123|4|5','13|2|4|5',Fr(3,2)), ('123|45','123|4|5','1|23|4|5',Fr(3,2))])
R[7] = (S(1,4), S(1,4,5), S(1,3,4,5), Fr(3,4), Fr(2,3), [
    ('1235|4','123|4|5','12|3|4|5',Fr(3)), ('123|45','123|4|5','12|3|4|5',Fr(3))])

# Part 1
for r, (B1, B2, B3, u, v, rows) in R.items():
    lo = {}; mid = {}; up = {}
    for a, b, c, x in rows:
        a, b, c = P(a), P(b), P(c)
        assert minima(a) == B1 and minima(b) == B2 and minima(c) == B3, (r, a, b, c)
        assert covers(b, a) and covers(c, b), (r, a, b, c)
        lo[a] = lo.get(a, 0) + x; mid[b] = mid.get(b, 0) + x; up[c] = up.get(c, 0) + x
    K1 = {ker[f] for f in fibre(B1)}; K3 = {ker[f] for f in fibre(B3)}
    assert set(lo) == K1 and all(lo[k] == w[k] for k in K1), r          # 1 per lower map
    assert set(up) == K3 and all(up[k] == u * w[k] for k in K3), r      # u per upper map
    assert all(mid[k] <= v * w[k] for k in mid), r                      # <= v per middle map
    assert max(mid[k] / w[k] for k in mid) == v, r
print('Part 1: seven one-coordinate flows checked exactly')

# Part 2: kappa_r as functions of l; identities and inequalities for l = 1..200 exactly,
# and for all l by the argument in the paper.
def kap(l):
    h = Fr(1, 2) ** l; t = Fr(3, 4) ** l; q = Fr(2, 3) ** l
    return {1: Fr(1), 2: t - h, 3: h, 4: 1 - t + h, 5: 1 - h, 6: 1 - q, 7: q}
for l in range(1, 201):
    k = kap(l)
    assert all(x >= 0 for x in k.values())
    lowers = {}; uppers = {}; mids = {}
    for r, (B1, B2, B3, u, v, rows) in R.items():
        lowers[B1] = lowers.get(B1, 0) + k[r]
        uppers[B3] = uppers.get(B3, 0) + k[r] * u ** l
        mids[B2] = mids.get(B2, 0) + k[r] * v ** l
    assert all(x == 1 for x in lowers.values()) and len(lowers) == 4
    assert all(x == 1 for x in uppers.values()) and len(uppers) == 4
    assert all(x <= 1 for x in mids.values())
print('Part 2: coefficient identities and middle bounds checked for l <= 200')

# Part 3: explicit chains for small l via max flow
def run(l):
    import networkx as nx
    rank = {f: len(minima(ker[f])) - 1 for f in maps}
    def elems(r):
        out = []
        for B in {minima(ker[f]) for f in maps if rank[f] == r}:
            Fb = fibre(B)
            out += list(itertools.product(Fb, repeat=l))
        return out
    P1, P2, P3 = elems(1), elems(2), elems(3)
    # product flow value on a triple of tuples
    flow = {}
    tw = {f: w[ker[f]] for f in maps}
    for r, (B1, B2, B3, u, v, rows) in R.items():
        kr = kap(l)[r]
        one = {}  # one-coordinate flow on maps
        for a, b, c, x in rows:
            a, b, c = P(a), P(b), P(c)
            for f in maps:
                if ker[f] != a: continue
                for g in maps:
                    if ker[g] != b: continue
                    for h in maps:
                        if ker[h] == c:
                            one[(f, g, h)] = one.get((f, g, h), 0) + x / (tw[f] * tw[g] * tw[h])
        items = list(one.items())
        for combo in itertools.product(items, repeat=l):
            x = tuple(t[0][0] for t in combo); y = tuple(t[0][1] for t in combo); z = tuple(t[0][2] for t in combo)
            val = kr
            for t in combo: val *= t[1]
            flow[(x, y, z)] = flow.get((x, y, z), 0) + val
    lo = {}; mi = {}; up = {}
    for (x, y, z), val in flow.items():
        lo[x] = lo.get(x, 0) + val; mi[y] = mi.get(y, 0) + val; up[z] = up.get(z, 0) + val
    assert set(lo) == set(P1) and all(v == 1 for v in lo.values())
    assert set(up) == set(P3) and all(v == 1 for v in up.values())
    assert all(v <= 1 for v in mi.values())
    # integral chains: max flow with unit node capacities on the middle rank
    G = nx.DiGraph()
    for x in P1: G.add_edge('s', ('a', x), capacity=1)
    for z in P3: G.add_edge(('c', z), 't', capacity=1)
    for y in P2: G.add_edge(('b', y), ('b2', y), capacity=1)
    for (x, y, z) in flow:
        G.add_edge(('a', x), ('b', y), capacity=1); G.add_edge(('b2', y), ('c', z), capacity=1)
    val, fd = nx.maximum_flow(G, 's', 't')
    assert val == len(P1) == len(P3)
    # decode chains and check comparability
    used = set(); chains = []
    for x in P1:
        y = [k[1] for k, f in fd[('a', x)].items() if f == 1][0]
        z = [k[1] for k, f in fd[('b2', y)].items() if f == 1][0]
        assert y not in used; used.add(y); chains.append((x, y, z))
        for a in range(l):
            assert covers(ker[y[a]], ker[x[a]]) and covers(ker[z[a]], ker[y[a]])
        assert len({minima(ker[t]) for t in x}) == 1 and len({minima(ker[t]) for t in y}) == 1 and len({minima(ker[t]) for t in z}) == 1
    assert len({c[2] for c in chains}) == len(P3)
    print(f'l={l}: ranks', 1, len(P1), len(P2), len(P3), 1, '- symmetric chain decomposition found')
for l in range(1, (int(sys.argv[1]) if len(sys.argv) > 1 else 2) + 1):
    run(l)
