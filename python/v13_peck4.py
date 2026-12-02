"""Shankar's posets Q_{4,l} (Section 8 of the paper, Proposition eul-peck4).

    python3 v13_peck4.py 3

For l <= L: builds ranks 1 and 2 of Q_{4,l} from l-tuples of subexceedant maps of [4] with a
common set of block minima, checks that both ranks have 2*4^l + 3^l elements, that the explicit
matching of the proof consists of comparable pairs and is a bijection, and that a maximum
matching by comparable pairs (Hopcroft-Karp) is perfect.
"""
import itertools, sys
import networkx as nx

n = 4
MAPS = list(itertools.product(*[range(1, i + 1) for i in range(1, n + 1)]))


def kernel(f):
    blocks = {}
    for i, v in enumerate(f, 1):
        blocks.setdefault(v, []).append(i)
    return frozenset(frozenset(b) for b in blocks.values())


def minima(k):
    return frozenset(min(b) for b in k)


def below(k1, k2):
    """k1 arises from k2 by merging two blocks"""
    return len(k1) == len(k2) - 1 and all(any(b <= c for c in k1) for b in k2)


def P(s):
    return frozenset(frozenset(int(c) for c in blk) for blk in s.split('|'))


def explicit_matching(r1, r2):
    """the matching of the proof of Proposition eul-peck4"""
    phi = {P('14|2|3'): P('14|23'), P('1|24|3'): P('13|24'), P('1|2|34'): P('134|2')}
    by_min = lambda R, B: [e for e in R if minima(e[1][0]) == frozenset(B)]
    a12, a13, a14 = by_min(r1, {1, 2}), by_min(r1, {1, 3}), by_min(r1, {1, 4})
    b123, b124, b134 = by_min(r2, {1, 2, 3}), by_min(r2, {1, 2, 4}), by_min(r2, {1, 3, 4})
    M = list(zip(a13, b134))                                       # step (a)
    index12 = {e[1]: e for e in a12}                                # kernels determine the maps
    used = set()
    for e in b123:                                                  # step (c)
        k = tuple(phi[q] for q in e[1])
        M.append((index12[k], e)); used.add(k)
    typ = lambda ks: tuple(1 if k in (P('134|2'), P('13|24'), P('13|2|4')) else 2 for k in ks)
    free124 = {}
    for e in b124:
        free124.setdefault(typ(e[1]), []).append(e)
    for e in a12:                                                   # step (d)
        if e[1] not in used:
            M.append((e, free124[typ(e[1])].pop()))
    rest = [e for v in free124.values() for e in v]
    M += list(zip(a14, rest))                                       # step (b)
    return M


for l in range(1, int(sys.argv[1]) + 1):
    ranks = {1: [], 2: []}
    for tup in itertools.product(MAPS, repeat=l):
        ks = tuple(kernel(f) for f in tup)
        if len({minima(k) for k in ks}) != 1:
            continue
        r = len(minima(ks[0])) - 1
        if r in ranks:
            ranks[r].append((tup, ks))
    N1, N2 = len(ranks[1]), len(ranks[2])
    assert N1 == N2 == 2 * 4 ** l + 3 ** l
    M = explicit_matching(ranks[1], ranks[2])
    ok = (len(M) == N1 and len({a for a, _ in M}) == N1 and len({b for _, b in M}) == N2
          and all(all(below(x, y) for x, y in zip(a[1], b[1])) for a, b in M))
    G = nx.Graph()
    L = [('a', i) for i in range(N1)]
    G.add_nodes_from(L); G.add_nodes_from(('b', j) for j in range(N2))
    for i, (_, k1) in enumerate(ranks[1]):
        for j, (_, k2) in enumerate(ranks[2]):
            if all(below(x, y) for x, y in zip(k1, k2)):
                G.add_edge(('a', i), ('b', j))
    mm = len(nx.bipartite.hopcroft_karp_matching(G, top_nodes=L)) // 2
    print('l=%d: ranks 1 and 2 have %d elements; explicit matching valid: %s; maximum matching %d'
          % (l, N1, ok, mm), flush=True)
    assert ok and mm == N1
