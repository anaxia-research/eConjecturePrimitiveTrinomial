"""Proposition hi-2222: M_even(2,2,2,2) = 96.

M_even(2,2,2,2) <= 4 * M_odd(1,2,2,2) by sorting a family by its last letter
(proof of Proposition hi-perm6), and M_odd(1,2,2,2) = 24 by an exact maximum-clique
search on the 630 paths of the box (1,2,2,2). The block family with the pairs {0,1}
and {2,3} is an even family of 96 paths in the box (2,2,2,2).

    python3 v14_box2222.py          # needs networkx
"""
import itertools
import networkx as nx


def paths(box):
    letters = [c for c, k in enumerate(box) for _ in range(k)]
    return sorted(set(itertools.permutations(letters)))


def edges(w, d):
    pt, out = [0] * d, set()
    for c in w:
        out.add((tuple(pt), c))
        pt[c] += 1
    return out


def max_family(box, parity):
    W = paths(box)
    E = [edges(w, len(box)) for w in W]
    G = nx.Graph()
    G.add_nodes_from(range(len(W)))
    for i in range(len(W)):
        for j in range(i + 1, len(W)):
            if len(E[i] & E[j]) % 2 == parity:
                G.add_edge(i, j)
    clique, size = nx.max_weight_clique(G, weight=None)
    return len(W), size, [W[i] for i in clique]


def block_family(pairs, nblocks):
    blocks = [b for a, c in pairs for b in ((a, c), (c, a))]
    fam = set()
    for seq in itertools.product(blocks, repeat=nblocks):
        w = tuple(x for b in seq for x in b)
        fam.add(w)
    return fam


if __name__ == "__main__":
    n, size, fam = max_family((1, 2, 2, 2), 1)
    print(f"box (1,2,2,2): {n} paths, largest odd family {size}")
    assert n == 630 and size == 24
    blocks = [w for w in block_family([(0, 1), (2, 3)], 4)
              if all(w.count(c) == 2 for c in range(4))]
    E = [edges(w, 4) for w in blocks]
    assert len(blocks) == 96
    assert all(len(E[i] & E[j]) % 2 == 0 for i in range(96) for j in range(i + 1, 96))
    print("block family in (2,2,2,2): 96 paths, pairwise even; hence M_even(2,2,2,2) = 96")
