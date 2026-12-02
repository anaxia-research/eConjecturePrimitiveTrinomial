#!/usr/bin/env python3
"""Shankar's posets Q_{n,l} (arXiv:2609.15651, Definition 1.4).

Elements: l-tuples (f_1,...,f_l) of subexceedant functions on [n] with a common
set B of block minima.  f < g iff ker(f_a) properly coarsens ker(g_a) for all a.
Labels do not enter the strict order, so we work with the base poset of
l-tuples of set partitions with common minima set B, each base element carrying
the weight L(B)^l, where L(B) = prod_{i in B} (1 + #{j < i : j not in B}) is the
number of subexceedant labellings of a partition with minima set B.

A partition with minima set B is stored as a tuple phi of length n with
phi[i-1] = minimum of the block containing i.
"""
import itertools, sys
from fractions import Fraction


def minima_sets(n):
    for r in range(n):
        for rest in itertools.combinations(range(2, n + 1), r):
            yield (1,) + rest


def L(B, n):
    Bs = set(B)
    out, d = 1, 0
    for i in range(1, n + 1):
        if i in Bs:
            out *= 1 + d
        else:
            d += 1
    return out


def partitions_with_minima(B, n):
    Bs = set(B)
    choices = []
    for i in range(1, n + 1):
        if i in Bs:
            choices.append((i,))
        else:
            choices.append(tuple(m for m in B if m < i))
    return list(itertools.product(*choices))


def merge(phi, b, m):
    return tuple(m if (v == b) else v for v in phi)


def build(n, l):
    """Return ranks: list over k of dict base_element -> weight, and
    down: dict y -> list of lower covers x (base level)."""
    ranks = [dict() for _ in range(n)]
    for B in minima_sets(n):
        k = len(B) - 1
        w = L(B, n) ** l
        parts = partitions_with_minima(B, n)
        for tup in itertools.product(parts, repeat=l):
            ranks[k][(B, tup)] = w
    return ranks


def lower_covers(y):
    B, tup = y
    out = []
    for idx in range(1, len(B)):
        b = B[idx]
        earlier = B[:idx]
        Bx = B[:idx] + B[idx + 1:]
        for ms in itertools.product(earlier, repeat=len(tup)):
            out.append((Bx, tuple(merge(phi, b, m) for phi, m in zip(tup, ms))))
    return out


if __name__ == "__main__":
    n, l = int(sys.argv[1]), int(sys.argv[2])
    ranks = build(n, l)
    print("rank sizes", [sum(r.values()) for r in ranks])
    print("base sizes", [len(r) for r in ranks])
