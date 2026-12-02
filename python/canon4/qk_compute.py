#!/usr/bin/env python3
"""Exact computation of Q_k(x) = sum over 321-avoiding words of Lat_3^k of x^des(w).

Three independent methods:
  brute(k)   : enumerate all words of Lat_3^k, test 321 directly (k <= 6)
  transfer(k): dynamic programming over prefixes, state = (counts, last letter,
               automaton state for 321-avoidance)
  phases(k)  : three-phase product formula (sum over a,b,c of products of
               ballot polynomials), see REPORT.md
All arithmetic is exact (Python integers).
"""
import sys
from math import comb
from functools import lru_cache


def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0


def lattice_words(k, n=3):
    cnt = [0] * (n + 1)
    w = []

    def rec():
        if len(w) == n * k:
            yield tuple(w)
            return
        for a in range(1, n + 1):
            if cnt[a] < k and (a == 1 or cnt[a - 1] > cnt[a]):
                cnt[a] += 1
                w.append(a)
                yield from rec()
                w.pop()
                cnt[a] -= 1
    yield from rec()


def contains_321(w):
    seen3 = False
    seen32 = False
    for a in w:
        if a == 1 and seen32:
            return True
        if a == 2 and seen3:
            seen32 = True
        if a == 3:
            seen3 = True
    return False


def des(w):
    return sum(1 for i in range(len(w) - 1) if w[i] > w[i + 1])


def polyadd(p, q):
    if len(p) < len(q):
        p, q = q, p
    r = list(p)
    for i, c in enumerate(q):
        r[i] += c
    return r


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def brute(k):
    coeffs = {}
    for w in lattice_words(k):
        if not contains_321(w):
            d = des(w)
            coeffs[d] = coeffs.get(d, 0) + 1
    m = max(coeffs)
    return [coeffs.get(i, 0) for i in range(m + 1)]


def transfer(k):
    """DP over prefixes. Automaton for 321-avoidance: s=0 no 3 yet, s=1 seen 3,
    s=2 seen 3 then 2 (then a 1 is forbidden). State: (n1,n2,n3,last,s) -> poly."""
    from collections import defaultdict
    cur = {(0, 0, 0, 0, 0): [1]}
    for step in range(3 * k):
        nxt = defaultdict(lambda: [0])
        for (n1, n2, n3, last, s), p in cur.items():
            for a in (1, 2, 3):
                cnts = [n1, n2, n3]
                if cnts[a - 1] >= k:
                    continue
                if a == 2 and n1 <= n2:
                    continue
                if a == 3 and n2 <= n3:
                    continue
                if a == 1 and s == 2:
                    continue
                ns = s
                if a == 3 and s == 0:
                    ns = 1
                if a == 2 and s == 1:
                    ns = 2
                cnts[a - 1] += 1
                d = 1 if (last > a) else 0
                q = ([0] + p) if d else p
                key = (cnts[0], cnts[1], cnts[2], a, ns)
                nxt[key] = polyadd(nxt[key], q)
        cur = nxt
    tot = [0]
    for key, p in cur.items():
        tot = polyadd(tot, p)
    return trim(tot)


# ---------------- three-phase product formula ----------------
def ballot_U(u, d):
    """[x^j] U_{u,d}: ballot words (U=1st letter class) with u U's, d D's, last letter U,
    weighted by number of factors DU."""
    if u < 1 or d < 0 or d > u:
        return [0]
    return trim([C(u - 1, j) * C(d, j) - C(u, j) * C(d - 1, j) for j in range(d + 2)])


def ballot_D(u, d):
    if u < 1 or d < 0 or d > u:
        return [0]
    return trim([C(u - 1, j) * C(d - 1, j) - C(u - 1, j - 1) * C(d - 1, j + 1) for j in range(d + 2)])


def polymul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return r


def W(m, c):
    """Phase II: word 3 v, v has m ones and c-1 threes; weight x^(#31 + [ends in 3])."""
    if m == 0:
        return [0, 1]
    res = [0] * (m + c + 2)
    for j in range(0, m + c + 1):
        e3 = C(c - 1, j) * C(m - 1, j - 1)   # ends in 3: j runs of ones, j+1 runs of threes
        e1 = C(c - 1, j - 1) * C(m - 1, j - 1)  # ends in 1
        if e3:
            res[j + 1] += e3
        if e1:
            res[j] += e1
    return trim(res)


def phases(k):
    if k == 0:
        return [1]
    # term with empty third phase: Narayana polynomial
    tot = trim(polyadd(ballot_U(k, k), ballot_D(k, k)))
    for a in range(1, k + 1):
        for b in range(1, min(a, k - 1) + 1):
            PI = polyadd(ballot_U(a, b), ballot_D(a, b))
            for c in range(1, b + 1):
                P2 = W(k - a, c)
                P3 = ballot_D(k - c, k - b)
                tot = polyadd(tot, polymul(polymul(PI, P2), P3))
    return trim(tot)


if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for k in range(1, K + 1):
        b = brute(k) if k <= 6 else None
        t = transfer(k) if k <= 14 else None
        p = phases(k)
        ok = (b is None or b == p) and (t is None or t == p)
        print(k, sum(p), p, "agree" if ok else "MISMATCH", flush=True)
