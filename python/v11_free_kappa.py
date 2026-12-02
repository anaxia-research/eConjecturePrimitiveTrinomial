"""Free endpoints and pairs of odd families (Sections 4 and 5 of the paper).

    python3 v11_free_kappa.py free 9     # maximum sets of words of odd length m <= 9 with B = 1 on
                                         # all pairs: size 2^((m-1)/2); numbers 10, 126, 4942, 689542
    python3 v11_free_kappa.py kappa 5    # kappa(a) = 2^(a-1) for a <= 5 (pairs of odd families of
                                         # paths to (a,a-1), B = 0 between them), the prefix-label
                                         # reduction of Proposition reg-kappa on all extremal pairs
                                         # for a <= 4, and three families to (4,3) with 9 members
"""
import sys, time
import numpy as np
from latticelib import allwords, rectpaths, Bmat, B, maxclique, cliques


def free(mmax):
    expect = {3: 10, 5: 126, 7: 4942, 9: 689542}
    for m in range(3, mmax + 1, 2):
        W = allwords(m)
        A = (Bmat(W) == 1).astype(np.uint8)
        np.fill_diagonal(A, 0)
        t = time.time()
        k = 2 ** ((m - 1) // 2)
        s = maxclique(A)
        c, _ = cliques(A, k, printlim=0)
        print('m=%d: maximum %d (expected %d), number of maximum sets %d (paper: %s)  %.1fs'
              % (m, s, k, c, expect.get(m, '-'), time.time() - t), flush=True)
        assert s == k and (m not in expect or c == expect[m])


def pair_graph(Bm, L):
    """vertices (word, label) for L labels; same label: B = 1; different labels: B = 0, distinct words."""
    N = Bm.shape[0]
    A = np.zeros((L * N, L * N), dtype=np.uint8)
    for l in range(L):
        for k in range(L):
            A[l * N:(l + 1) * N, k * N:(k + 1) * N] = (Bm == 1) if l == k else (Bm == 0)
    for l in range(L):
        for k in range(L):
            for i in range(N):
                A[l * N + i, k * N + i] = 0
    return A


def kappa(amax):
    for a in range(1, amax + 1):
        P = rectpaths(a, a - 1)
        N = len(P)
        Bm = Bmat(P)
        A = pair_graph(Bm, 2)
        t = time.time()
        s = maxclique(A)
        print('a=%d: kappa = %d (2^(a-1) = %d)  %.1fs' % (a, s, 2 ** (a - 1), time.time() - t), flush=True)
        assert s == 2 ** (a - 1)
        if a <= 4:
            cnt, cls = cliques(A, s)
            bad = 0
            for cl in cls:
                S = []
                for i in cl:
                    lam, v = i // N, tuple(P[i % N])
                    S.append((v[:-1], (lam + v[-1]) % 2))      # prefix x and label mu = lambda + e
                xs = [x for x, _ in S]
                assert len(set(xs)) == len(xs)
                for p in range(len(S)):
                    for q in range(p + 1, len(S)):
                        if B(S[p][0], S[q][0]) != int(S[p][1] != S[q][1]):
                            bad += 1
            print('   %d extremal pairs; prefix-label identity B(x,x\') = [mu != mu\'] violated %d times'
                  % (cnt, bad), flush=True)
            assert bad == 0
    P = rectpaths(4, 3)
    s = maxclique(pair_graph(Bmat(P), 3))
    print('three odd families of paths to (4,3), B = 0 between them: largest total %d > 8' % s)
    assert s == 9


if __name__ == '__main__':
    task = sys.argv[1]
    if task == 'free':
        free(int(sys.argv[2]))
    elif task == 'kappa':
        kappa(int(sys.argv[2]))
