"""Shared helpers for v11_free_kappa.py and v12_oddcat.py: words as 0/1 arrays (0 = E, 1 = N),
the parity B of the number of common edges, and an interface to the clique program c/mcount."""
import itertools, os, struct, subprocess
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
MC = os.path.join(HERE, 'c', 'mcount')


def allwords(m):
    return np.array([[(w >> i) & 1 for i in range(m)] for w in range(2 ** m)], dtype=np.int16)


def rectpaths(a, b):
    """paths from (0,0) to (a,b): words of length a+b with b letters 1."""
    out = []
    for S in itertools.combinations(range(a + b), b):
        w = [0] * (a + b)
        for s in S:
            w[s] = 1
        out.append(w)
    return np.array(out, dtype=np.int16)


def Bmat(W):
    """matrix of B(x,y) = (number of common edges) mod 2; position i counts when the letters agree
    and the prefixes before i have equal weight."""
    W = np.asarray(W, dtype=np.int16)
    N, m = W.shape
    pre = np.concatenate([np.zeros((N, 1), dtype=np.int16), np.cumsum(W, axis=1)[:, :-1]], axis=1)
    acc = np.zeros((N, N), dtype=np.int16)
    for i in range(m):
        acc += (W[:, i][:, None] == W[:, i][None, :]) & (pre[:, i][:, None] == pre[:, i][None, :])
    return (acc & 1).astype(np.int8)


def B(x, y):
    c = hx = hy = 0
    for a, b in zip(x, y):
        if a == b and hx == hy:
            c += 1
        hx += a
        hy += b
    return c & 1


def _write(A, fn):
    A = np.asarray(A, dtype=np.uint8)
    with open(fn, 'wb') as f:
        f.write(struct.pack('i', A.shape[0]))
        f.write(A.tobytes())


def ensure_mc():
    if not os.path.exists(MC):
        subprocess.run(['gcc', '-O3', '-o', MC, MC + '.c'], check=True)


def maxclique(A, fn='/tmp/mc_in.bin'):
    ensure_mc()
    _write(A, fn)
    out = subprocess.run([MC, fn, '0'], capture_output=True, text=True).stdout.split('\n')
    return int(out[0].split()[1])


def cliques(A, k, fn='/tmp/mc_in.bin', printlim=10 ** 7):
    """all cliques of size exactly k (count, list)."""
    ensure_mc()
    _write(A, fn)
    out = subprocess.run([MC, fn, '1', str(k), str(printlim)], capture_output=True,
                         text=True).stdout.strip().split('\n')
    cnt = int(out[-1].split()[1])
    return cnt, [list(map(int, l.split())) for l in out[:-1]]
