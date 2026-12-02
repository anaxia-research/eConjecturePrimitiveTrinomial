#!/usr/bin/env python3
"""Run lat4_dp.run(k) for k in [K0, K1] and write data4/M_k.txt."""
import sys
from lat4_dp import run
K0, K1 = int(sys.argv[1]), int(sys.argv[2])
for k in range(K0, K1 + 1):
    dist, ns = run(k)
    with open(f"data4/M_{k}.txt", "w") as f:
        for m in sorted(dist):
            f.write("%06x %d\n" % (m, dist[m]))
    print(k, "distinct M(w):", len(dist), "total", sum(dist.values()), flush=True)
