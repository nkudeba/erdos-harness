# Brute force: minimum sensitivity over all non-constant cyclically invariant f on n <= 7 bits (cross-check for sens_dfs.py).
import sys, itertools
from sens_dfs import orbits, cyc
for n in range(3, 8):
    orb, K = orbits(n, cyc(n)); N = 1 << n; best = n
    for mask in range(1, (1 << K) - 1):
        f = [(mask >> orb[x]) & 1 for x in range(N)]
        s = 0
        for x in range(N):
            c = sum(f[x] != f[x ^ (1 << i)] for i in range(n))
            if c > s:
                s = c
                if s >= best: break
        best = min(best, s)
    print("n=%d min s over non-constant cyclic f = %d" % (n, best), flush=True)
