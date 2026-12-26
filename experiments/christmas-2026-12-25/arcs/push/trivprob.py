#!/usr/bin/env python3
"""trivprob.py inc.txt out.txt : orbit-problem file for the trivial group (every point its own orbit), so that orbsolve3's
tabu + LNS (exact branch and bound on freed points, Lagrangian bound) can work at point level."""
import sys
f = open(sys.argv[1]); q, N = map(int, f.readline().split())
L = [list(map(int, l.split())) for l in f if l.strip()]
with open(sys.argv[2], "w") as g:
    g.write("%d %d 1 trivial\n# gens none\n%d\n" % (q, N, N))
    g.write(" ".join(["1"] * N) + "\n")
    for p in range(N): g.write("%d\n" % p)
    g.write("%d\n" % N)
    g.write(" ".join(["1"] * N) + "\n")
    for ln in L:
        row = [0] * N
        for p in ln: row[p] = 1
        g.write(" ".join(map(str, row)) + "\n")
