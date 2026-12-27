#!/usr/bin/env python3
"""mkjobs.py secs seeds rsec mindef soldir... : job lines "q r start target secs seed tag rsec" for every orbit solution
of an open entry with n >= table - mindef; target = table + 1.  Sorted by (table - n)."""
import sys, os, re
T = {}
for l in open(os.path.expanduser("~/rec-arcs/table.txt")):
    p = l.split()
    if len(p) >= 3 and "closed" not in l:
        T.setdefault(int(p[0]), {})[int(p[1])] = int(p[2])
secs, seeds, rsec, mindef = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4])
jobs = []
for d in sys.argv[5:]:
    for fn in sorted(os.listdir(d)):
        m = re.match(r"q(\d+)_r(\d+)_n(\d+)_(.*)\.idx$", fn)
        if not m: continue
        q, r, n = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if r not in T.get(q, {}): continue
        t = T[q][r]
        if n < t - mindef: continue
        g = m.group(4).replace(".txt", "")
        tag = "q%dr%dn%d%s" % (q, r, n, g)
        for s in range(1, seeds + 1):
            jobs.append((t - n, q, r, os.path.join(d, fn), t + 1, secs, s, tag, rsec))
jobs.sort(key=lambda j: (j[0], j[1], j[2], j[7], j[6]))
for j in jobs:
    print(*j[1:])
