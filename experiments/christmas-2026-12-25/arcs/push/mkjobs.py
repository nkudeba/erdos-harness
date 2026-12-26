#!/usr/bin/env python3
"""mkjobs.py secs seeds rsec mindef soldir... : job lines 'q r start target secs seed tag rsec' for every orbit solution
of an open entry with n >= table - mindef; target = table + 1.  Sorted by (table - n), so starts nearest the table go first."""
import sys, os, re
T = {19: {3: 31, 4: 52, 5: 68, 6: 87, 7: 105, 8: 126, 9: 147, 12: 204, 13: 225, 14: 244, 15: 267, 16: 286, 17: 305, 18: 325},
     16: {6: 78, 7: 93, 9: 129, 10: 144, 11: 159, 12: 180, 13: 195, 14: 210},
     17: {3: 28, 4: 48, 5: 61, 6: 79, 7: 95, 8: 115, 11: 167, 12: 185, 13: 205, 14: 221, 15: 239, 16: 256},
     13: {4: 38, 5: 49, 6: 64, 10: 118, 11: 132, 12: 145},
     11: {5: 43, 9: 89, 10: 100}}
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
