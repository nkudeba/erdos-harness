#!/usr/bin/env python3
"""mkcollect.py log:probdir ... : (probfile, r, table) for every exact orbit optimum within 1 of the table, open entries only."""
import sys, re, os
T = {19: {3: 31, 4: 52, 5: 68, 6: 87, 7: 105, 8: 126, 9: 147, 12: 204, 13: 225, 14: 244, 15: 267, 16: 286, 17: 305, 18: 325},
     16: {6: 78, 7: 93, 9: 129, 10: 144, 11: 159, 12: 180, 13: 195, 14: 210},
     17: {3: 28, 4: 48, 5: 61, 6: 79, 7: 95, 8: 115, 11: 167, 12: 185, 13: 205, 14: 221, 15: 239, 16: 256},
     13: {4: 38, 5: 49, 6: 64, 10: 118, 11: 132, 12: 145}, 11: {5: 43, 9: 89, 10: 100}}
seen = set()
for arg in sys.argv[1:]:
    lg, pd = arg.split(":")
    q = int(open(os.path.join(pd, "g00000.txt")).readline().split()[0])
    for l in open(lg, errors="replace"):
        m = re.match(r"RES (g\d+\.txt) r=(\d+) best=(\d+) table=\d+ exact=1", l)
        if not m: continue
        g, r, b = m.group(1), int(m.group(2)), int(m.group(3))
        if r not in T[q] or b < T[q][r] - 1: continue
        key = (os.path.join(pd, g), r)
        if key in seen: continue
        seen.add(key)
        print(key[0], r, T[q][r], q)
