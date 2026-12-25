#!/usr/bin/env python3
"""findbetter.py dir...: list solution files (orbit or repair) whose n exceeds the table value as read today."""
import sys, os, re
T = {19: {3: 31, 4: 52, 5: 68, 6: 87, 7: 105, 8: 126, 9: 147, 10: 172, 11: 191, 12: 204, 13: 225, 14: 244, 15: 267, 16: 286, 17: 305, 18: 325, 2: 20},
     16: {2: 18, 3: 28, 4: 52, 5: 65, 6: 78, 7: 93, 8: 120, 9: 129, 10: 144, 11: 159, 12: 180, 13: 195, 14: 210, 15: 231}}
best = {}
for d in sys.argv[1:]:
    for fn in os.listdir(d):
        m = re.match(r"q(\d+)_r(\d+)_n(\d+)_(.*)\.idx$", fn)
        if not m: continue
        q, r, n = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if (q, r) not in best or n > best[(q, r)][0]: best[(q, r)] = (n, os.path.join(d, fn))
        if r in T[q] and n > T[q][r]:
            print("BETTER", q, r, n, T[q][r], os.path.join(d, fn))
for (q, r) in sorted(best):
    n, f = best[(q, r)]
    print("best q=%d r=%d n=%d table=%s %s" % (q, r, n, T[q].get(r), f))
