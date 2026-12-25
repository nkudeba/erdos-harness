#!/usr/bin/env python3
"""summarize.py log [log...]: best n per (q? r) with group, exact-proof info."""
import sys, re, collections
best = {}; exact_fail = collections.defaultdict(list); tab = {}; tried = collections.Counter()
for fn in sys.argv[1:]:
    for ln in open(fn):
        if not ln.startswith("RES"): continue
        d = dict(kv.split("=", 1) for kv in ln.split()[2:])
        prob = ln.split()[1]; r = int(d["r"]); b = int(d["best"]); t = int(d["table"])
        tab[r] = t; tried[r] += 1
        key = r
        if key not in best or b > best[key][0]:
            best[key] = (b, prob, d["order"], d["label"], d["orbits"], d["exact"])
        if d["exact"] == "1" and b < t + 1:
            exact_fail[r].append(int(d["order"]))
for r in sorted(best):
    b = best[r]
    print("r=%2d table=%3d best=%3d (%+d) via %s order=%s %s orbits=%s exact=%s | groups tried=%d, exact-ruled-out(n>=table+1)=%d"
          % (r, tab[r], b[0], b[0] - tab[r], b[1], b[2], b[3], b[4], b[5], tried[r], len(exact_fail[r])))
