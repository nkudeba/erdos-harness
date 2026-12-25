#!/usr/bin/env python3
"""ruledout.py q log...: per r, groups solved exactly (proof that no union of their orbits beats the table), by order."""
import sys, re, collections
q = int(sys.argv[1])
ex = collections.defaultdict(dict); allg = collections.defaultdict(set); best = {}
for fn in sys.argv[2:]:
    for ln in open(fn):
        if not ln.startswith("RES"): continue
        d = dict(kv.split("=", 1) for kv in ln.split()[2:])
        g = ln.split()[1]; r = int(d["r"]); b = int(d["best"]); t = int(d["table"]); o = int(d["order"])
        allg[r].add(g)
        if r not in best or b > best[r][0]: best[r] = (b, t, g, o, d["label"], d["exact"])
        if d["exact"] == "1": ex[r][g] = (o, b, t)
for r in sorted(best):
    orders = collections.Counter(o for (o, b, t) in ex[r].values())
    beat = [g for g, (o, b, t) in ex[r].items() if b > t]
    print("q=%d r=%2d table=%d best=%d (%s order %d %s exact=%s) | exact solves: %d of %d groups, orders %s%s"
          % (q, r, best[r][1], best[r][0], best[r][2], best[r][3], best[r][4], best[r][5], len(ex[r]), len(allg[r]),
             ",".join("%d:%d" % (o, c) for o, c in sorted(orders.items())), (" BEAT " + str(beat)) if beat else ""))
