#!/usr/bin/env python3
import re, sys, collections
q = sys.argv[1] if len(sys.argv) > 1 else "23"
log = sys.argv[2] if len(sys.argv) > 2 else "sweep%s.log" % q
T = {int(l.split()[1]): int(l.split()[2]) for l in open("table.txt") if l.split()[0] == q}
best = {}; near = collections.Counter(); groups = set()
for l in open(log, errors="replace"):
    m = re.match(r"RES (\S+) r=(\d+) best=(\d+) table=(\d+) exact=(\d) .*orbits=(\d+) order=(\d+)", l)
    if not m: continue
    g, r, b, t, ex, orb, o = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5)), int(m.group(6)), int(m.group(7))
    groups.add(g)
    if r not in T: continue
    if b >= T[r] - 3: near[r] += 1
    if r not in best or b > best[r][0]: best[r] = (b, g, o, ex)
print("groups", len(groups))
for r in sorted(best): print("r=%2d table=%3d best=%3d gap=%d near(<=3)=%d %s" % (r, T[r], best[r][0], T[r] - best[r][0], near[r], best[r][1:]))
