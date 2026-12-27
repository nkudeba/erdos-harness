#!/usr/bin/env python3
"""List candidate entries: record from a generic construction, unchanged since the 2022 json,
not in the live 2-day improvements list, block count in a range a local search can handle."""
import sys
from math import comb

def schonheim(v, k, t):
    b = 1
    for i in range(t - 1, -1, -1):
        b = -(-(v - i) * b // (k - i))
    return b

CONSTR = ("Dynamic programming construction", "Wang construction", "Constructed from",
          "Dynamic construction", "Design is based on", "Simple Combine", "Multiple of covering",
          "Dynamic Programming", "Dynamic programming", "Shortened covering", "Extraction",
          "Lexicographic Greedy", "Random Greedy")
base = sys.argv[1]
bmin, bmax = int(sys.argv[2]), int(sys.argv[3])
vmax = int(sys.argv[4]) if len(sys.argv) > 4 else 100
rows = []
for line in open(f"{base}/merged.tsv"):
    v, k, t, best, lb, meth, date, s26, sl = line.rstrip("\n").split("\t")
    v, k, t, best = int(v), int(k), int(t), int(best)
    if t < 2 or v > vmax or not (bmin <= best <= bmax):
        continue
    if sl != "None":
        continue
    if not meth.startswith(CONSTR):
        continue
    if lb not in ("None", "") and int(lb) == best:
        continue
    sch = schonheim(v, k, t)
    rows.append((best / sch, v, k, t, best, lb, sch, meth, date, s26))
rows.sort(reverse=True)
for r in rows:
    print("%.3f\tC(%d,%d,%d)=%d\tlb=%s\tsch=%d\t%s\t%s\tapr26=%s" % r)
