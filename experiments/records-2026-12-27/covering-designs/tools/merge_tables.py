#!/usr/bin/env python3
"""Merge LJCR json extract (to ~2022), the archived April 2026 table, and the live
coveringrepository.com latest-improvements list into one table.

Output columns: v k t best low_bd method2022 date2022 apr2026 live_recent
"""
import sys

base = sys.argv[1]
j = {}
for line in open(f"{base}/ljcr_table.tsv"):
    v, k, t, size, lb, meth, date, nimp, first = line.rstrip("\n").split("\t")
    j[(int(v), int(k), int(t))] = (int(size), int(lb), meth, date)
a = {}
for line in open(f"{base}/ljcr_2026-04.tsv"):
    v, k, t, size, b = line.split()
    a[(int(v), int(k), int(t))] = int(size)
live = {}
for line in open(f"{base}/latest_vkt.tsv"):
    v, k, t, blocks, auth, date = line.rstrip("\n").split("\t")
    key = (int(v), int(k), int(t))
    b = int(blocks.replace(".", "").replace(",", ""))
    live[key] = min(b, live.get(key, 10**12))
keys = sorted(set(j) | set(a) | set(live), key=lambda x: (x[2], x[1], x[0]))
out = open(f"{base}/merged.tsv", "w")
changed = 0
for key in keys:
    s22, lb, meth, date = j.get(key, (None, None, "", ""))
    s26 = a.get(key)
    sl = live.get(key)
    best = min(x for x in (s22, s26, sl) if x is not None)
    if s22 is not None and s26 is not None and s26 < s22:
        changed += 1
    out.write("\t".join(map(str, [*key, best, lb, meth, date, s26, sl])) + "\n")
print("entries", len(keys), "changed 2022->2026-04:", changed, "live recent:", len(live))
