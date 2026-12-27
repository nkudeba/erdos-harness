#!/usr/bin/env python3
"""Cells whose live value is known today: the 2-day improvements list (read 03:42 UTC 27 Dec 2026)
plus the 107-cell group-orbit release (site values read 27 Dec 2026, and its own smaller designs).
Prints v k t live apr2026 orbit107 schonheim ratio, for v <= vmax."""
import sys, csv
from math import comb

def schonheim(v, k, t):
    b = 1
    for i in range(t - 1, -1, -1):
        b = -(-(v - i) * b // (k - i))
    return b

base = sys.argv[1]
vmax = int(sys.argv[2])
live = {}
for line in open(f"{base}/latest_vkt.tsv"):
    v, k, t, blocks, auth, date = line.rstrip("\n").split("\t")
    key = (int(v), int(k), int(t))
    b = int(blocks.replace(".", ""))
    live[key] = min(b, live.get(key, 10**12))
apr = {}
for line in open(f"{base}/ljcr_2026-04.tsv"):
    v, k, t, s, _ = line.split()
    apr[(int(v), int(k), int(t))] = int(s)
orb = {}
for r in csv.DictReader(open(f"{base}/orbit107_records.csv")):
    key = (int(r["v"]), int(r["k"]), int(r["t"]))
    orb[key] = (int(r["ours"]), int(r["site"]) if r["site"] else None)
keys = set(live) | set(orb)
rows = []
for key in keys:
    v, k, t = key
    if v > vmax:
        continue
    lv = live.get(key)
    o = orb.get(key)
    if o and o[1]:
        lv = min(lv or 10**12, o[1])
    best = min(x for x in (lv, o[0] if o else None) if x)
    sch = schonheim(v, k, t)
    rows.append((t, k, v, best, lv, apr.get(key), o[0] if o else None, sch, round(best / sch, 2)))
rows.sort()
print("t k v best live apr2026 orbit107 sch ratio")
for r in rows:
    print(*r)
