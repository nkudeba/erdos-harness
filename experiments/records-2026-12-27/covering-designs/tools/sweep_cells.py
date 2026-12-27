#!/usr/bin/env python3
"""Build the sweep list: cells in the region where our WLS reached known records in calibration.
Target = (smallest value we know of: April-2026 LJCR table, 2-day live list, 107-cell release, GitHub lists) - 1.
Prints: v k t target known_best lower_bound."""
import sys, csv
base = sys.argv[1]
vmin, vmax = int(sys.argv[2]), int(sys.argv[3])
ts = [int(x) for x in sys.argv[4].split(",")]
kmin_off, kmax = int(sys.argv[5]), int(sys.argv[6])
bmax = int(sys.argv[7])
best, lb = {}, {}
for line in open(f"{base}/ljcr_2026-04.tsv"):
    v, k, t, s, _ = line.split()
    best[(int(v), int(k), int(t))] = int(s)
for line in open(f"{base}/ljcr_table.tsv"):
    f = line.rstrip("\n").split("\t")
    lb[(int(f[0]), int(f[1]), int(f[2]))] = int(f[4])
for line in open(f"{base}/latest_vkt.tsv"):
    v, k, t, b, a, d = line.rstrip("\n").split("\t")
    key = (int(v), int(k), int(t)); b = int(b.replace(".", ""))
    best[key] = min(best.get(key, 10**12), b)
for r in csv.DictReader(open(f"{base}/orbit107_records.csv")):
    key = (int(r["v"]), int(r["k"]), int(r["t"]))
    best[key] = min(best.get(key, 10**12), int(r["ours"]))
for line in open(f"{base}/jack_records.tsv"):
    f = line.split("\t")
    if f[0] == "v":
        continue
    key = (int(f[0]), int(f[1]), int(f[2]))
    best[key] = min(best.get(key, 10**12), int(f[3]))
cells = []
for (v, k, t), b in best.items():
    if not (vmin <= v <= vmax and t in ts and t + kmin_off <= k <= kmax and k <= v - 3 and b <= bmax):
        continue
    l = lb.get((v, k, t), 0)
    if b <= l:
        continue
    cells.append((t, v, k, b - 1, b, l))
cells.sort()
for t, v, k, tg, b, l in cells:
    print(v, k, t, tg, b, l)
