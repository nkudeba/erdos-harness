#!/usr/bin/env python3
"""pickrep.py q soldir top secs [rlist]: print repair jobs 'r file target tag secs' for the best solutions per open r."""
import sys, os, re, collections
q = int(sys.argv[1]); sd = sys.argv[2]; top = int(sys.argv[3]); secs = sys.argv[4]
T19 = {3: 31, 4: 52, 5: 68, 6: 87, 7: 105, 8: 126, 9: 147, 12: 204, 13: 225, 14: 244, 15: 267, 16: 286, 17: 305, 18: 325}
T16 = {6: 78, 7: 93, 9: 129, 10: 144, 11: 159, 12: 180, 13: 195, 14: 210}
T = T19 if q == 19 else T16
if len(sys.argv) > 5:
    keep = set(int(x) for x in sys.argv[5].split(","))
    T = {r: t for r, t in T.items() if r in keep}
by = collections.defaultdict(list)
for fn in os.listdir(sd):
    m = re.match(r"q(\d+)_r(\d+)_n(\d+)_(.*)\.idx$", fn)
    if not m or int(m.group(1)) != q: continue
    r, n = int(m.group(2)), int(m.group(3))
    if r in T: by[r].append((n, fn))
for r in sorted(by):
    lst = sorted(by[r], reverse=True)[:top]
    for n, fn in lst:
        tag = "rep_" + fn[:-4]
        print(r, os.path.join(sd, fn), T[r] + 1, tag, secs)
