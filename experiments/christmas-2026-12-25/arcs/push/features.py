#!/usr/bin/env python3
"""features.py campaign.log : per start (tag), success of repair and simple structural features of the start set.
Features: n, deficit = table - n, number of full lines (exactly r points), number of points outside the set lying on
0 / 1 / 2 full lines (f0 = free points, f1, f2), and the group order read from the problem file name."""
import sys, re, os, collections
log = sys.argv[1]
T = {19: {3: 31, 4: 52, 5: 68, 6: 87, 7: 105, 8: 126, 9: 147, 12: 204, 13: 225, 14: 244, 15: 267, 16: 286, 17: 305, 18: 325},
     16: {6: 78, 7: 93, 9: 129, 10: 144, 11: 159, 12: 180, 13: 195, 14: 210},
     17: {3: 28, 4: 48, 5: 61, 6: 79, 7: 95, 8: 115, 11: 167, 12: 185, 13: 205, 14: 221, 15: 239, 16: 256},
     13: {4: 38, 5: 49, 6: 64, 10: 118, 11: 132, 12: 145}, 11: {5: 43, 9: 89, 10: 100}}
H = os.path.expanduser("~")
def probdir(q): return H + ("/arcsC/prob%d" % q if q in (16, 19) else "/arcsP/prob%d" % q)
inc = {}
def lines(q):
    if q not in inc:
        f = open(probdir(q) + "/inc.txt"); f.readline()
        inc[q] = [list(map(int, l.split())) for l in f if l.strip()]
    return inc[q]
res = collections.defaultdict(lambda: [0, 0, 0, None])   # tag -> [runs, successes, best n, start file]
for l in open(log):
    m = re.match(r"JOB q=(\d+) r=(\d+) tag=(\S+) seed=(\d+)", l)
    if not m: continue
    q, r, tag = int(m.group(1)), int(m.group(2)), m.group(3)
    e = res[(q, r, tag)]; e[0] += 1
    b = re.search(r"bestN=(\d+)", l); bn = int(b.group(1)) if b else 0
    if bn > T[q][r]: e[1] += 1
    e[2] = max(e[2], bn)
srcs = {}
for jf in sys.argv[2:]:
    for l in open(jf):
        p = l.split()
        if len(p) >= 7: srcs[p[6]] = p[2]
print("q r tag runs succ bestN n deficit full f0 f1 f2 order")
for (q, r, tag), (runs, succ, bn, _) in sorted(res.items()):
    st = srcs.get(tag)
    if not st or not os.path.exists(st): continue
    S = set(int(x) for x in open(st) if x.strip())
    L = lines(q)
    cnt = [sum(p in S for p in ln) for ln in L]
    full = [i for i, c in enumerate(cnt) if c == r]
    onfull = collections.Counter()
    for i in full:
        for p in L[i]:
            if p not in S: onfull[p] += 1
    N = len(L)
    out = [p for p in range(N) if p not in S]
    f = collections.Counter(min(onfull[p], 3) for p in out)
    g = re.search(r"(g\d{5}|h\d{3})", tag)
    order = "?"
    if g:
        pf = probdir(q) + "/" + g.group(1) + ".txt"
        if os.path.exists(pf): order = open(pf).readline().split()[2]
    print(q, r, tag, runs, succ, bn, len(S), T[q][r] - len(S), len(full), f[0], f[1], f[2], order)
