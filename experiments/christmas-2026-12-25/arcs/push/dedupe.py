#!/usr/bin/env python3
"""dedupe.py jobs.txt keep > jobs2.txt : keep at most `keep` jobs per (q, r, n, secant distribution of the start).
The secant distribution is a projective invariant, so starts that share it are often the same arc in another group."""
import sys, os, collections
H = os.path.expanduser("~")
def probdir(q): return H + ("/arcsC/prob%d" % q if q in (16, 19) else "/arcsP/prob%d" % q)
inc = {}
def lines(q):
    if q not in inc:
        f = open(probdir(q) + "/inc.txt"); f.readline()
        inc[q] = [list(map(int, l.split())) for l in f if l.strip()]
    return inc[q]
keep = int(sys.argv[2]); seen = collections.Counter(); hcache = {}
for l in open(sys.argv[1]):
    p = l.split()
    q, r, st, seed = int(p[0]), int(p[1]), p[2], p[5]
    if st not in hcache:
        S = set(int(x) for x in open(st) if x.strip())
        hcache[st] = (len(S), tuple(sorted(collections.Counter(sum(x in S for x in ln) for ln in lines(q)).items())))
    key = (q, r) + hcache[st] + (seed, p[7] if len(p) > 7 else "")
    seen[key] += 1
    if seen[key] <= keep:
        print(l.rstrip())
