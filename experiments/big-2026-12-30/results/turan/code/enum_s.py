"""Enumerate all properties f on n vertices with f(empty)=0 and s(f) <= s (full data, dpll.PB),
and report: count, and the largest number of isolated vertices of a positive graph.
Usage: python enum_s.py n s [maxsol]"""
import sys, time
sys.setrecursionlimit(100000)
import numpy as np
from dpll import PB, build
from canon import decode
n = int(sys.argv[1]); s = int(sys.argv[2]); maxsol = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 5
t0 = time.time()
m, comp, nb, B, nbl, cons = build(n, s)
d = np.load(f'data_n{n}.npz'); codes = [int(c) for c in d['codes']]
niso = [sum(1 for a in decode(n, c) if a == 0) for c in codes]
pb = PB(nbl, cons, s)
assert pb.probe(B[0])
free = sum(1 for v in pb.val if v < 0)
sols = []
def rec():
    if len(sols) >= maxsol: return
    K = next((L for L in range(nbl) if pb.val[L] < 0), -1)
    if K < 0:
        sols.append([pb.val[B[g]] for g in range(len(m))]); return
    for v in (1, 0):
        mk = len(pb.trail); pb.assign(K, v)
        if pb.propagate(mk): rec()
        pb.undo(mk)
rec()
nc = [f for f in sols if any(f)]
mx = [max((niso[g] for g in range(len(m)) if f[g]), default=-1) for f in nc]
import collections
print(f'n={n} s<={s}: free blocks after probing {free}; {len(nc)} non-constant solutions'
      f'{" (capped)" if len(sols) >= maxsol else ""}; max #isolated vertices of a positive graph: '
      f'{dict(collections.Counter(mx))} ({time.time()-t0:.1f}s)')
