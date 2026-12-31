"""Exhaustive classification of the graph properties f on n vertices with f(empty)=0 and s(f) <= n-1
(complete DPLL search after sound probing, dpll.PB on full data with closure blocks), then each
solution is identified with
   A = [some vertex has degree n-1],  B = [no isolated vertex],  C = [no isolated vertex and no vertex of degree n-1]
and its exact sensitivity is recomputed from the full neighbour data.
Usage: python classify_tight.py n"""
import sys, time
sys.setrecursionlimit(100000)
import numpy as np
from dpll import PB, build
from canon import decode
n = int(sys.argv[1]); s = n - 1; t0 = time.time()
m, comp, nb, B, nbl, cons = build(n, s)
d = np.load(f'data_n{n}.npz'); codes = [int(c) for c in d['codes']]
degs = [[a.bit_count() for a in decode(n, c)] for c in codes]
A = [int(max(x) == n - 1) for x in degs]
Bp = [int(min(x) >= 1) for x in degs]
Cp = [int(min(x) >= 1 and max(x) <= n - 2) for x in degs]
pb = PB(nbl, cons, s); assert pb.probe(B[0])
sols = []
def rec():
    K = next((L for L in range(nbl) if pb.val[L] < 0), -1)
    if K < 0:
        sols.append([pb.val[B[g]] for g in range(len(m))]); return
    for v in (1, 0):
        mk = len(pb.trail); pb.assign(K, v)
        if pb.propagate(mk): rec()
        pb.undo(mk)
rec()
def sens(f): return max(sum(w for h, w in nb[g].items() if f[h] != f[g]) for g in range(len(m)))
names = []
for f in sols:
    if not any(f): names.append('0'); continue
    nm = [x for x, P in (('A', A), ('B', Bp), ('C', Cp)) if f == P]
    names.append((nm[0] if nm else 'OTHER') + f'(s={sens(f)})')
print(f'n={n}: all solutions with f(empty)=0, s<=n-1: {names}; sensitivities of A,B,C: '
      f'{sens(A)},{sens(Bp)},{sens(Cp)} ({time.time()-t0:.1f}s)')
