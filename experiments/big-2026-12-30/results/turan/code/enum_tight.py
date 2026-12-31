"""Enumerate ALL graph properties f on n vertices with f(empty)=0, s(f) <= n-1 (Turan-tight
candidates) using dpll.PB (full data, closure blocks), and describe them.
Usage: python enum_tight.py n [maxsol]"""
import sys, time
sys.setrecursionlimit(100000)
import numpy as np
from dpll import PB, build
from canon import decode
n = int(sys.argv[1]); maxsol = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 6
s = n - 1; t0 = time.time()
m, comp, nb, B, nbl, cons = build(n, s)
d = np.load(f'data_n{n}.npz'); codes = [int(c) for c in d['codes']]
pb = PB(nbl, cons, s)
assert pb.probe(B[0])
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
nonconst = [f for f in sols if any(f)]
print(f'n={n} s<={s}: {len(nonconst)} non-constant solutions ({time.time()-t0:.1f}s)')
def degs(c): return sorted((a.bit_count() for a in decode(n, c)), reverse=True)
for f in nonconst[:40]:
    pos = [g for g in range(len(m)) if f[g]]
    minm = min(int(m[g]) for g in pos)
    mins = [g for g in pos if int(m[g]) == minm]
    # test some natural descriptions
    star = all(f[g] == int(max(degs(codes[g])) == n - 1) for g in range(len(m)))
    print(f'  #pos={len(pos)}, f(K_n)={f[comp[0]] if False else f[int(np.argmax(m))]}, min level {minm}: '
          f'{[degs(codes[g]) for g in mins][:4]}, is [Delta=n-1]: {star}')
