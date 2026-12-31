"""Diagnose DPLL enumeration: n, s, time limit; prints nodes, solutions found (and their isolated-vertex
behaviour / identity with A,B,C) when the limit is reached."""
import sys, time
sys.path.insert(0, '.')
sys.setrecursionlimit(100000)
import numpy as np
from dpll import PB, build
from canon import decode
n = int(sys.argv[1]); s = int(sys.argv[2]); T = float(sys.argv[3]); t0 = time.time()
m, comp, nb, B, nbl, cons = build(n, s)
d = np.load(f'data_n{n}.npz'); codes = [int(c) for c in d['codes']]
degs = [[a.bit_count() for a in decode(n, c)] for c in codes]
A = [int(max(x) == n - 1) for x in degs]; Bp = [int(min(x) >= 1) for x in degs]
Cp = [int(min(x) >= 1 and max(x) <= n - 2) for x in degs]
pb = PB(nbl, cons, s); assert pb.probe(B[0])
print(f'free after probe {sum(1 for v in pb.val if v < 0)} ({time.time()-t0:.0f}s)', flush=True)
sols = []; nodes = [0]
class Stop(Exception): pass
def rec():
    nodes[0] += 1
    if time.time() - t0 > T: raise Stop
    K = next((L for L in range(nbl) if pb.val[L] < 0), -1)
    if K < 0:
        f = [pb.val[B[g]] for g in range(len(m))]
        sols.append('0' if not any(f) else 'A' if f == A else 'B' if f == Bp else 'C' if f == Cp else 'OTHER'); return
    for v in (1, 0):
        mk = len(pb.trail); pb.assign(K, v)
        if pb.propagate(mk): rec()
        pb.undo(mk)
try:
    rec(); done = True
except Stop:
    done = False
import collections
print(f'n={n} s<={s}: done={done}, nodes {nodes[0]}, solutions {dict(collections.Counter(sols))} ({time.time()-t0:.0f}s)')
