import sys, time
import numpy as np
from solve import load
from dpll import PB
from canon import decode
n = int(sys.argv[1]); s = int(sys.argv[2]) if len(sys.argv) > 2 else n - 2
m, comp, nb = load(n)
codes=[int(c) for c in np.load(f'data_n{n}.npz')['codes']]
C = len(m)
def desc(g):
    adj=decode(n,codes[g]); E=[(i,j) for i in range(n) for j in range(i+1,n) if adj[i]>>j&1]
    return f"m={m[g]} E={E}"
cons = [(g, sorted(nb[g].items())) for g in range(C)]
pb = PB(C, cons, s)
pb.assign(0, 0); assert pb.propagate(0)
print('after f(empty)=0 propagation: assigned', len(pb.trail))
order = sorted(range(C), key=lambda g: m[g])
for K in order:
    if pb.val[K] >= 0: continue
    mk = len(pb.trail)
    pb.assign(K, 1)
    ok = pb.propagate(mk)
    touched = pb.trail[mk:]
    pb.undo(mk)
    print(('STUCK ' if ok else 'refuted ')+desc(K), 'trail', len(touched), 'maxlev', max(m[g] for g in touched))
    if ok: continue
    pb.assign(K, 0); assert pb.propagate(mk)
    print('   zeros now', sum(1 for v in pb.val if v==0), 'max level with all zero:', max(l for l in range(max(m)+1) if all(pb.val[g]==0 for g in range(C) if m[g]<=l)))
