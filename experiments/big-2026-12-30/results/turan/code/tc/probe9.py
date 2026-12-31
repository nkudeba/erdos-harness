"""Full-data failed-literal probing at n=9 with s <= 8 (f(empty)=0): how many blocks stay free, and which
low classes (<= 8 edges) are forced.  Memory/time measurement for the TC(9) computation."""
import sys, time
sys.path.insert(0, '.')
sys.setrecursionlimit(100000)
import numpy as np
from dpll import PB, build
from memutil import mem
n = int(sys.argv[1]); s = int(sys.argv[2]); t0 = time.time()
m, comp, nb, B, nbl, cons = build(n, s)
print(f'built: classes {len(m)}, blocks {nbl} ({time.time()-t0:.0f}s) mem {mem()}', flush=True)
pb = PB(nbl, cons, s)
ok = pb.probe(B[0])
free = sum(1 for v in pb.val if v < 0)
low = [g for g in range(len(m)) if m[g] <= s]
lowfree = sum(1 for g in low if pb.val[B[g]] < 0)
print(f'probe ok={ok}: free blocks {free}/{nbl}; low classes free {lowfree}/{len(low)} ({time.time()-t0:.0f}s) mem {mem()}', flush=True)
