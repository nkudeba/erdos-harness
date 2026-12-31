"""Exhaustive enumeration of ALL properties f on n vertices with f(empty) = 0 and s(f) <= S, on the
full class data (dpll.PB on closure blocks): DPLL with failed-literal probing (over the `width`
lowest-level free blocks) at every node; branching on the lowest-level free block.  Every complete
assignment surviving propagation is a genuine solution (each class's constraint was checked).
Each solution is identified as 0 / A / B / C or saved as OTHER.
Usage: python tc/fenum.py n S maxsec [width] [b]
  with b given: middle step only -- facts f = 0 on graphs with an isolated vertex and f = b on graphs
  with a vertex of degree n-1 (expected solutions: {0, C} for b = 0, {A, B} for b = 1)."""
import sys, os, time, collections
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import threading
import numpy as np
from fsolve import FS, Timeout
from memutil import mem

LOOK = '--look' in sys.argv

def main():
    args = [a for a in sys.argv if not a.startswith('--')]
    n = int(args[1]); S = int(args[2]); maxsec = float(args[3])
    width = int(args[4]) if len(args) > 4 else 400
    bmid = int(args[5]) if len(args) > 5 and args[5] != '-' else None
    t0 = time.time(); deadline = t0 + maxsec
    fs = FS(n, S); pb = fs.pb
    C = len(fs.codes)
    A = [int(max(d) == n - 1) for d in fs.degs]; Bp = [int(min(d) >= 1) for d in fs.degs]
    Cp = [int(min(d) >= 1 and max(d) <= n - 2) for d in fs.degs]
    facts = [(fs.B[fs.idx[0]], 0)]
    if bmid is not None:
        for g in range(C):
            if min(fs.degs[g]) == 0: facts.append((fs.B[g], 0))
            elif max(fs.degs[g]) == n - 1: facts.append((fs.B[g], bmid))
    ok, base = fs.setfacts(facts)
    if not ok:
        print(f'n={n} S={S} b={bmid}: boundary facts contradictory -> no solutions'); return
    sols = []; others = []
    def rec():
        fs.nodes += 1
        if time.time() > deadline: raise Timeout
        free = [K for K in fs.order if pb.val[K] < 0]
        if not free:
            f = [pb.val[fs.B[g]] for g in range(C)]
            name = '0' if not any(f) else 'A' if f == A else 'B' if f == Bp else 'C' if f == Cp else 'OTHER'
            sols.append(name)
            if name == 'OTHER':
                others.append(f); np.save(f'tc/other_n{n}_S{S}_{len(others)}.npy', np.array(f))
            return
        mk = len(pb.trail)
        if not fs.probe_fix(free[:width]):
            pb.undo(mk); return
        free = [K for K in fs.order if pb.val[K] < 0]
        if not free:
            rec(); pb.undo(mk); return
        K = free[0] if (fs.best is None or pb.val[fs.best] >= 0 or not LOOK) else fs.best
        for v in (1, 0):
            mk2 = len(pb.trail); pb.assign(K, v)
            if pb.propagate(mk2): rec()
            pb.undo(mk2)
        pb.undo(mk)
    try:
        rec(); done = True
    except Timeout:
        done = False
    print(f'n={n} S={S} b={bmid}: complete={done}; solutions {dict(collections.Counter(sols))}; nodes {fs.nodes} '
          f'({time.time()-t0:.0f}s) mem {mem()}', flush=True)

if __name__ == '__main__':
    threading.stack_size(200 * 1024 * 1024)
    t = threading.Thread(target=main); t.start(); t.join()
