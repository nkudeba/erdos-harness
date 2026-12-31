"""Truncated relaxation.  Keep only classes with <= L edges.  Constraint at each kept class g:
   sum_{kept h} w(g,h) [x_h != x_g] <= s      (pairs leading outside are dropped: relaxation)
Goal: show x_empty = 0 forces x = 0 on all classes with <= n-2 edges (then f == 0 by the
level induction: a graph with >= n-1 edges all of whose deletions are 0 must be 0).
Works on a neighbour structure nb (list of dicts) restricted by alive[].
"""
import sys, time
from solve import UF
from dpll import PB

def closure_alive(C, nb, alive, thr):
    uf = UF(C)
    changed = True; rounds = 0
    while changed:
        changed = False; rounds += 1
        for g in range(C):
            if not alive[g]: continue
            rg = uf.f(g)
            agg = {}
            for h, w in nb[g].items():
                if not alive[h]: continue
                rh = uf.f(h)
                if rh != rg:
                    agg[rh] = agg.get(rh, 0) + w
            for rh, w in agg.items():
                if w >= thr:
                    if uf.u(rh, rg): changed = True
                    rg = uf.f(g)
    return uf, rounds

def run(n, s, m, nb, L, verbose=True, dpll=True):
    C = len(m)
    alive = [m[g] <= L for g in range(C)]
    t0 = time.time()
    uf, rounds = closure_alive(C, nb, alive, s + 1)
    roots = {}; B = [-1] * C
    for g in range(C):
        if not alive[g]: continue
        r = uf.f(g)
        if r not in roots: roots[r] = len(roots)
        B[g] = roots[r]
    cons = []
    for g in range(C):
        if not alive[g]: continue
        agg = {}
        for h, w in nb[g].items():
            if alive[h] and B[h] != B[g]:
                agg[B[h]] = agg.get(B[h], 0) + w
        cons.append((B[g], sorted(agg.items())))
    nbl = len(roots)
    pb = PB(nbl, cons, s)
    # plain propagation first
    mark = len(pb.trail); pb.assign(B[0], 0)
    ok0 = pb.propagate(mark)
    plain = sum(1 for v in pb.val if v >= 0)
    pb.undo(0)
    ok = pb.probe(B[0])
    low = [g for g in range(C) if alive[g] and m[g] <= n - 2]
    lowblocks = set(B[g] for g in low)
    unresolved = [K for K in lowblocks if pb.val[K] != 0]
    if verbose:
        print(f'n={n} s={s} L={L}: kept {sum(alive)} classes, {nbl} blocks; plain propagation assigns '
              f'{plain}; after probing {sum(1 for v in pb.val if v>=0)}; low-level blocks not forced 0: '
              f'{len(unresolved)}  ({time.time()-t0:.1f}s)', flush=True)
    if not unresolved:
        return True
    if not dpll:
        return False
    # DPLL: look for an assignment with some low block = 1
    nodes = [0]
    def rec():
        nodes[0] += 1
        if all(pb.val[K] == 0 for K in lowblocks):
            return False
        K = -1
        for K2 in sorted(lowblocks):
            if pb.val[K2] < 0: K = K2; break
        if K < 0:
            for K2 in range(nbl):
                if pb.val[K2] < 0: K = K2; break
        if K < 0:
            return True
        for v in (1, 0):
            mk = len(pb.trail)
            pb.assign(K, v)
            if pb.propagate(mk) and rec():
                return True
            pb.undo(mk)
        return False
    res = rec()
    if verbose:
        print(f'   DPLL nodes={nodes[0]}: {"SOLUTION of relaxation found" if res else "UNSAT"}', flush=True)
    return not res

if __name__ == '__main__':
    from solve import load
    n = int(sys.argv[1]); s = int(sys.argv[2]) if len(sys.argv) > 2 else n - 2
    Ls = [int(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else list(range(n - 2, n + 3))
    m, comp, nb = load(n)
    for L in Ls:
        run(n, s, m, nb, L)
