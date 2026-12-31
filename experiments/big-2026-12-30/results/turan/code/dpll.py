"""Stage 2 solver on the blocks produced by the closure (solve.py).

Constraint for each class g:  sum_{K != B(g)} W(g,K) [y_K != y_{B(g)}] <= s.
We fix y_{B(empty)} = 0 and ask for a non-constant solution.
Procedure: failed-literal probing to fixpoint, then DPLL (branch y_K = 1 first)
looking for any satisfying assignment with some y_K = 1.
Usage: python dpll.py n [s]
"""
import sys, time
sys.setrecursionlimit(100000)
import numpy as np
from solve import load, closure

class PB:
    def __init__(self, nblocks, cons, s):
        self.nb = nblocks
        self.cons = cons            # list of (b, [(K, W), ...])
        self.s = s
        self.val = [-1] * nblocks
        self.trail = []
        self.watch = [[] for _ in range(nblocks)]
        for ci, (b, lst) in enumerate(cons):
            self.watch[b].append(ci)
            for K, W in lst:
                self.watch[K].append(ci)

    def assign(self, K, v):
        self.val[K] = v; self.trail.append(K)

    def undo(self, mark):
        while len(self.trail) > mark:
            self.val[self.trail.pop()] = -1

    def propagate(self, start):
        """propagate from trail position start; return False on conflict"""
        val = self.val; s = self.s; cons = self.cons
        i = start
        while i < len(self.trail):
            K = self.trail[i]; i += 1
            for ci in self.watch[K]:
                b, lst = cons[ci]
                vb = val[b]
                if vb >= 0:
                    D = 0
                    for L, W in lst:
                        vl = val[L]
                        if vl >= 0 and vl != vb:
                            D += W
                    if D > s:
                        return False
                    for L, W in lst:
                        if val[L] < 0 and D + W > s:
                            self.assign(L, vb)
                else:
                    D0 = D1 = 0
                    for L, W in lst:
                        vl = val[L]
                        if vl == 1: D0 += W
                        elif vl == 0: D1 += W
                    if D0 > s and D1 > s:
                        return False
                    if D0 > s:
                        self.assign(b, 1)
                    elif D1 > s:
                        self.assign(b, 0)
        return True

    def probe(self, zero_block):
        """top-level failed literal probing; returns False if top level is contradictory."""
        mark = len(self.trail)
        self.assign(zero_block, 0)
        if not self.propagate(mark):
            return False
        changed = True
        while changed:
            changed = False
            for K in range(self.nb):
                if self.val[K] >= 0: continue
                for v in (1, 0):
                    m = len(self.trail)
                    self.assign(K, v)
                    ok = self.propagate(m)
                    self.undo(m)
                    if not ok:
                        m = len(self.trail)
                        self.assign(K, 1 - v)
                        if not self.propagate(m):
                            return False
                        changed = True
                        break
        return True

    def dpll(self, nodes=[0]):
        nodes[0] += 1
        # choose an unassigned block
        K = -1
        for L in range(self.nb):
            if self.val[L] < 0:
                K = L; break
        if K < 0:
            return any(v == 1 for v in self.val)
        for v in (1, 0):
            m = len(self.trail)
            self.assign(K, v)
            if self.propagate(m) and self.dpll(nodes):
                return True
            self.undo(m)
        return False

def build(n, s):
    m, comp, nb = load(n)
    C = len(m)
    uf, rounds = closure(C, nb, s + 1)
    roots = {}
    B = [0] * C
    for g in range(C):
        r = uf.f(g)
        if r not in roots: roots[r] = len(roots)
        B[g] = roots[r]
    cons = []
    for g in range(C):
        agg = {}
        for h, w in nb[g].items():
            if B[h] != B[g]:
                agg[B[h]] = agg.get(B[h], 0) + w
        for K, W in agg.items():
            assert W <= s
        cons.append((B[g], sorted(agg.items())))
    return m, comp, nb, B, len(roots), cons

def main():
    n = int(sys.argv[1]); s = int(sys.argv[2]) if len(sys.argv) > 2 else n - 2
    t0 = time.time()
    m, comp, nb, B, nbl, cons = build(n, s)
    print(f'n={n} s<={s}: classes={len(m)} blocks={nbl}  ({time.time()-t0:.1f}s)', flush=True)
    pb = PB(nbl, cons, s)
    ok = pb.probe(B[0])
    assigned = sum(1 for v in pb.val if v >= 0)
    ones = sum(1 for v in pb.val if v == 1)
    print(f'probing: consistent={ok}, assigned {assigned}/{nbl}, ones={ones} ({time.time()-t0:.1f}s)', flush=True)
    if not ok:
        print('RESULT: contradiction even for constant f?? (should not happen)'); return
    if assigned == nbl and ones == 0:
        print(f'RESULT n={n}: every f with f(empty)=0 and s(f)<={s} is constant  => UNSAT', flush=True)
        return
    nodes = [0]
    res = pb.dpll(nodes)
    print(f'DPLL nodes={nodes[0]} result={res} ({time.time()-t0:.1f}s)')
    if res:
        f = [pb.val[B[g]] for g in range(len(m))]
        np.save(f'solution_n{n}_s{s}.npy', np.array(f))
        print('RESULT: non-constant solution found and saved')
    else:
        print(f'RESULT n={n}: UNSAT (no non-constant f with s(f)<={s})')

if __name__ == '__main__':
    main()
