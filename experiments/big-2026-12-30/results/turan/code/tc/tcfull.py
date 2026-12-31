"""Full-data classification check (small n): every graph property f on n vertices with f(empty) = 0
and s(f) <= S lies in {0, A, B, C}, where
   A = [some vertex has degree n-1], B = [no isolated vertex], C = [no isolated vertex, no vertex of degree n-1].
Three steps, each a complete (exhaustive) search with sound propagation on the full class data
(dpll.PB with closure blocks; every inference is a consequence of s(f, G) <= S at every class G):
 (a) Z(n,S): f vanishes on every graph with an isolated vertex.  Scenario m = least edge number of a
     positive graph with an isolated vertex (m <= S by the Lemma-0 argument, since all deletions of
     such a graph again have an isolated vertex).  Facts: isolated-vertex classes with < m edges are 0.
     Each isolated-vertex m-edge class K: assume K = 1 and search exhaustively (propagation, failed
     literals, DPLL) for a solution; none -> K = 0 in the scenario (added as a fact).
 (b) boundary: by (a) applied to f, and to G -> f(complement G) or 1 - f(complement G) (whichever is 0 at
     the empty graph), f = 0 on isolated-vertex graphs and f = b := f(K_n) on graphs with a vertex of
     degree n-1.
 (c) with those boundary values, for b in {0,1}: exhaustive search for all solutions; each must be
     0, A, B or C.
Usage: python tc/tcfull.py n S timelimit_seconds
"""
import sys, time, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.setrecursionlimit(1000000)
import numpy as np
from dpll import PB, build
from canon import decode
from memutil import mem

class Timeout(Exception):
    pass

def main():
    n = int(sys.argv[1]); S = int(sys.argv[2]); T = float(sys.argv[3]); t0 = time.time()
    os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    m, comp, nb, B, nbl, cons = build(n, S)
    d = np.load(f'data_n{n}.npz'); codes = [int(c) for c in d['codes']]
    C = len(m)
    degs = [[a.bit_count() for a in decode(n, c)] for c in codes]
    iso = [min(x) == 0 for x in degs]
    dom = [max(x) == n - 1 for x in degs]
    A = [int(x) for x in dom]; Bp = [int(not i) for i in iso]; Cp = [int((not iso[g]) and not dom[g]) for g in range(C)]
    level = [int(x) for x in m]
    # block -> min level, used for branching order
    blev = [10 ** 9] * nbl
    for g in range(C):
        blev[B[g]] = min(blev[B[g]], level[g])
    order = sorted(range(nbl), key=lambda K: blev[K])
    print(f'n={n} S={S}: classes {C}, blocks {nbl} ({time.time()-t0:.0f}s) mem {mem()}', flush=True)
    pb = PB(nbl, cons, S)
    stats = {'nodes': 0}

    def search(collect, limit_sol):
        """exhaustive DPLL from the current state; returns list of solutions (as block values) up to limit."""
        sols = []
        def rec(pos):
            stats['nodes'] += 1
            if time.time() - t0 > T:
                raise Timeout
            while pos < nbl and pb.val[order[pos]] >= 0:
                pos += 1
            if pos == nbl:
                sols.append(list(pb.val)); return len(sols) >= limit_sol
            K = order[pos]
            for v in (1, 0):
                mk = len(pb.trail); pb.assign(K, v)
                if pb.propagate(mk):
                    if rec(pos + 1):
                        pb.undo(mk); return True
                pb.undo(mk)
            return False
        rec(0)
        return sols

    def setfacts(facts):
        """assign (block, value) facts; returns (ok, mark)."""
        mk = len(pb.trail)
        for K, v in facts:
            if pb.val[K] >= 0:
                if pb.val[K] != v:
                    return False, mk
                continue
            pb.assign(K, v)
        return pb.propagate(mk), mk

    # f(empty) = 0
    ok, base = setfacts([(B[0], 0)]); assert ok
    # ---- (a) Z(n,S)
    isocl = [g for g in range(C) if iso[g] and 1 <= level[g] <= S]
    zero_iso = []          # isolated-vertex classes known 0 in the current scenario chain
    for mm in range(1, S + 1):
        cand = [g for g in isocl if level[g] == mm]
        ok, mk = setfacts([(B[g], 0) for g in zero_iso])
        if not ok:
            print(f' (a) m={mm}: scenario facts contradictory -> impossible', flush=True)
            pb.undo(mk); zero_iso += cand; continue
        refuted = 0
        for K in cand:
            if pb.val[B[K]] == 0:
                refuted += 1; continue
            if pb.val[B[K]] == 1:
                print(f' (a) m={mm}: candidate forced to 1 by the facts?!', flush=True)
            mk2 = len(pb.trail); pb.assign(B[K], 1)
            if pb.propagate(mk2):
                try:
                    sols = search(False, 1)
                except Timeout:
                    pb.undo(mk2); pb.undo(mk)
                    print(f' (a) m={mm}: TIMEOUT at candidate {codes[K]} ({time.time()-t0:.0f}s, nodes {stats["nodes"]})'); return
                if sols:
                    f = [sols[0][B[g]] for g in range(C)]
                    print(f' (a) m={mm}: SOLUTION with an isolated-vertex positive graph! class {codes[K]}, '
                          f'#pos {sum(f)}', flush=True)
                    np.save(f'tc/sol_n{n}_S{S}_iso.npy', np.array(f))
                    pb.undo(mk2); pb.undo(mk); return
            pb.undo(mk2)
            pb.assign(B[K], 0); assert pb.propagate(len(pb.trail) - 1)
            refuted += 1
        pb.undo(mk)
        zero_iso += cand
        print(f' (a) m={mm}: {len(cand)} candidates, all refuted ({time.time()-t0:.0f}s, nodes {stats["nodes"]}) mem {mem()}', flush=True)
    print(f'(a) Z({n},{S}) holds: f vanishes on every graph with an isolated vertex', flush=True)
    # ---- (b)+(c)
    allsols = []
    for b in (0, 1):
        facts = [(B[g], 0) for g in range(C) if iso[g]] + [(B[g], b) for g in range(C) if dom[g]]
        ok, mk = setfacts(facts)
        if not ok:
            print(f' (c) b={b}: boundary values contradictory'); pb.undo(mk); continue
        try:
            sols = search(True, 100)
        except Timeout:
            print(f' (c) b={b}: TIMEOUT ({time.time()-t0:.0f}s)'); return
        for sv in sols:
            f = [sv[B[g]] for g in range(C)]
            name = '0' if not any(f) else 'A' if f == A else 'B' if f == Bp else 'C' if f == Cp else 'OTHER'
            allsols.append(name)
        pb.undo(mk)
        print(f' (c) b={b}: solutions {allsols} ({time.time()-t0:.0f}s, nodes {stats["nodes"]})', flush=True)
    verdict = all(x in ('0', 'A', 'B', 'C') for x in allsols)
    print(f'RESULT n={n} S={S}: every f with f(empty)=0, s<=S is in {{0,A,B,C}}: {verdict}; found {sorted(allsols)} '
          f'({time.time()-t0:.0f}s) mem {mem()}', flush=True)

if __name__ == '__main__':
    import threading
    threading.stack_size(200 * 1024 * 1024)
    t = threading.Thread(target=main); t.start(); t.join()
