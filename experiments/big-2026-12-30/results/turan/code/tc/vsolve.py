"""Isolated-vertex step by the T-decomposition.
Let f be a property on k vertices with s(f) <= S and f(empty) = 0 that does NOT vanish on all graphs
with an isolated vertex.  Let T (1 <= T <= k-2) be the largest number of isolated vertices of a positive
graph and g(H) := f(H + T K1) for graphs H on N = k - T vertices.  Then:
  (1) g = 0 on every H with an isolated vertex (H + T K1 has > T isolated vertices), and g is not 0;
  (2) s(g, H) <= S for every H (flip pairs inside H);
  (3) if H has exactly one isolated vertex z: in G = H + T K1 (f(G) = 0) the T+1 isolated vertices are
      equivalent, and the only flips of G reaching a graph with exactly T isolated vertices join one of
      them to a non-isolated vertex v; so s(f, G) >= (T+1) s(g, H), i.e. s(g, H) <= floor(S/(T+1));
  (4) if H has exactly two isolated vertices: the only such flips join two of the T+2 isolated vertices
      of G, C(T+2,2) pairs, so s(g, H) <= floor(S / C(T+2,2)).
  (In (3), (4): every flip of H that keeps an isolated vertex gives g = 0 = g(H); so s(g,H) counts exactly
   the flips described.)
V(T; N, S) = set of g satisfying (1)-(4).  If V(T; k-T, S) is empty for every T = 1..k-2, then every f
on k vertices with s(f) <= S and f(empty) = 0 vanishes on graphs with an isolated vertex.
This script decides V(T; N, S) = empty by exhaustive full-data search (closure blocks for bound S,
per-class bounds (2)-(4), all isolated classes fixed to 0, scenario on the least positive level m:
g = 0 below m, each isolated-free class at level m probed := 1; m <= S since a least positive graph
has all deletions sensitive... and those deletions are isolated-free or not, either way value 0).
Usage: python tc/vsolve.py k S T maxsec   (N = k - T <= 9)
"""
import sys, os, time, pickle
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.setrecursionlimit(1000000)
import threading
import numpy as np
from solve import load, closure
from canon import decode
from memutil import mem
from math import comb

class Timeout(Exception):
    pass

class PBB:
    """dpll.PB with a bound per constraint."""
    def __init__(self, nblocks, cons, bounds):
        self.nb = nblocks; self.cons = cons; self.bd = bounds
        self.val = [-1] * nblocks; self.trail = []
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
        val = self.val; cons = self.cons; bd = self.bd
        i = start
        while i < len(self.trail):
            K = self.trail[i]; i += 1
            for ci in self.watch[K]:
                b, lst = cons[ci]; s = bd[ci]
                vb = val[b]
                if vb >= 0:
                    D = 0
                    for L, W in lst:
                        vl = val[L]
                        if vl >= 0 and vl != vb: D += W
                    if D > s: return False
                    for L, W in lst:
                        if val[L] < 0 and D + W > s: self.assign(L, vb)
                else:
                    D0 = D1 = 0
                    for L, W in lst:
                        vl = val[L]
                        if vl == 1: D0 += W
                        elif vl == 0: D1 += W
                    if D0 > s and D1 > s: return False
                    if D0 > s: self.assign(b, 1)
                    elif D1 > s: self.assign(b, 0)
        return True

def main():
    k = int(sys.argv[1]); S = int(sys.argv[2]); T = int(sys.argv[3]); maxsec = float(sys.argv[4])
    N = k - T; t0 = time.time(); deadline = t0 + maxsec
    m_, comp, nb = load(N)
    C = len(m_)
    d = np.load(f'data_n{N}.npz'); codes = [int(c) for c in d['codes']]
    level = [int(x) for x in m_]
    niso = [[a.bit_count() for a in decode(N, c)].count(0) for c in codes]
    uf, _ = closure(C, nb, S + 1)
    roots = {}; B = [0] * C
    for g in range(C):
        r = uf.f(g)
        if r not in roots: roots[r] = len(roots)
        B[g] = roots[r]
    nbl = len(roots)
    cons = []; bounds = []
    for g in range(C):
        agg = {}
        for h, w in nb[g].items():
            if B[h] != B[g]: agg[B[h]] = agg.get(B[h], 0) + w
        cons.append((B[g], sorted(agg.items())))
        bounds.append(S if niso[g] == 0 else (S // (T + 1) if niso[g] == 1 else
                      (S // comb(T + 2, 2) if niso[g] == 2 else S)))
    pb = PBB(nbl, cons, bounds)
    blev = [10 ** 9] * nbl
    for g in range(C): blev[B[g]] = min(blev[B[g]], level[g])
    order = sorted(range(nbl), key=lambda K: blev[K])
    # facts (1): isolated classes -> 0
    mk0 = len(pb.trail)
    for g in range(C):
        if niso[g] > 0 and pb.val[B[g]] < 0: pb.assign(B[g], 0)
        elif niso[g] > 0 and pb.val[B[g]] == 1:
            print('isolated class in a block with value 1?!'); return
    if not pb.propagate(mk0):
        print(f'V(T={T}; N={N}, S={S}) = EMPTY: the facts alone are contradictory'); return
    nodes = [0]
    def probe_fix(blocks):
        changed = True
        while changed:
            changed = False
            for K in blocks:
                if pb.val[K] >= 0: continue
                for v in (1, 0):
                    mk = len(pb.trail); pb.assign(K, v); ok = pb.propagate(mk); pb.undo(mk)
                    if not ok:
                        mk = len(pb.trail); pb.assign(K, 1 - v)
                        if not pb.propagate(mk): return False
                        changed = True; break
        return True
    def search():
        nodes[0] += 1
        if time.time() > deadline: raise Timeout
        free = [K for K in order if pb.val[K] < 0]
        if not free: return list(pb.val)
        mk = len(pb.trail)
        if not probe_fix(free[:400]):
            pb.undo(mk); return None
        free = [K for K in order if pb.val[K] < 0]
        if not free:
            sol = list(pb.val); pb.undo(mk); return sol
        K = free[0]
        for v in (1, 0):
            mk2 = len(pb.trail); pb.assign(K, v)
            if pb.propagate(mk2):
                sol = search()
                if sol is not None:
                    pb.undo(mk); return sol
            pb.undo(mk2)
        pb.undo(mk); return None
    free_cls = [g for g in range(C) if niso[g] == 0]
    print(f'V(T={T}; N={N}, S={S}): classes {C}, blocks {nbl}, isolated-free {len(free_cls)}, bounds '
          f'{S}/{S // (T + 1)}/{S // comb(T + 2, 2)} ({time.time()-t0:.0f}s)', flush=True)
    status = 'EMPTY'
    try:
        for m in range((N + 1) // 2, S + 1):
            mkm = len(pb.trail)
            ok = True
            for g in free_cls:
                if level[g] < m:
                    if pb.val[B[g]] == 1: ok = False; break
                    if pb.val[B[g]] < 0: pb.assign(B[g], 0)
            if ok: ok = pb.propagate(mkm)
            refuted = 0; cand = [g for g in free_cls if level[g] == m]
            if ok:
                for g in cand:
                    K = B[g]
                    if pb.val[K] == 0: refuted += 1; continue
                    mk = len(pb.trail)
                    if pb.val[K] < 0: pb.assign(K, 1)
                    sol = search() if pb.propagate(mk) else None
                    pb.undo(mk)
                    if sol is not None:
                        f = [sol[B[h]] for h in range(C)]
                        np.save(f'tc/vsol_k{k}_S{S}_T{T}.npy', np.array(f))
                        print(f'  m={m}: SOLUTION g with g(class {codes[g]}) = 1 (saved)', flush=True)
                        status = 'NONEMPTY'; break
                    refuted += 1
                    mk = len(pb.trail); pb.assign(K, 0)
                    if not pb.propagate(mk): break
            pb.undo(mkm)
            print(f'  m={m}: {len(cand)} candidates refuted{" (facts contradictory)" if not ok else ""} '
                  f'(nodes {nodes[0]}, {time.time()-t0:.0f}s)', flush=True)
            if status != 'EMPTY': break
    except Timeout:
        status = 'TIMEOUT'
    print(f'RESULT V(T={T}; N={N}, S={S}) {status} ({time.time()-t0:.0f}s, nodes {nodes[0]}) mem {mem()}', flush=True)

if __name__ == '__main__':
    threading.stack_size(200 * 1024 * 1024)
    t = threading.Thread(target=main); t.start(); t.join()
