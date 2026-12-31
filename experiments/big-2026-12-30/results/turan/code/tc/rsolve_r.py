"""(Generalised to region level r: tc/rsolve_r.py k S maxsec Tlist r.)  Original description (r = 1):
Isolated-vertex step at (k, S), case T >= 2, on the isolated-vertex REGION.
Let f on k vertices have s(f) <= S, f(empty) = 0, and let T >= 2 be the largest number of isolated
vertices of a positive graph.  Represent a k-vertex graph G with an isolated vertex by Y = G minus one
isolated vertex (a (k-1)-vertex graph; this is a bijection of classes) and put g(Y) = f(Y + K1) = f0(Y).
Constraint used at G = Y + K1 (x the added isolated vertex): only the flips of G whose result again has an
isolated vertex (all others are dropped, which is sound):
   - flips inside Y: Y^e + K1, weight w_{k-1}(Y, Y^e)                       (always in the region)
   - flips x-v (v in Y) such that Y + (pendant at v) still has an isolated vertex z: representative
     (Y + pendant at v) - z, weight 1 each (computed by canonical labelling).
Scenario (T, m) of tc/scen.py at k vertices, in terms of g (T' = T - 1 >= 1 isolated vertices in Y):
   g = 0 on Y with > T' isolated vertices, and on Y with exactly T' isolated vertices and < m edges;
   every Y with exactly T' isolated vertices and m edges is probed := 1 (exhaustive search).
All refuted for all m and all T = 2..k-2 => no f has T >= 2.  (T = 1 is tc/vsolve.py.)
Usage: python tc/rsolve.py k S maxsec [Tlist]       (k - 1 <= 9: full data of k-1 vertices)
"""
import sys, os, time, pickle
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.setrecursionlimit(1000000)
import threading
import numpy as np
from solve import load, closure
from canon import decode, canon
from memutil import mem
from vsolve import PBB, Timeout

def region_extra(k, codes, idx, r=1):
    """Region of level r: k-vertex graphs with >= r isolated vertices, represented by Y with
    G = Y + r K1 (Y on n1 = k - r vertices).  Extra weights of flips leaving Y's vertex set but staying
    in the region:  x-v (x one of the r extra isolated vertices, v in Y): weight r per v, kept iff
    Y + pendant(v) has an isolated vertex (representative: remove one);  x-x': weight C(r,2), kept iff
    Y has >= 2 isolated vertices (representative: Y + K2 minus two isolated vertices of Y)."""
    n1 = k - r
    extra = {}
    def rep(Z, nz):
        iso = [u for u in range(nz) if Z[u] == 0]
        z = iso[0]
        keep = [u for u in range(nz) if u != z]
        pos = {u: i for i, u in enumerate(keep)}
        A = [0] * (nz - 1)
        for u in keep:
            for w in keep:
                if (Z[u] >> w) & 1: A[pos[u]] |= 1 << pos[w]
        return A
    for g, c in enumerate(codes):
        adj = decode(n1, c)
        isoY = [u for u in range(n1) if adj[u] == 0]
        if not isoY:
            continue
        d = {}
        for v in range(n1):
            Z = list(adj) + [1 << v]
            Z[v] |= 1 << n1
            if any(Z[u] == 0 for u in range(n1 + 1)):
                h = idx[canon(n1, rep(Z, n1 + 1))]
                d[h] = d.get(h, 0) + r
        if r >= 2 and len(isoY) >= 2:
            # Y + K2 minus two isolated vertices of Y  ==  Y with an edge between two of its isolated vertices
            A = list(adj); a, b = isoY[0], isoY[1]
            A[a] |= 1 << b; A[b] |= 1 << a
            h = idx[canon(n1, A)]
            d[h] = d.get(h, 0) + r * (r - 1) // 2
        extra[g] = d
    return extra

LOOK = os.environ.get('LOOK', '') == '1'
WIDTH = int(os.environ.get('WIDTH', '400'))

def main():
    k = int(sys.argv[1]); S = int(sys.argv[2]); maxsec = float(sys.argv[3])
    Tlist = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else list(range(2, k - 1))
    r = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    assert all(T >= max(r, 2) for T in Tlist)
    n1 = k - r; t0 = time.time(); deadline = t0 + maxsec
    m_, comp, nb = load(n1)
    C = len(m_)
    d = np.load(f'data_n{n1}.npz'); codes = [int(c) for c in d['codes']]
    idx = {c: i for i, c in enumerate(codes)}
    level = [int(x) for x in m_]
    niso = [[a.bit_count() for a in decode(n1, c)].count(0) for c in codes]
    exf = f'tc/region_extra_k{k}_r{r}.pkl'
    if os.path.exists(exf):
        extra = pickle.load(open(exf, 'rb'))
    else:
        extra = region_extra(k, codes, idx, r); pickle.dump(extra, open(exf, 'wb'))
    for g, dd in extra.items():
        for h, w in dd.items():
            nb[g][h] = nb[g].get(h, 0) + w
    print(f'region problem k={k} S={S} r={r}: {C} classes, {len(extra)} with extra pendant-join weights '
          f'({time.time()-t0:.0f}s) mem {mem()}', flush=True)
    uf, _ = closure(C, nb, S + 1)
    roots = {}; B = [0] * C
    for g in range(C):
        rt = uf.f(g)
        if rt not in roots: roots[rt] = len(roots)
        B[g] = roots[rt]
    nbl = len(roots)
    cons = []
    for g in range(C):
        agg = {}
        for h, w in nb[g].items():
            if B[h] != B[g]: agg[B[h]] = agg.get(B[h], 0) + w
        cons.append((B[g], sorted(agg.items())))
    del nb
    pb = PBB(nbl, cons, [S] * C)
    blev = [10 ** 9] * nbl
    for g in range(C): blev[B[g]] = min(blev[B[g]], level[g])
    order = sorted(range(nbl), key=lambda K: blev[K])
    print(f'  blocks {nbl} ({time.time()-t0:.0f}s) mem {mem()}', flush=True)
    nodes = [0]
    best = [None]
    def probe_fix(blocks):
        changed = True
        while changed:
            changed = False
            bb = (-1, None)
            for K in blocks:
                if pb.val[K] >= 0: continue
                sz = {}
                for v in (1, 0):
                    mk = len(pb.trail); pb.assign(K, v); ok = pb.propagate(mk); sz[v] = len(pb.trail) - mk; pb.undo(mk)
                    if not ok:
                        mk = len(pb.trail); pb.assign(K, 1 - v)
                        if not pb.propagate(mk): return False
                        changed = True; break
                else:
                    if min(sz[0], sz[1]) > bb[0]: bb = (min(sz[0], sz[1]), K)
            best[0] = bb[1]
        return True
    def search():
        nodes[0] += 1
        if time.time() > deadline: raise Timeout
        free = [K for K in order if pb.val[K] < 0]
        if not free: return list(pb.val)
        mk = len(pb.trail)
        if not probe_fix(free[:WIDTH]):
            pb.undo(mk); return None
        free = [K for K in order if pb.val[K] < 0]
        if not free:
            sol = list(pb.val); pb.undo(mk); return sol
        K = best[0] if (LOOK and best[0] is not None and pb.val[best[0]] < 0) else free[0]
        for v in (1, 0):
            mk2 = len(pb.trail); pb.assign(K, v)
            if pb.propagate(mk2):
                sol = search()
                if sol is not None:
                    pb.undo(mk); return sol
            pb.undo(mk2)
        pb.undo(mk); return None
    stf = f'tc/rstate_k{k}_S{S}_r{r}.pkl'
    st = pickle.load(open(stf, 'rb')) if os.path.exists(stf) else {}
    allok = True
    try:
        for T in Tlist:
            Tp = T - r; Nn = k - T
            for m in range((Nn + 1) // 2, min(S, Nn * (Nn - 1) // 2) + 1):
                if st.get((T, m)) == 'refuted':
                    continue
                ts = time.time()
                mk0 = len(pb.trail); ok = True
                for g in range(C):
                    if niso[g] > Tp or (niso[g] == Tp and level[g] < m) or codes[g] == 0:
                        if pb.val[B[g]] == 1: ok = False; break
                        if pb.val[B[g]] < 0: pb.assign(B[g], 0)
                if ok: ok = pb.propagate(mk0)
                cand = [g for g in range(C) if niso[g] == Tp and level[g] == m]
                res = 'refuted'
                done_c = st.get(('partial', T, m), set())
                if ok:
                    mkp = len(pb.trail)
                    for g in cand:                     # candidates refuted in an earlier chunk: facts
                        if codes[g] in done_c and pb.val[B[g]] < 0: pb.assign(B[g], 0)
                    ok = pb.propagate(mkp)
                if ok:
                    for g in cand:
                        K = B[g]
                        if pb.val[K] == 0: continue
                        mk = len(pb.trail)
                        if pb.val[K] < 0: pb.assign(K, 1)
                        sol = search() if pb.propagate(mk) else None
                        pb.undo(mk)
                        if sol is not None:
                            np.save(f'tc/rsol_k{k}_S{S}_r{r}_T{T}_m{m}.npy', np.array([sol[B[h]] for h in range(C)]))
                            res = 'SOLUTION'; break
                        done_c.add(codes[g]); st[('partial', T, m)] = done_c
                        pickle.dump(st, open(stf, 'wb'))
                        mk = len(pb.trail); pb.assign(K, 0)
                        if not pb.propagate(mk): break
                pb.undo(mk0)
                st[(T, m)] = res
                pickle.dump(st, open(stf, 'wb'))
                print(f'  scenario T={T} m={m}: {len(cand)} candidates: {res}{" (facts contradictory)" if not ok else ""} '
                      f'(nodes {nodes[0]}, {time.time()-ts:.0f}s) mem {mem()[0]}MB', flush=True)
                if res != 'refuted': allok = False
    except Timeout:
        print('  TIMEOUT (resumable)', flush=True); allok = None
    print(f'RESULT region k={k} S={S} T in {Tlist}: {"ALL REFUTED" if allok else ("INCOMPLETE" if allok is None else "SOLUTIONS")} '
          f'({time.time()-t0:.0f}s) mem {mem()}', flush=True)

if __name__ == '__main__':
    threading.stack_size(200 * 1024 * 1024)
    t = threading.Thread(target=main); t.start(); t.join()
