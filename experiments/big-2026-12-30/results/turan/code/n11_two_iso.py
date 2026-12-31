"""n = 11, s = 9, under hypothesis Z2: f = 0 on every graph with >= 2 isolated vertices
(this holds in any counterexample if every Turan-tight 10-vertex property vanishes on graphs with an
isolated vertex, statement T(10), applied to f0(H) = f(H + K1)).
Scenario m = least edge number of a positive graph (m >= 5 since a positive graph has <= 1 isolated
vertex): every class with < m edges is 0 (plus Z2 as oracle).  Each m-edge class with <= 1 isolated
vertex is refuted by propagation or lookahead.  All refuted for m = 5..9 -> Z2 is impossible.
Usage: python n11_two_iso.py maxsec WEXTRA depth top budget"""
import sys, time
from oracle_engine import OEngine, niso_oracle
from lookahead import refute, tree_size
from canon import decode
from iso_free import levels_upto
from cache4 import load_cache, save_cache

def main():
    n = 11; s = 9
    maxsec = float(sys.argv[1]); WX = int(sys.argv[2]); depth = int(sys.argv[3])
    top = int(sys.argv[4]); budget = int(sys.argv[5])
    t0 = time.time()
    info = load_cache(n); n0 = len(info)
    levels = levels_upto(n, s)
    orc = niso_oracle(n, 2, 0)
    def niso(g): return sum(1 for a in decode(n, g) if a == 0)
    allok = True
    for m in range(5, s + 1):
        E = OEngine(n, s, info, orc)
        W = m + WX
        cand = [g for g in levels[m] if niso(g) <= 1]
        bad = False
        for g in [g for L in levels[:m] for g in L]:
            if g in E.val:
                if E.val[g] != 0: bad = True; break
                continue
            r, _ = E.run(g, 0, W, 10 ** 12, True)
            if r != 'ok': bad = True; break
        if bad:
            print(f' m={m}: base contradictory -> scenario impossible', flush=True); continue
        print(f' m={m}: permanent {len(E.trail)}, candidates {len(cand)} ({time.time()-t0:.0f}s)', flush=True)
        E.deadline = t0 + maxsec
        for rnd in range(2):
            for K in cand:
                if E.val.get(K) == 0: continue
                if K in E.val:
                    print('   candidate forced to 1 by the base:', K); continue
                r, size = E.run(K, 1, 10 ** 9, 10 ** 6, False)
                how = 'prop'
                if r != 'conflict' and rnd == 1:
                    ok, tree = refute(E, [(K, 1)], depth, {'top': top, 'budget': budget})
                    if ok: r = 'conflict'; how = f'lookahead (tree {tree_size(tree)})'
                    print(f'   K={K} degs={sorted([a.bit_count() for a in decode(n, K)], reverse=True)}: '
                          f'{r} via {how}; infos {len(info)}, t={time.time()-t0:.0f}s', flush=True)
                if r == 'conflict':
                    E.deadline = 1e18
                    r2, _ = E.run(K, 0, W, 10 ** 12, True); assert r2 == 'ok'
                    E.deadline = t0 + maxsec
                if time.time() > t0 + maxsec: break
            if time.time() > t0 + maxsec: break
        open_ = [K for K in cand if E.val.get(K) != 0]
        print(f' m={m}: candidates {len(cand)}, open {len(open_)} ({time.time()-t0:.0f}s)', flush=True)
        if open_: allok = False
        if time.time() > t0 + maxsec: allok = False; print(' timeout'); break
    if len(info) < 700000: save_cache(n, info)
    print('RESULT n=11 under Z2: ' + ('ALL SCENARIOS IMPOSSIBLE' if allok else 'not established')
          + f' ({time.time()-t0:.0f}s)', flush=True)

if __name__ == '__main__':
    main()
