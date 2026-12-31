"""n = 11, s = 9, isolated-free case (subcase (b)): scenario m = least edge number of a positive graph,
all positive m-edge graphs isolated-free.  Facts: every class with < m edges is 0, every m-edge class
with an isolated vertex is 0.  Each isolated-free m-edge class K is refuted (K = 0 in the scenario)
by plain propagation or, failing that, by lookahead.refute.  All refuted -> scenario impossible.
Usage: python n11_iso.py maxsec WEXTRA depth top budget"""
import sys, time, pickle, os
from lazy4 import Engine
from lookahead import refute, tree_size
from canon import decode
from iso_free import levels_upto, has_isolated
from cache4 import load_cache, save_cache

def main():
    n = 11; s = 9
    maxsec = float(sys.argv[1]); WX = int(sys.argv[2]); depth = int(sys.argv[3])
    top = int(sys.argv[4]); budget = int(sys.argv[5])
    t0 = time.time()
    info = load_cache(n)
    n0 = len(info)
    levels = levels_upto(n, s)
    print(f'n={n} s={s}: levels {[len(L) for L in levels]}, cache {n0} ({time.time()-t0:.0f}s)', flush=True)
    allok = True
    for m in range((n + 1) // 2, s + 1):
        E = Engine(n, s, info)
        known0 = [g for L in levels[:m] for g in L] + [g for g in levels[m] if has_isolated(n, g)]
        cand = [g for g in levels[m] if not has_isolated(n, g)]
        W = m + WX
        bad = False
        for g in known0:
            if g in E.val:
                if E.val[g] != 0: bad = True; break
                continue
            r, _ = E.run(g, 0, W, 10 ** 12, True)
            if r != 'ok': bad = True; break
        if bad:
            print(f' m={m}: base contradictory -> scenario impossible'); continue
        E.deadline = t0 + maxsec
        open_ = []
        for rnd in range(2):
            for K in cand:
                if K in E.val and E.val[K] == 0: continue
                r, size = E.run(K, 1, 10 ** 9, 10 ** 6, False)
                how = 'prop'
                if r != 'conflict':
                    ok, tree = refute(E, [(K, 1)], depth, {'top': top, 'budget': budget})
                    if ok: r = 'conflict'; how = f'lookahead (tree {tree_size(tree)})'
                    if rnd == 1 or ok:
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
    save_cache(n, info)
    print(f'RESULT n=11 isolated-free scenarios: ' + ('ALL IMPOSSIBLE' if allok else 'not established')
          + f' (new infos {len(info)-n0}, {time.time()-t0:.0f}s)', flush=True)

if __name__ == '__main__':
    main()
