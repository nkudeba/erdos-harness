"""H(n,c) by the scenario method with lookahead (lazy4 + lookahead.refute).
H(n,c): no non-constant f on n vertices with f(empty)=0, s(f) <= c-1 and f = 0 on every graph with an
isolated vertex.  Scenario m (ceil(n/2) <= m <= c-1): every class with < m edges is 0 and every m-edge
class with an isolated vertex is 0; each isolated-free m-edge class K is refuted by propagation or by
lookahead.  (For n = 11, c = 10 the same scenarios are subcase (b) of the n = 11 proof.)
Usage: python iso_la.py n c maxsec WEXTRA depth top budget"""
import sys, time
from lazy4 import Engine
from lookahead import refute, tree_size
from canon import decode
from iso_free import levels_upto, has_isolated
from cache4 import load_cache, save_cache

def main():
    n = int(sys.argv[1]); c = int(sys.argv[2]); s = c - 1
    maxsec = float(sys.argv[3]); WX = int(sys.argv[4]); depth = int(sys.argv[5])
    top = int(sys.argv[6]); budget = int(sys.argv[7])
    t0 = time.time()
    info = load_cache(n); n0 = len(info)
    mmin = (n + 1) // 2
    if mmin > s:
        print(f'RESULT H(n={n}, c={c}): HOLDS automatically (ceil(n/2) = {mmin} > s = {s})'); return
    import os, pickle
    lf = f'levels_n{n}_L{s}.pkl'
    if os.path.exists(lf):
        levels = pickle.load(open(lf, 'rb'))
    else:
        levels = levels_upto(n, s)
        pickle.dump(levels, open(lf, 'wb'))
    print(f'n={n} c={c} s={s}: levels {[len(L) for L in levels]}, cache {n0} ({time.time()-t0:.0f}s)', flush=True)
    allok = True
    for m in range(mmin, s + 1):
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
            print(f' m={m}: base contradictory -> scenario impossible', flush=True); continue
        if time.time() - t0 > 200: save_cache(n, info)
        print(f' m={m}: base {len(known0)} zeros, permanent {len(E.trail)}, candidates {len(cand)} ({time.time()-t0:.0f}s)', flush=True)
        E.deadline = t0 + maxsec
        for rnd in range(2):
            for K in cand:
                if K in E.val and E.val[K] == 0: continue
                if K in E.val:
                    print('   candidate forced to 1 by the base:', K); continue
                r, size = E.run(K, 1, 10 ** 9, 10 ** 6, False)
                how = 'prop'
                if r != 'conflict' and (rnd == 1 or depth == 0 or True):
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
    save_cache(n, info)
    print(f'RESULT H(n={n}, c={c}): ' + ('HOLDS' if allok else 'not established')
          + f' (new infos {len(info)-n0}, {time.time()-t0:.0f}s)', flush=True)

if __name__ == '__main__':
    main()
