"""Global sequential failed-literal probing for Turan at n vertices (s = n-2), lazy4 engine,
resumable in chunks.  Every decision (K, v) is justified by a refuted probe K = 1-v given f(empty)=0,
s(f) <= n-2 and all earlier decisions; it is made permanent (propagated, consequences recorded for
classes with <= W edges).  Goal: all classes with <= n-2 edges forced 0 (then f == 0 by Lemma R).
Files: cache4_n{n}.pkl (neighbour lists), seq_dec_n{n}_W{W}.pkl (decisions).
Usage: python seq.py n W budget1,budget2,... maxsec workers [lookahead_depth top lbudget]"""
import sys, time, pickle, os, multiprocessing as mp
from lazy4 import Engine, _init_worker
from lazy2 import low_classes, save
from cache4 import load_cache, save_cache
from memutil import mem
from lookahead import refute, tree_size

def main():
    n = int(sys.argv[1]); W = int(sys.argv[2])
    budgets = [int(x) for x in sys.argv[3].split(',')]
    maxsec = float(sys.argv[4]); workers = int(sys.argv[5])
    la = sys.argv[6:9]
    s = n - 2; t0 = time.time()
    CAP = int(os.environ.get('CAP', '550000'))
    info = load_cache(n)
    decf = f'seq_dec_n{n}_W{W}.pkl'
    decisions = pickle.load(open(decf, 'rb')) if os.path.exists(decf) else []
    print(f'n={n} W={W}: loaded {len(info)} infos, {len(decisions)} decisions ({time.time()-t0:.0f}s) mem {mem()}', flush=True)
    pool = mp.Pool(workers, initializer=_init_worker, initargs=(n,)) if workers > 1 else None
    E = Engine(n, s, info, pool)
    levels = low_classes(n, n - 2)
    low = [c for L in levels for c in L]
    print('classes with <= n-2 edges:', len(low), [len(L) for L in levels], flush=True)
    r, _ = E.run(0, 0, W, 10 ** 12, True); assert r == 'ok'
    for d in decisions:
        K, v = d[0], d[1]
        if K in E.val:
            assert E.val[K] == v; continue
        r, _ = E.run(K, v, W, 10 ** 12, True); assert r == 'ok', 'replay failed'
    print(f'replayed; permanent {len(E.trail)}, resolved low {sum(1 for K in low if K in E.val)} '
          f'({time.time()-t0:.0f}s) mem {mem()}', flush=True)
    last = [time.time(), len(info)]
    def maybe_save(force=False):
        if len(info) != last[1] and (force or time.time() - last[0] > 240):
            save_cache(n, info); save(decisions, decf)
            last[0] = time.time(); last[1] = len(info)
            print(f'   [saved: cache {len(info)}, decisions {len(decisions)}, mem {mem()}]', flush=True)
    E.deadline = t0 + maxsec
    timeout = False
    for budget in budgets:
        changed = True
        while changed and not timeout:
            changed = False
            for K in low:
                if K in E.val: continue
                if time.time() > E.deadline - 5:
                    timeout = True; break
                n0 = len(info); outcome = 'stuck'; size = 0
                for v in (1, 0):
                    r, size = E.run(K, v, 10 ** 9, budget, False)
                    if r == 'abort':
                        outcome = 'abort'; break
                    if r == 'conflict':
                        E.deadline = 1e18
                        r2, _ = E.run(K, 1 - v, W, 10 ** 12, True)
                        E.deadline = t0 + maxsec
                        if r2 != 'ok':
                            print('TOP-LEVEL CONTRADICTION: no solution at all', flush=True)
                            decisions.append((K, 1 - v, 'top-level contradiction'))
                            save(decisions, decf); save_cache(n, info); return
                        decisions.append((K, 1 - v, f'probe {v} refuted, budget {budget}'))
                        outcome = f'refuted K={v} -> {1-v}'; changed = True
                        break
                print(f'b={budget} lvl {K.bit_count()} K={K}: {outcome} (trail {size}) new {len(info)-n0} '
                      f'cache {len(info)} perm {len(E.trail)} t={time.time()-t0:.0f}s', flush=True)
                if len(info) > CAP:
                    keep = set(E.trail)
                    for k in [k for k in info if k not in keep]: del info[k]
                    print(f'   [cache pruned to {len(info)} (permanent classes); mem {mem()}]', flush=True)
                    last[1] = 0
                maybe_save()
                if time.time() > E.deadline - 5: timeout = True
                if timeout: break
        if timeout: break
    if la and not timeout:
        depth = int(la[0]); top = int(la[1]); lb = int(la[2])
        opts = {'top': top, 'budget': lb, 'bigbudget': 2 * 10 ** 6}
        changed = True
        while changed and not timeout:
            changed = False
            if os.environ.get('LA_CANDS', '1') == '1':
                opts['cands'] = [c for c in low if c not in E.val]
            for K in low:
                if K in E.val: continue
                if time.time() > E.deadline - 5:
                    timeout = True; break
                n0 = len(info)
                r, size = E.run(K, 1, 10 ** 9, budgets[0], False)
                if r == 'conflict':
                    how = ('probe', 1)
                else:
                    ok, tree = refute(E, [(K, 1)], depth, opts)
                    how = ('lookahead', tree) if ok else None
                if how is not None:
                    E.deadline = 1e18
                    r2, _ = E.run(K, 0, W, 10 ** 12, True)
                    E.deadline = t0 + maxsec
                    if r2 != 'ok':
                        print('TOP-LEVEL CONTRADICTION: no solution at all', flush=True)
                        decisions.append((K, 0, 'top-level contradiction', how))
                        save(decisions, decf); save_cache(n, info); return
                    decisions.append((K, 0, 'probe 1 refuted' if how[0] == 'probe' else 'lookahead', how))
                    changed = True
                print(f'LA lvl {K.bit_count()} K={K}: ' + ('refuted K=1 -> 0 by ' + how[0] + (f' (tree {tree_size(how[1])})' if how[0] == 'lookahead' else '') if how else 'stuck')
                      + f' new {len(info)-n0} cache {len(info)} perm {len(E.trail)} t={time.time()-t0:.0f}s', flush=True)
                maybe_save()
    bad = [K for K in low if E.val.get(K) != 0]
    maybe_save(force=True); save(decisions, decf)
    print(f'RESULT n={n} W={W}: low classes not forced 0: {len(bad)} / {len(low)}; timeout={timeout}; '
          f'cache {len(info)}; decisions {len(decisions)}; t={time.time()-t0:.0f}s; mem {mem()}', flush=True)
    for K in bad[:40]:
        print('  unresolved:', K.bit_count(), K, E.val.get(K))
    if pool: pool.terminate()

if __name__ == '__main__':
    main()
