"""Case analysis on the low classes left unresolved by lazy2.py.
Loads the info cache and replays the saved permanent decisions, then for the unresolved
classes U (with <= n-2 edges) tries every 0/1 assignment of U other than all-zero (the
all-zero case gives f == 0 by Lemma R), propagating each (no level limit) and reporting
conflicts.  Usage: python lazy_cases.py n W maxseconds [budget]"""
import sys, time, pickle, os, itertools
from lazy2 import Engine, low_classes, save, Conflict, Abort

def main():
    n = int(sys.argv[1]); W = int(sys.argv[2]); maxsec = float(sys.argv[3])
    budget = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 12
    s = n - 2; t0 = time.time()
    cachef = f'lazy2cache_n{n}.pkl'; decf = f'lazy2dec_n{n}_W{W}.pkl'
    with open(cachef, 'rb') as fh: info = pickle.load(fh)
    with open(decf, 'rb') as fh: decisions = pickle.load(fh)
    E = Engine(n, s, info)
    r, _ = E.run(0, 0, W, 10 ** 12, True); assert r == 'ok'
    for (K, v) in decisions:
        if K in E.val:
            assert E.val[K] == v; continue
        r, _ = E.run(K, v, W, 10 ** 12, True); assert r == 'ok'
    levels = low_classes(n, n - 2)
    low = [c for L in levels for c in L]
    U = [K for K in low if K not in E.val]
    print(f'replayed {len(decisions)} decisions, permanent {len(E.trail)}; unresolved low classes {U} '
          f'({time.time()-t0:.0f}s)', flush=True)
    E.deadline = t0 + maxsec
    allok = True
    for vals in itertools.product((0, 1), repeat=len(U)):
        if not any(vals):
            continue
        mark = len(E.trail)
        E.limit = 10 ** 9; E.budget = mark + budget
        n0 = E.newinfo
        try:
            for K, v in zip(U, vals):
                E.assign(K, v)
            E.propagate()
            res = 'NO CONFLICT'
        except Conflict:
            res = 'conflict'
        except Abort:
            res = 'abort'
        size = len(E.trail) - mark
        E.undo(mark)
        print(f'case {dict(zip(U, vals))}: {res} (trail {size}, new infos {E.newinfo-n0}, '
              f't={time.time()-t0:.0f}s)', flush=True)
        if res != 'conflict': allok = False
        if E.newinfo: save(E.info, cachef)
        if time.time() > E.deadline: break
    print('ALL CASES REFUTED' if allok else 'some cases open', flush=True)

if __name__ == '__main__':
    main()
