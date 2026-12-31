"""Clean replay of a seq.py decision file: re-derives the justification of every decision.
For each decision (K, v, how[, proof]) in order, with the permanent facts of all earlier decisions:
  'probe b refuted'  : propagating K = b (= 1-v) must end in a contradiction;
  'lookahead'        : the recorded proof tree (lookahead.refute format) is re-checked step by step;
  'case-split'       : proof = list of assignments lists; each must propagate to a contradiction
                       (they cover all cases, see the decision's comment);
then K = v is made permanent (window W).  Finally every class with <= n-2 edges must be 0.
Resumable: progress is saved to verify_seq_n{n}_W{W}.state (number of decisions checked).
Usage: python verify_seq.py n W maxsec workers"""
import sys, time, pickle, os, multiprocessing as mp
from lazy4 import Engine, _init_worker
from lazy2 import low_classes
from cache4 import load_cache
from memutil import mem

BIG = 5 * 10 ** 6

def check_tree(E, t):
    """re-check a proof tree produced by lookahead.refute; returns True if valid."""
    kind = t[0]
    mark = len(E.trail)
    assumptions = t[1]
    r, _ = E.run_many(assumptions, 10 ** 9, BIG, True)
    if r == 'conflict':
        return kind == 'prop' or True
    if r != 'ok':
        return False
    try:
        if kind == 'prop':
            return False
        steps = t[2]
        for st in steps:
            if st[0] == 'both':
                X = st[1]
                for b in (1, 0):
                    r, _ = E.run(X, b, 10 ** 9, BIG, False)
                    if r != 'conflict':
                        return False
                return True
            if st[0] == 'unit':
                X, b = st[1], st[2]
                r, _ = E.run(X, 1 - b, 10 ** 9, BIG, False)
                if r != 'conflict':
                    return False
            elif st[0] == 'unit-split':
                X, b, sub = st[1], st[2], st[3]
                if not check_tree(E, sub):
                    return False
            else:
                return False
            r, _ = E.run(X, b, 10 ** 9, BIG, True)
            if r == 'conflict':
                return True
            if r != 'ok':
                return False
        if kind == 'split':
            X, t1, t0 = t[3], t[4], t[5]
            return t1[1] == [(X, 1)] and t0[1] == [(X, 0)] and check_tree(E, t1) and check_tree(E, t0)
        return False
    finally:
        E.undo(mark)

def main():
    n = int(sys.argv[1]); W = int(sys.argv[2]); maxsec = float(sys.argv[3]); workers = int(sys.argv[4])
    t0 = time.time()
    info = load_cache(n)
    dec = pickle.load(open(f'seq_dec_n{n}_W{W}.pkl', 'rb'))
    stf = f'verify_seq_n{n}_W{W}.state'
    done = int(open(stf).read()) if os.path.exists(stf) else 0
    pool = mp.Pool(workers, initializer=_init_worker, initargs=(n,)) if workers > 1 else None
    E = Engine(n, n - 2, info, pool)
    r, _ = E.run(0, 0, W, 10 ** 12, True); assert r == 'ok'
    print(f'n={n} W={W}: {len(dec)} decisions, {done} already verified ({time.time()-t0:.0f}s)', flush=True)
    bad = 0
    for i, d in enumerate(dec):
        K, v, how = d[0], d[1], d[2]
        if i >= done:
            if time.time() > t0 + maxsec:
                break
            if K in E.val:
                ok = E.val[K] == v
            elif how.startswith('probe'):
                b = int(how.split()[1])
                ok = (b == 1 - v) and E.run(K, b, 10 ** 9, BIG, False)[0] == 'conflict'
            elif how == 'lookahead':
                ok = check_tree(E, d[3][1]) and d[3][1][1] == [(K, 1 - v)]
            elif how.startswith('case-split'):
                ok = all(E.run_many(c, 10 ** 9, BIG, False)[0] == 'conflict' for c in d[3])
            elif how == 'top-level contradiction':
                ok = E.run(K, 1 - v, 10 ** 9, BIG, False)[0] == 'conflict' and \
                     E.run(K, v, 10 ** 9, BIG, False)[0] == 'conflict'
                print(f'decision {i}: top-level contradiction verified: {ok}', flush=True)
                if ok:
                    print('VERDICT: no property with f(empty)=0 and s <= n-2 exists (verified)'); return
            else:
                ok = False
            if not ok:
                bad += 1
                print(f'decision {i} K={K} v={v} ({how}): NOT VERIFIED', flush=True)
            if i % 50 == 0:
                print(f'  {i+1}/{len(dec)} checked, failures {bad}, perm {len(E.trail)}, cache {len(info)}, '
                      f't={time.time()-t0:.0f}s mem {mem()}', flush=True)
        if K in E.val:
            assert E.val[K] == v
        else:
            r, _ = E.run(K, v, W, 10 ** 12, True); assert r == 'ok'
        if i >= done and bad == 0:
            open(stf, 'w').write(str(i + 1))
    else:
        low = [c for L in low_classes(n, n - 2) for c in L]
        notzero = [c for c in low if E.val.get(c) != 0]
        print(f'all {len(dec)} decisions processed, failures {bad}; low classes not forced 0: {len(notzero)} / {len(low)}')
        if bad == 0 and not notzero:
            print(f'VERDICT n={n}: every property with f(empty)=0 and s <= n-2 vanishes on all classes with <= n-2 edges (verified)')
    print(f'stopped at {time.time()-t0:.0f}s, failures {bad}', flush=True)
    if pool: pool.terminate()

if __name__ == '__main__':
    main()
