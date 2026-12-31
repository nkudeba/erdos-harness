"""Clean replay of the whole n = 10 (or any n) derivation from the saved decision list.
  1. f(empty) := 0, propagate (permanent facts only for classes with <= W edges).
  2. For every saved decision (K, v), in order: the probe K := 1-v (no level limit) must end in
     a conflict; then K := v is recorded permanently.
  3. The classes with <= n-2 edges still unresolved, U, are split into all 0/1 cases except
     all-zero; each case must end in a conflict.  (All-zero: Lemma R gives f == 0.)
Also: re-computes a random sample of cached neighbour lists from scratch, and checks the
double-counting identity w(g,h)|Aut h| = w(h,g)|Aut g| on all cached pairs.
Usage: python verify_lazy.py n W sample"""
import sys, time, pickle, random, itertools
from lazy2 import Engine, low_classes, Conflict, Abort

def main():
    n = int(sys.argv[1]); W = int(sys.argv[2]); sample = int(sys.argv[3])
    s = n - 2; t0 = time.time()
    with open(f'lazy2cache_n{n}.pkl', 'rb') as fh: info = pickle.load(fh)
    with open(f'lazy2dec_n{n}_W{W}.pkl', 'rb') as fh: decisions = pickle.load(fh)
    print(f'loaded {len(info)} infos, {len(decisions)} decisions ({time.time()-t0:.0f}s)', flush=True)
    # (a) recompute a random sample of infos
    E0 = Engine(n, s, {})
    keys = random.sample(list(info.keys()), min(sample, len(info)))
    bad = 0
    for k in keys:
        a = E0.get_info(k); b = info[k]
        if a[0] != b[0] or sorted(zip(a[1], a[2], a[3])) != sorted(zip(b[1], b[2], b[3])): bad += 1
    print(f'(a) recomputed {len(keys)} random cached infos: {bad} mismatches ({time.time()-t0:.0f}s)', flush=True)
    # (b) double counting identity on cached pairs
    bad = 0; checked = 0
    for h, (ah, codes, ws, auts) in info.items():
        for g, w, ag in zip(codes, ws, auts):
            Ig = info.get(g)
            if Ig is None: continue
            if Ig[0] != ag: bad += 1
            try:
                j = list(Ig[1]).index(h)
            except ValueError:
                bad += 1; continue
            checked += 1
            if Ig[2][j] * ah != w * ag: bad += 1
    print(f'(b) identity w(g,h)|Aut h| = w(h,g)|Aut g| on {checked} cached pairs: {bad} failures '
          f'({time.time()-t0:.0f}s)', flush=True)
    # (c) replay
    E = Engine(n, s, info)
    r, _ = E.run(0, 0, W, 10 ** 12, True); assert r == 'ok'
    for i, (K, v) in enumerate(decisions):
        if K in E.val:
            assert E.val[K] == v; continue
        r, size = E.run(K, 1 - v, 10 ** 9, 10 ** 12, False)
        assert r == 'conflict', f'decision {i} not justified'
        r, _ = E.run(K, v, W, 10 ** 12, True); assert r == 'ok'
    levels = low_classes(n, n - 2)
    low = [c for L in levels for c in L]
    U = [K for K in low if K not in E.val]
    assert all(E.val[K] == 0 for K in low if K in E.val)
    print(f'(c) all {len(decisions)} probes re-refuted; permanent facts {len(E.trail)}; classes with '
          f'<= n-2 edges: {len(low)}, forced 0: {len(low)-len(U)}, unresolved: {len(U)} '
          f'({time.time()-t0:.0f}s)', flush=True)
    ok = True
    for vals in itertools.product((0, 1), repeat=len(U)):
        if not any(vals): continue
        mark = len(E.trail); E.limit = 10 ** 9; E.budget = 10 ** 12
        try:
            for K, v in zip(U, vals): E.assign(K, v)
            E.propagate(); res = 'NO CONFLICT'; ok = False
        except Conflict:
            res = 'conflict'
        size = len(E.trail) - mark
        E.undo(mark)
        print(f'    case {list(zip([K.bit_count() for K in U], vals))}: {res} (trail {size})', flush=True)
    print(f'new infos computed during replay: {E.newinfo}')
    print(f'VERDICT n={n}: ' + ('every property with f(empty)=0 and s(f) <= n-2 is constant (Lemma R)'
                                if ok else 'NOT verified') + f'  ({time.time()-t0:.0f}s)', flush=True)

if __name__ == '__main__':
    main()
