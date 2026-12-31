"""Soundness test of the lazy engine (lazy2.Engine): run it with bound s = n-1, where
non-constant solutions exist.  Every fact it derives from f(empty)=0 (permanent facts and
refuted probes) must agree with EVERY solution having f(empty)=0, e.g.
  * the star property  f(G) = [G has a vertex of degree n-1],
  * for n <= 8 the solution found by dpll.py (solution_n{n}_s{n-1}.npy, verified independently).
Usage: python soundness_test.py n W"""
import sys, time
import numpy as np
from lazy2 import Engine, low_classes
from canon import decode

n = int(sys.argv[1]); W = int(sys.argv[2]); s = n - 1
E = Engine(n, s, {})
sols = []
def star(code):
    return int(any(a.bit_count() == n - 1 for a in decode(n, code)))
sols.append(('star', star))
try:
    d = np.load(f'data_n{n}.npz'); f = np.load(f'solution_n{n}_s{s}.npy')
    idx = {int(c): i for i, c in enumerate(d['codes'])}
    sols.append(('dpll-solution', lambda code: int(f[idx[code]])))
except FileNotFoundError:
    pass
r, _ = E.run(0, 0, W, 10 ** 12, True); assert r == 'ok'
levels = low_classes(n, n - 1)
low = [c for L in levels for c in L]
refuted = 0; changed = True
while changed:
    changed = False
    for K in low:
        if K in E.val: continue
        for v in (1, 0):
            res, size = E.run(K, v, 10 ** 9, 200000, False)
            if res == 'conflict':
                # every solution must have K = 1-v
                for name, sol in sols:
                    assert sol(K) == 1 - v, f'UNSOUND: probe refuted a value taken by {name}'
                r2, _ = E.run(K, 1 - v, W, 10 ** 12, True); assert r2 == 'ok'
                refuted += 1; changed = True
                break
bad = 0
for code, v in E.val.items():
    for name, sol in sols:
        if sol(code) != v: bad += 1
starcode = max(E.val, key=lambda c: 0) if False else None
print(f'n={n} s={s}: refuted probes {refuted}, permanent facts {len(E.val)}, disagreements with '
      f'known solutions {bad} (solutions checked: {[nm for nm,_ in sols]}); '
      f'unresolved low classes: {[(K.bit_count()) for K in low if K not in E.val]}')
