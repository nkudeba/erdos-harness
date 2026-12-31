"""No-false-refutation test of lazy4 + lookahead.refute (+ the oracle engine) at n = 11, s = 10, where
the star property f*(G) = [some vertex has degree 10] is a genuine solution: f* is 0 below 10 edges,
0 on every graph with an isolated vertex (so the scenario facts and the oracle '>= 2 isolated -> 0'
hold for f*), and its minimal positive graph K_{1,10} is isolated-free.  Therefore refute([K=1]) must
FAIL, and every value the engine derives must agree with f*.
Usage: python soundness_la.py engine(plain|oracle) depth top budget"""
import sys, time
from lazy4 import Engine
from oracle_engine import OEngine, niso_oracle
from lookahead import refute
from canon import canon_aut, decode
from iso_free import levels_upto, has_isolated
from cache4 import load_cache
n = 11; s = 10; m = 10; t0 = time.time()
kind = sys.argv[1]; depth = int(sys.argv[2]); top = int(sys.argv[3]); budget = int(sys.argv[4])
def star(c): return int(any(a.bit_count() == n - 1 for a in decode(n, c)))
info = load_cache(n)
E = Engine(n, s, info) if kind == 'plain' else OEngine(n, s, info, niso_oracle(n, 2, 0))
levels = levels_upto(n, m)
for g in [g for L in levels[:m] for g in L] + [g for g in levels[m] if has_isolated(n, g)]:
    if g in E.val: continue
    r, _ = E.run(g, 0, m, 10 ** 12, True); assert r == 'ok', r
err = sum(1 for c, v in E.val.items() if star(c) != v)
adj = [0] * n
for j in range(1, n): adj[0] |= 1 << j; adj[j] |= 1
K = canon_aut(n, adj)[0]
print(f'{kind}: base permanent {len(E.val)}, errors {err} ({time.time()-t0:.0f}s)', flush=True)
E.deadline = t0 + 520
ok, tree = refute(E, [(K, 1)], depth, {'top': top, 'budget': budget})
print(f'{kind}: refute(K_1,10 = 1) returned {ok} (must be False); errors in permanent values {err} '
      f'({time.time()-t0:.0f}s)', flush=True)
# also: within the K=1 branch every derived value must agree with f*
r, size = E.run(K, 1, 10 ** 9, 10 ** 6, True)
err2 = sum(1 for c, v in E.val.items() if star(c) != v)
print(f'{kind}: K=1 propagation: {r}, trail {size}, disagreements with f*: {err2}', flush=True)
