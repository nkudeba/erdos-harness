"""End-to-end no-false-conflict test of the iso_free.py pipeline (lazy3 engine, n >= 11) on an
instance that HAS a solution: the star property f*(G) = [some vertex has degree n-1], s(f*) = n-1.
f* is 0 on every graph with an isolated vertex and its minimum positive graph K_{1,n-1}
(m = n-1 edges) is isolated-free.  So in scenario m = n-1 with s = n-1, the base facts are true for f*,
the base propagation and the probe K_{1,n-1} = 1 must not conflict, and every derived value must
agree with f*.  Usage: python soundness_iso.py n WEXTRA"""
import sys, time
from lazy3 import Engine
from canon import canon_aut, decode
from iso_free import levels_upto, has_isolated
n = int(sys.argv[1]); WEXTRA = int(sys.argv[2]); s = n - 1; m = n - 1; t0 = time.time()
def star(code): return int(any(a.bit_count() == n - 1 for a in decode(n, code)))
levels = levels_upto(n, m)
E = Engine(n, s, {}); E.deadline = 1e18
known0 = [g for L in levels[:m] for g in L] + [g for g in levels[m] if has_isolated(n, g)]
cand = [g for g in levels[m] if not has_isolated(n, g)]
W = m + WEXTRA; errors = 0
for g in known0:
    assert star(g) == 0
    if g in E.val:
        if E.val[g] != 0: errors += 1
        continue
    r, _ = E.run(g, 0, W, 10 ** 12, True)
    if r != 'ok': errors += 1; print('  base result', r)
errors += sum(1 for c, v in E.val.items() if star(c) != v)
print(f'n={n}: base {len(known0)} zeros, derived {len(E.val)}, errors so far {errors} ({time.time()-t0:.0f}s)', flush=True)
adj = [0] * n
for j in range(1, n): adj[0] |= 1 << j; adj[j] |= 1
K = canon_aut(n, adj)[0]; assert K in cand
if K in E.val:
    print('  K already assigned', E.val[K]); errors += (E.val[K] != 1)
else:
    # probe with keep=True so that the derived values can be inspected afterwards
    r, size = E.run(K, 1, 10 ** 9, 300000, True)
    print(f'  probe K_(1,{n-1}) = 1: {r} (trail {size})')
    if r == 'conflict': errors += 1; print('  FALSE CONFLICT')
errors += sum(1 for c, v in E.val.items() if star(c) != v)
print(f'n={n}: derived values checked {len(E.val)}, errors {errors} ({time.time()-t0:.0f}s)', flush=True)
