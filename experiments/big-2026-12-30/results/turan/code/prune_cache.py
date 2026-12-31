"""Prune cache4_n{n}.pkl to the infos of the permanent classes of a seq.py decision file (replay)."""
import sys, pickle, time
from lazy4 import Engine
from cache4 import load_cache, save_cache
from memutil import mem
n = int(sys.argv[1]); W = int(sys.argv[2]); t0 = time.time()
info = load_cache(n); before = len(info)
dec = pickle.load(open(f'seq_dec_n{n}_W{W}.pkl', 'rb'))
E = Engine(n, n - 2, info)
r, _ = E.run(0, 0, W, 10 ** 12, True); assert r == 'ok'
for d in dec:
    if d[0] in E.val: assert E.val[d[0]] == d[1]; continue
    r, _ = E.run(d[0], d[1], W, 10 ** 12, True); assert r == 'ok'
keep = set(E.trail)
for k in [k for k in info if k not in keep]: del info[k]
save_cache(n, info)
print(f'pruned {before} -> {len(info)} infos; permanent {len(E.trail)}; mem {mem()}; {time.time()-t0:.0f}s')
