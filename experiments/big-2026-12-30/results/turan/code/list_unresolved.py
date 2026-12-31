"""Replay seq.py decisions (n, W) and list the classes with <= n-2 edges not forced to 0."""
import sys, pickle, collections
from lazy4 import Engine
from lazy2 import low_classes
from cache4 import load_cache
from describe import describe
n = int(sys.argv[1]); W = int(sys.argv[2])
info = load_cache(n)
dec = pickle.load(open(f'seq_dec_n{n}_W{W}.pkl', 'rb'))
E = Engine(n, n - 2, info)
assert E.run(0, 0, W, 10 ** 12, True)[0] == 'ok'
for d in dec:
    if d[0] in E.val: assert E.val[d[0]] == d[1]; continue
    assert E.run(d[0], d[1], W, 10 ** 12, True)[0] == 'ok'
low = [c for L in low_classes(n, n - 2) for c in L]
un = [c for c in low if E.val.get(c) != 0]
cnt = collections.Counter(c.bit_count() for c in un)
print(f'n={n}: {len(dec)} decisions, permanent {len(E.trail)}; unresolved {len(un)} of {len(low)}; by level {sorted(cnt.items())}')
for c in un:
    print(c.bit_count(), c, describe(n, c))
