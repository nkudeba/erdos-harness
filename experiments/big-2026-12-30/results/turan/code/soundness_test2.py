"""No-false-conflict test for lazy2.Engine.  Take a known solution f* (a property with
s(f*) <= s), assign f* on random classes, propagate (no level limit, budget B), and check:
no conflict, and every derived value equals f*.  Solutions used:
  star:  [some vertex has degree n-1]              (s = n-1)
  dpll:  the independently verified solution for n<=8 (s = n-1)
  maxdeg_k: [max degree >= k] with s = its exact sensitivity (computed from full data, n<=9)
Usage: python soundness_test2.py n trials"""
import sys, random
import numpy as np
from lazy2 import Engine
from canon import canon_aut, decode, pair_list

n = int(sys.argv[1]); trials = int(sys.argv[2])
P = pair_list(n)
def randclass():
    p = random.random()
    adj = [0] * n
    for (i, j) in P:
        if random.random() < p:
            adj[i] |= 1 << j; adj[j] |= 1 << i
    return canon_aut(n, adj)[0]
tests = []
def star(code): return int(any(a.bit_count() == n - 1 for a in decode(n, code)))
tests.append(('star', star, n - 1))
try:
    d = np.load(f'data_n{n}.npz')
    idx = {int(c): i for i, c in enumerate(d['codes'])}
    try:
        f = np.load(f'solution_n{n}_s{n-1}.npy')
        tests.append(('dpll', lambda c: int(f[idx[c]]), n - 1))
    except FileNotFoundError:
        pass
    # exact sensitivity of [maxdeg >= k] from the full neighbour data
    from solve import load
    m, comp, nb = load(n)
    codes = [int(c) for c in d['codes']]
    for k in range(2, n):
        vals = [int(max(a.bit_count() for a in decode(n, c)) >= k) for c in codes]
        sk = max(sum(w for h, w in nb[g].items() if vals[h] != vals[g]) for g in range(len(codes)))
        vk = dict(zip(codes, vals))
        tests.append((f'maxdeg>={k}', (lambda vk: (lambda c: vk[c]))(vk), sk))
except FileNotFoundError:
    pass
info = {}
for name, sol, s in tests:
    bad = 0; derived = 0
    for t in range(trials):
        E = Engine(n, s, info)
        E.limit = 10 ** 9; E.budget = 20000
        try:
            for _ in range(random.randint(1, 6)):
                c = randclass(); E.assign(c, sol(c))
            E.assign(0, sol(0))
            E.propagate()
        except Exception as ex:
            if type(ex).__name__ == 'Conflict':
                bad += 1; print('  FALSE CONFLICT', name)
            # Abort just ends the trial
        for c, v in E.val.items():
            derived += 1
            if sol(c) != v: bad += 1
    print(f'n={n} {name} (s={s}): trials {trials}, derived values checked {derived}, errors {bad}', flush=True)
