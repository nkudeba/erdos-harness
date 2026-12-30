import pickle, itertools, sys
from collections import defaultdict
A = pickle.load(open(sys.argv[1], 'rb'))
opts = defaultdict(lambda: [0])
for (q, a) in A: opts[q].append(a)
qs = sorted(opts)
def vec(q, a): return A[(q, a)] if a else {}
found = 0; total = 0
for choice in itertools.product(*[[(x, y) for x in opts[q] for y in opts[q] if x == y == 0 or x != y] for q in qs]):
    if all(x == y for x, y in choice): continue
    total += 1
    D = defaultdict(int)
    for q, (x, y) in zip(qs, choice):
        for l, e in vec(q, x).items(): D[l] += e
        for l, e in vec(q, y).items(): D[l] -= e
    if all(v == 0 for v in D.values()):
        found += 1; print('COLLISION', list(zip(qs, choice)))
print('checked', total, 'found', found)
