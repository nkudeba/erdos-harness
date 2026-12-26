#!/usr/bin/env python3
"""invariants.py q file... : projective invariants of arcs in PG(2,q), q prime: secant distribution and the multiset of
point types (for each arc point, the sorted sizes of the q+1 lines through it). Different invariants => inequivalent."""
import sys, itertools, collections, hashlib
q = int(sys.argv[1])
def norm(v):
    for c in v:
        if c % q:
            i = pow(c, -1, q); return tuple(x * i % q for x in v)
lines = sorted({norm(v) for v in itertools.product(range(q), repeat=3) if any(v)})
for fn in sys.argv[2:]:
    P = [norm(tuple(int(t) for t in l.split())) for l in open(fn) if l.strip() and not l.startswith("#")]
    S = set(P)
    on = {L: [p for p in P if (L[0]*p[0] + L[1]*p[1] + L[2]*p[2]) % q == 0] for L in lines}
    cnt = {L: len(v) for L, v in on.items()}
    dist = dict(sorted(collections.Counter(cnt.values()).items()))
    types = collections.Counter()
    for p in P:
        types[tuple(sorted(cnt[L] for L in lines if (L[0]*p[0] + L[1]*p[1] + L[2]*p[2]) % q == 0))] += 1
    h = hashlib.sha1(repr((sorted(dist.items()), sorted(types.items()))).encode()).hexdigest()[:10]
    print("%s n=%d inv=%s ntypes=%d dist=%s" % (fn, len(P), h, len(types), dist))
