"""python -I brute_check.py DIR_OF_THIS_FILE : the checker's sweep against direct enumeration of all 2^|E| configurations on small patches (exact)."""
import sys, os, json, random
sys.path.insert(0, sys.argv[1]); import check_cert as C, numpy as np
from fractions import Fraction as F
if not __debug__: raise SystemExit("refused: python -O would switch off the asserts that decide here")
for lat in C.LATTICE: C.check_counts(lat)
print('lattice symmetries, type orbits and edge counts ok:', ' '.join(C.LATTICE))
random.seed(5)
for lat, nm in (('TR', 'TR_0'), ('SU', 'SU_3'), ('EU', 'B1'), ('SS', 'B2'), ('SH', 'B3'), ('HC', 'B4')):
    nb = C.LATTICE[lat][0]
    if nm[0] == 'B':      # a random connected patch: 2 interior vertices and their neighbours, or 1 for SH
        I = [(1, 1)] if lat != 'SH' else [(0, 0)]
        if lat in ('EU', 'SS', 'HC'): I.append(nb(I[0])[0][0])
        T = sorted({u for v in I for u, t in nb(v)}-set(I)); V = set(T) | set(I); E = []; o = 0
        for v in sorted(V):
            for u, t in nb(v):
                if u in V and u > v and (u in I or v in I or random.random() < .6): E.append([v, u, o]); o += 1
        spec = dict(terminals=T, interior=I, edges=E, symmetries=[list(range(len(V)))])
    else: spec = json.load(open(os.path.join(sys.argv[1], 'reg', nm+'.json')))
    P = C.Patch(lat, spec); W = 97; w = [random.randrange(1, W) for _ in P.edges]; dl = [random.randrange(-50, 51) for _ in P.edges]
    Q = C.derivative(P.plan, w, W, dl); got = dict(zip(P.plan.final.tolist(), C.to_int(Q).tolist())); assert C.to_int(C.derivative_numpy(P.plan, w, W, dl)).tolist() == C.to_int(Q).tolist(); E = P.edges; ref = {}
    for m in range(1 << len(E)):
        par = {v: v for v in P.term+P.inter}
        def fd(v):
            while par[v] != v: v = par[v]
            return v
        pr = 1
        for i, (a, b, _) in enumerate(E):
            if m >> i & 1: par[fd(a)] = fd(b); pr *= w[i]
            else: pr *= W-w[i]
        lab = {}; key = 0
        for i, v in enumerate(P.term): key |= lab.setdefault(fd(v), len(lab)) << (4*i)
        # d/dw_i of the product measure at this configuration: +-(product without edge i)
        ref[key] = ref.get(key, 0)+sum(d*(pr//w[i] if m >> i & 1 else -(pr//(W-w[i]))) for i, d in enumerate(dl))
    assert all(ref.get(k, 0) == got.get(k, 0) for k in set(ref) | set(got)); print('  %s %s: %d terminals, %d edges, %d partitions agree exactly' % (lat, nm, P.k, len(E), len(ref)))
