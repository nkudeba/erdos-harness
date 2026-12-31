"""Checks for the neighbour-list caches used by iso_free.py (lazy3 engine), n = 11..16.
 (a) canonical-form invariance: canon_aut of random relabellings of random graphs (all levels) agree;
 (b) sample of cached infos recomputed from a randomly relabelled copy of the graph (codes, weights, auts);
 (c) double-counting identity w(g,h)|Aut h| = w(h,g)|Aut g| on every cached pair with both ends cached;
 (d) |Aut(empty)| = n! and sum of weights = C(n,2) for every cached info.
Usage: python verify_iso.py n [samples]"""
import sys, random, pickle, math, time
from canon import canon_aut, decode, pair_list
n = int(sys.argv[1]); S = int(sys.argv[2]) if len(sys.argv) > 2 else 300
t0 = time.time(); P = pair_list(n); N = len(P)
def relabel(adj, perm):
    new = [0] * n
    for i in range(n):
        a = adj[i]
        while a:
            j = (a & -a).bit_length() - 1; a &= a - 1
            new[perm[i]] |= 1 << perm[j]
    return new
bad = 0
# (a)
for t in range(S):
    p = random.random() ** 2; adj = [0] * n
    for (i, j) in P:
        if random.random() < p: adj[i] |= 1 << j; adj[j] |= 1 << i
    c = canon_aut(n, adj)
    perm = list(range(n)); random.shuffle(perm)
    if canon_aut(n, relabel(adj, perm)) != c: bad += 1
print(f'n={n} (a) relabelling invariance: {S} graphs, failures {bad}', flush=True)
info = pickle.load(open(f'isocache_n{n}.pkl', 'rb'))
keys = list(info.keys())
# (b)
b2 = 0
for code in random.sample(keys, min(S, len(keys))):
    aut, codes, ws, auts = info[code]
    perm = list(range(n)); random.shuffle(perm)
    adj = relabel(decode(n, code), perm)
    d = {}
    for (i, j) in P:
        adj[i] ^= 1 << j; adj[j] ^= 1 << i
        c, a = canon_aut(n, adj)
        adj[i] ^= 1 << j; adj[j] ^= 1 << i
        e = d.setdefault(c, [0, a]); e[0] += 1
        if e[1] != a: b2 += 1
    me = canon_aut(n, adj)
    if me != (code, aut): b2 += 1
    if d != {c: [w, a] for c, w, a in zip(codes, ws, auts)}: b2 += 1
print(f'n={n} (b) recomputed infos: {min(S, len(keys))}, failures {b2}', flush=True)
# (c), (d)
pairs = 0; b3 = 0; b4 = 0
if info[0][0] != math.factorial(n): b4 += 1
for g, (ag, codes, ws, auts) in info.items():
    if sum(ws) != N: b4 += 1
    for h, w, ah in zip(codes, ws, auts):
        I = info.get(h)
        if I is None: continue
        if I[0] != ah: b3 += 1
        try:
            k = I[1].index(g)
        except ValueError:
            b3 += 1; continue
        pairs += 1
        if w * I[0] != I[2][k] * ag: b3 += 1
print(f'n={n} (c) double counting on {pairs} pairs ({len(info)} infos): failures {b3}; (d) failures {b4}', flush=True)
print(f'n={n} VERDICT: ' + ('all checks passed' if bad + b2 + b3 + b4 == 0 else 'FAILURES') + f' ({time.time()-t0:.0f}s)')
