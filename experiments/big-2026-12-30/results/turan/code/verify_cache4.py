"""Checks of a lazy4 cache (cache4_n{n}.pkl): (a) random cached infos recomputed from randomly
relabelled copies; (b) on every pair with both ends cached, the stored reverse weight rv(g->h) equals
the forward weight fw(h->g) stored at h; (c) forward weights sum to C(n,2).
Usage: python verify_cache4.py n samples"""
import sys, random, time
from cache4 import load_cache
from lazy4 import compute_info
from canon import canon_aut, decode, pair_list
n = int(sys.argv[1]); S = int(sys.argv[2]); t0 = time.time(); N = n * (n - 1) // 2
info = load_cache(n)
def relabel(adj, perm):
    new = [0] * n
    for i in range(n):
        a = adj[i]
        while a:
            j = (a & -a).bit_length() - 1; a &= a - 1
            new[perm[i]] |= 1 << perm[j]
    return new
bad_a = 0
compute_info(0, n)
for code in random.sample(list(info), min(S, len(info))):
    perm = list(range(n)); random.shuffle(perm)
    c2, aut = canon_aut(n, relabel(decode(n, code), perm))
    if c2 != code: bad_a += 1; continue
    _, a, b, c = compute_info(code)
    st = info[code]
    if dict(zip(a, zip(b, c))) != dict(zip(st[0], zip(st[1], st[2]))): bad_a += 1
pairs = bad_b = bad_c = 0
for g, (codes, fw, rv) in info.items():
    if sum(fw) != N: bad_c += 1
    for h, r in zip(codes, rv):
        I = info.get(h)
        if I is None: continue
        try: k = list(I[0]).index(g)
        except ValueError: bad_b += 1; continue
        pairs += 1
        if I[1][k] != r: bad_b += 1
print(f'n={n}: {len(info)} infos; (a) {min(S, len(info))} recomputed, failures {bad_a}; '
      f'(b) {pairs} pairs, failures {bad_b}; (c) failures {bad_c} ({time.time()-t0:.0f}s)')
