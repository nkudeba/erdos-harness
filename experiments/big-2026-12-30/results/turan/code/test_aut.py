import itertools, math, random
import numpy as np
from canon import canon, canon_aut, decode, pair_list
from test_canon import adj_from_bits
def brute_aut(n, adj):
    c = 0
    for p in itertools.permutations(range(n)):
        if all(((adj[v] >> w) & 1) == ((adj[p[v]] >> p[w]) & 1) for v in range(n) for w in range(v+1, n)):
            c += 1
    return c
for n in range(1, 7):
    N = n*(n-1)//2; bad = 0
    for bits in range(1 << N):
        if n == 6 and bits % 7: continue
        adj = adj_from_bits(n, bits)
        c, a = canon_aut(n, adj)
        if c != canon(n, adj) or a != brute_aut(n, adj): bad += 1
    print('n', n, 'aut mismatches', bad)
for n in range(3, 10):
    codes = [int(c) for c in np.load(f'data_n{n}.npz')['codes']]
    tot = 0
    for c in codes:
        cc, a = canon_aut(n, decode(n, c)); assert cc == c
        tot += math.factorial(n) // a
    print('n', n, 'sum n!/|Aut| == 2^N:', tot == 2**(n*(n-1)//2))
