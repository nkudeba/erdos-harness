"""Independent check of a solution f (one bit per class): recompute s(f,G) for every class
by toggling every pair in the canonical representative and canonising (does not use the
stored neighbour data).  Usage: python verify_solution.py n s"""
import sys
import numpy as np
from canon import canon, decode, pair_list

n = int(sys.argv[1]); s = int(sys.argv[2])
d = np.load(f'data_n{n}.npz')
codes = [int(c) for c in d['codes']]
idx = {c: i for i, c in enumerate(codes)}
f = np.load(f'solution_n{n}_s{s}.npy')
P = pair_list(n)
smax = 0; arg = None
for i, c in enumerate(codes):
    adj = decode(n, c)
    cnt = 0
    for (a, b) in P:
        adj[a] ^= 1 << b; adj[b] ^= 1 << a
        h = idx[canon(n, adj)]
        adj[a] ^= 1 << b; adj[b] ^= 1 << a
        if f[h] != f[i]: cnt += 1
    if cnt > smax: smax, arg = cnt, i
print(f'n={n}: f non-constant: {len(set(f.tolist()))==2}, #positive classes={int(f.sum())}, '
      f'max sensitivity={smax} at class with {sum(x.bit_count() for x in decode(n,codes[arg]))//2} edges; '
      f'claimed bound {s}: {"OK" if smax<=s else "VIOLATED"}')
