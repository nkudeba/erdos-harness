"""For the saved extremal solutions f on n vertices (s(f)=n-1), compute the restriction
f0(H) = f(H + isolated vertex) on n-1 vertices and its sensitivity."""
import numpy as np, sys
from canon import canon, decode, pair_list
for n in range(5, 9):
    d = np.load(f'data_n{n}.npz'); codes = [int(c) for c in d['codes']]; idx = {c:i for i,c in enumerate(codes)}
    f = np.load(f'solution_n{n}_s{n-1}.npy')
    d1 = np.load(f'data_n{n-1}.npz'); codes1 = [int(c) for c in d1['codes']]; idx1 = {c:i for i,c in enumerate(codes1)}
    def lift(adj):  # n-1 vertex adj -> n vertex with isolated vertex n-1
        return adj + [0]
    f0 = []
    for c in codes1:
        f0.append(int(f[idx[canon(n, lift(decode(n-1, c)))]]))
    P = pair_list(n-1); smax = 0
    for i, c in enumerate(codes1):
        adj = decode(n-1, c); cnt = 0
        for (a,b) in P:
            adj[a] ^= 1<<b; adj[b] ^= 1<<a
            if f0[idx1[canon(n-1, adj)]] != f0[i]: cnt += 1
            adj[a] ^= 1<<b; adj[b] ^= 1<<a
        smax = max(smax, cnt)
    print(f'n={n}: s(f)={n-1}; f0 nonconstant={len(set(f0))>1}; s(f0)={smax}')
