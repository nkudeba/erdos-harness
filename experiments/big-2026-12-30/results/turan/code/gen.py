"""Enumerate isomorphism classes of graphs on n vertices level by level (edge count)
and record the edge-addition neighbour multiplicities

    addmult[g][h] = #{ non-edges e of G : G + e  is isomorphic to H }.

Also records the complement map.  Output: data_n{n}.npz with
  codes (object array of canonical ints), m (edge counts),
  src, dst, mult (edge-addition multigraph), comp (complement index).
Usage: python gen.py n [workers]
"""
import sys, time
import numpy as np
from multiprocessing import Pool
from canon import canon, decode, complement, pair_list

def expand(args):
    n, codes = args
    out = []
    P = pair_list(n)
    for c in codes:
        adj = decode(n, c)
        cnt = {}
        for (i, j) in P:
            if not (adj[i] >> j) & 1:
                adj[i] |= 1 << j; adj[j] |= 1 << i
                h = canon(n, adj)
                adj[i] ^= 1 << j; adj[j] ^= 1 << i
                cnt[h] = cnt.get(h, 0) + 1
        out.append((c, cnt))
    return out

def compl(args):
    n, codes = args
    return [canon(n, complement(n, decode(n, c))) for c in codes]

def chunks(lst, k):
    s = max(1, (len(lst) + k - 1) // k)
    return [lst[i:i + s] for i in range(0, len(lst), s)]

def main():
    n = int(sys.argv[1])
    W = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    N = n * (n - 1) // 2
    t0 = time.time()
    levels = [[0]]  # canonical code of empty graph is 0
    edges = []  # (c, h, mult)
    pool = Pool(W) if W > 1 else None
    for m in range(N):
        cur = levels[m]
        jobs = [(n, ch) for ch in chunks(cur, W * 8)]
        res = pool.map(expand, jobs) if pool else list(map(expand, jobs))
        nxt = set()
        for r in res:
            for c, cnt in r:
                for h, k in cnt.items():
                    edges.append((c, h, k))
                    nxt.add(h)
        levels.append(sorted(nxt))
        print(f'm={m+1} classes={len(levels[-1])} t={time.time()-t0:.0f}s', flush=True)
    codes = [c for L in levels for c in L]
    ms = [m for m, L in enumerate(levels) for c in L]
    idx = {c: i for i, c in enumerate(codes)}
    print('total classes', len(codes), flush=True)
    jobs = [(n, ch) for ch in chunks(codes, W * 8)]
    res = pool.map(compl, jobs) if pool else list(map(compl, jobs))
    comp = [idx[h] for r in res for h in r]
    src = np.array([idx[c] for c, h, k in edges], dtype=np.int64)
    dst = np.array([idx[h] for c, h, k in edges], dtype=np.int64)
    mult = np.array([k for c, h, k in edges], dtype=np.int64)
    np.savez(f'data_n{n}.npz', codes=np.array([str(c) for c in codes]), m=np.array(ms),
             src=src, dst=dst, mult=mult, comp=np.array(comp))
    print('done', time.time() - t0, flush=True)

if __name__ == '__main__':
    main()
