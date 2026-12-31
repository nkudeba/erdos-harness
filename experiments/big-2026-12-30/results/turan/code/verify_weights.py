"""Independent recomputation of the neighbour weights w(G,H) for every class G by toggling
every pair of the canonical representative (both additions and deletions) and canonising.
Compares with the weights used by the solver (load() in solve.py, which derives deletions
from additions via the complement map).  Usage: python verify_weights.py n workers"""
import sys, time, hashlib
import numpy as np
from multiprocessing import Pool
from canon import canon, decode, pair_list

def init(n_, codes_):
    global n, idx, codes
    n = n_; codes = codes_
    idx = {c: i for i, c in enumerate(codes)}

def work(rng):
    a, b = rng
    P = pair_list(n)
    out = []
    for g in range(a, b):
        adj = decode(n, codes[g])
        cnt = {}
        for (i, j) in P:
            adj[i] ^= 1 << j; adj[j] ^= 1 << i
            h = idx[canon(n, adj)]
            adj[i] ^= 1 << j; adj[j] ^= 1 << i
            cnt[h] = cnt.get(h, 0) + 1
        out.append(hashlib.md5(repr(sorted(cnt.items())).encode()).hexdigest())
    return a, out

if __name__ == '__main__':
    n0 = int(sys.argv[1]); W = int(sys.argv[2])
    t0 = time.time()
    d = np.load(f'data_n{n0}.npz')
    codes0 = [int(c) for c in d['codes']]
    C = len(codes0)
    step = 2000
    rngs = [(a, min(C, a + step)) for a in range(0, C, step)]
    rec = [None] * C
    with Pool(W, initializer=init, initargs=(n0, codes0)) as pool:
        for a, out in pool.imap_unordered(work, rngs):
            rec[a:a + len(out)] = out
    print('recomputed', C, 'classes in', round(time.time() - t0), 's', flush=True)
    from solve import load
    m, comp, nb = load(n0)
    bad = 0
    for g in range(C):
        h = hashlib.md5(repr(sorted((int(a), int(b)) for a, b in nb[g].items())).encode()).hexdigest()
        if h != rec[g]: bad += 1
    print(f'n={n0}: classes whose weights differ: {bad}', round(time.time() - t0), 's')
