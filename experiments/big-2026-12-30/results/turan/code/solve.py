"""Decide: is there a non-constant graph property f on n vertices with s(f) <= n-2 ?

Variables x_G (one per isomorphism class).  Weight w(G,H) = #{pairs e : G xor e ~ H}.
Constraint C_G : sum_H w(G,H) [x_H != x_G] <= n-2.
Stage 1: union-find closure of the forced equalities: if the neighbours of G lying in one
         current block K (K != block(G)) carry total weight >= n-1, then K = block(G).
Stage 2: (if more than one block) failed-literal probing + DPLL on the blocks.
Usage: python solve.py n [s]      (s = sensitivity bound to test, default n-2)
"""
import sys, time
import numpy as np

def load(n):
    d = np.load(f'data_n{n}.npz')
    m = d['m']; src = d['src']; dst = d['dst']; mult = d['mult']; comp = d['comp']
    C = len(m)
    nb = [dict() for _ in range(C)]
    for a, b, k in zip(src.tolist(), dst.tolist(), mult.tolist()):
        nb[a][b] = nb[a].get(b, 0) + k                # additions
    # deletions: mult_del(G,H) = mult_add(comp G, comp H)
    for a, b, k in zip(src.tolist(), dst.tolist(), mult.tolist()):
        g, h = comp[a], comp[b]                         # comp b -> comp a is a deletion
        nb[g][h] = nb[g].get(h, 0) + k
    return m, comp, nb

class UF:
    def __init__(s, n): s.p = list(range(n))
    def f(s, x):
        p = s.p
        while p[x] != x:
            p[x] = p[p[x]]; x = p[x]
        return x
    def u(s, a, b):
        a, b = s.f(a), s.f(b)
        if a == b: return False
        s.p[a] = b; return True

def closure(C, nb, thr):
    uf = UF(C)
    changed = True; rounds = 0
    while changed:
        changed = False; rounds += 1
        for g in range(C):
            rg = uf.f(g)
            agg = {}
            for h, w in nb[g].items():
                rh = uf.f(h)
                if rh != rg:
                    agg[rh] = agg.get(rh, 0) + w
            for rh, w in agg.items():
                if w >= thr:
                    if uf.u(rh, rg): changed = True
                    rg = uf.f(g)
    return uf, rounds

def main():
    n = int(sys.argv[1]); s = int(sys.argv[2]) if len(sys.argv) > 2 else n - 2
    t0 = time.time()
    m, comp, nb = load(n)
    C = len(m); N = n * (n - 1) // 2
    assert all(sum(d.values()) == N for d in nb), 'weights do not sum to N'
    print(f'n={n} classes={C} load {time.time()-t0:.1f}s; testing s <= {s}')
    uf, rounds = closure(C, nb, s + 1)
    blocks = {}
    for g in range(C):
        blocks.setdefault(uf.f(g), []).append(g)
    print(f'closure rounds={rounds}, blocks={len(blocks)}, time {time.time()-t0:.1f}s')
    sizes = sorted((len(v) for v in blocks.values()), reverse=True)
    print('block sizes (top 20):', sizes[:20])
    return uf, blocks, nb, m, comp

if __name__ == '__main__':
    main()
