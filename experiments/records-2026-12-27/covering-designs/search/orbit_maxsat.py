#!/usr/bin/env python3
"""Smallest covering design C(v,k,t) invariant under a cyclic permutation group, by MaxSAT (RC2).

Usage: orbit_maxsat.py v k t CYCLES [OUTPREFIX]
  CYCLES: cycle type of the generator s, e.g. 17 or 16,1 or 8,8,1 (points numbered cycle by cycle).
A design invariant under <s> is a union of orbits of k-sets. Orbit O covers the t-orbits of the t-subsets of
its representative (an image g(B) covers T iff B covers g^-1(T)). Hard clauses: every t-orbit is covered by a
chosen k-orbit. Soft clauses: not x_O with weight |O|. RC2 returns a minimum-weight solution, i.e. the fewest
blocks among <s>-invariant coverings. Writes OUTPREFIX_C_v_k_t_b.txt (points 1..v).
"""
import sys, time
from itertools import combinations
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2Stratified


def main():
    v, k, t = map(int, sys.argv[1:4])
    cyc = [int(x) for x in sys.argv[4].split(",")]
    pre = sys.argv[5] if len(sys.argv) > 5 else "om"
    assert sum(cyc) == v
    perm = []
    p0 = 0
    for c in cyc:
        perm += [p0 + (i + 1) % c for i in range(c)]
        p0 += c
    # powers of s as tuples
    pows = [tuple(range(v))]
    while True:
        nxt = tuple(perm[x] for x in pows[-1])
        if nxt == pows[0]:
            break
        pows.append(nxt)
    N = len(pows)
    t0 = time.time()

    def mask(s):
        m = 0
        for x in s:
            m |= 1 << x
        return m

    def images(s):
        return [tuple(sorted(g[x] for x in s)) for g in pows]

    # t-orbits
    torb = {}
    nt = 0
    for T in combinations(range(v), t):
        if T in torb:
            continue
        for im in images(T):
            torb[im] = nt
        nt += 1
    # k-orbits: representative and size
    seen = set()
    korbs = []  # (rep, size)
    for B in combinations(range(v), k):
        if B in seen:
            continue
        ims = set(images(B))
        seen.update(ims)
        korbs.append((B, len(ims)))
    del seen
    print(f"group order {N}; {nt} t-orbits; {len(korbs)} k-orbits; setup {time.time()-t0:.1f}s", flush=True)
    covers = [[] for _ in range(nt)]
    for i, (B, sz) in enumerate(korbs):
        for j in {torb[T] for T in combinations(B, t)}:
            covers[j].append(i + 1)
    w = WCNF()
    for j in range(nt):
        w.append(covers[j])
    for i, (B, sz) in enumerate(korbs):
        w.append([-(i + 1)], weight=sz)
    print(f"clauses built {time.time()-t0:.1f}s; min literals per t-orbit {min(len(c) for c in covers)}", flush=True)
    with RC2Stratified(w, solver="g4") as rc2:
        model = rc2.compute()
        cost = rc2.cost
    chosen = [korbs[l - 1] for l in model if l > 0]
    blocks = set()
    for B, sz in chosen:
        blocks.update(images(B))
    print(f"RESULT v={v} k={k} t={t} cycles={sys.argv[4]} min_blocks={cost} orbits={len(chosen)} distinct={len(blocks)} time={time.time()-t0:.1f}s", flush=True)
    fn = f"{pre}_C_{v}_{k}_{t}_{len(blocks)}.txt"
    with open(fn, "w") as f:
        for b in sorted(blocks):
            f.write(" ".join(str(x + 1) for x in b) + "\n")
    print("wrote", fn)


if __name__ == "__main__":
    main()
