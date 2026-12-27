#!/usr/bin/env python3
"""Orbit-level weighted local search: a covering design C(v,k,t) that is a union of m full orbits of
s = (c cycles of length p)(f fixed points), for decreasing m.

Usage: orbit_ls.py v k t p c TARGET_BLOCKS SECONDS [SEED] [OUTPREFIX]
At the orbit level this is set cover: elements = t-orbits, sets = full k-orbits (each worth p blocks).
State: m chosen orbits. Move: take an uncovered element (heaviest of a sample), try every orbit covering it as
an entering orbit and every chosen orbit as the leaving one, take the best weighted result (tabu on re-entry).
After each move the weight of every uncovered element goes up by 1. On a cover: write it if m*p < TARGET, drop the
orbit whose removal uncovers the least weight, and go on with m-1.
"""
import sys, time, random
from itertools import combinations


def main():
    v, k, t, p, c = map(int, sys.argv[1:6])
    target = int(sys.argv[6]); secs = float(sys.argv[7])
    seed = int(sys.argv[8]) if len(sys.argv) > 8 else 1
    pre = sys.argv[9] if len(sys.argv) > 9 else "ol"
    rnd = random.Random(seed)
    perm = []
    for j in range(c):
        perm += [j * p + (i + 1) % p for i in range(p)]
    perm += list(range(c * p, v))
    pows = [tuple(range(v))]
    for _ in range(p - 1):
        pows.append(tuple(perm[x] for x in pows[-1]))
    t0 = time.time()
    torb, nt = {}, 0
    for T in combinations(range(v), t):
        if T in torb:
            continue
        for g in pows:
            torb[tuple(sorted(g[x] for x in T))] = nt
        nt += 1
    seen, reps = set(), []
    for B in combinations(range(v), k):
        if B in seen:
            continue
        ims = {tuple(sorted(g[x] for x in B)) for g in pows}
        seen.update(ims)
        if len(ims) == p:
            reps.append(B)
    del seen
    cov = []  # per orbit: list of t-orbit ids
    by_el = [[] for _ in range(nt)]
    for i, B in enumerate(reps):
        ids = sorted({torb[T] for T in combinations(B, t)})
        cov.append(ids)
        for j in ids:
            by_el[j].append(i)
    print(f"v={v} k={k} t={t} group {c}x{p}+{v-c*p}: {nt} t-orbits, {len(reps)} full k-orbits ({time.time()-t0:.1f}s)", flush=True)
    # greedy start
    cnt = [0] * nt
    chosen = []
    unc = set(range(nt))
    while unc:
        best = max(range(len(reps)), key=lambda i: sum(1 for j in cov[i] if j in unc))
        chosen.append(best)
        for j in cov[best]:
            cnt[j] += 1
        unc -= set(cov[best])
    m = len(chosen)
    print(f"greedy {m} orbits = {m*p} blocks", flush=True)
    w = [1] * nt
    inset = [False] * len(reps)
    for i in chosen:
        inset[i] = True
    tabu = {}
    best_found = None

    def write(sol):
        blocks = set()
        for i in sol:
            for g in pows:
                blocks.add(tuple(sorted(g[x] + 1 for x in reps[i])))
        fn = f"{pre}_C_{v}_{k}_{t}_{len(blocks)}.txt"
        with open(fn, "w") as fh:
            for b in sorted(blocks):
                fh.write(" ".join(map(str, b)) + "\n")
        return fn, len(blocks)

    it = 0
    uncl = []  # uncovered list rebuilt lazily
    while time.time() - t0 < secs:
        uncl = [j for j in range(nt) if cnt[j] == 0]
        if not uncl:
            m = len(chosen)
            if m * p < target:
                fn, nb = write(chosen)
                print(f"COVER {m} orbits = {nb} blocks -> {fn} ({time.time()-t0:.0f}s)", flush=True)
            else:
                print(f"cover {m} orbits = {m*p} blocks ({time.time()-t0:.0f}s)", flush=True)
            best_found = m
            # drop the orbit with least unique weight
            def loss(i):
                return sum(w[j] for j in cov[i] if cnt[j] == 1)
            r = min(chosen, key=loss)
            chosen.remove(r); inset[r] = False
            for j in cov[r]:
                cnt[j] -= 1
            uncl = [j for j in range(nt) if cnt[j] == 0]
            continue
        it += 1
        e = max((rnd.choice(uncl) for _ in range(3)), key=lambda j: w[j])
        # leaving loss per chosen orbit
        lossd = {r: sum(w[j] for j in cov[r] if cnt[j] == 1) for r in chosen}
        bestv, bestmv = None, None
        for o in by_el[e]:
            if inset[o] or tabu.get(o, 0) > it:
                continue
            gain_set = [j for j in cov[o] if cnt[j] == 0]
            g = sum(w[j] for j in gain_set)
            gs = set(cov[o])
            for r in chosen:
                # elements lost by removing r but regained by o are not lost
                l = lossd[r]
                if l:
                    l -= sum(w[j] for j in cov[r] if cnt[j] == 1 and j in gs)
                val = g - l
                if bestv is None or val > bestv or (val == bestv and rnd.random() < 0.3):
                    bestv, bestmv = val, (o, r)
        if bestmv is None:
            continue
        o, r = bestmv
        chosen.remove(r); inset[r] = False
        for j in cov[r]:
            cnt[j] -= 1
        chosen.append(o); inset[o] = True
        for j in cov[o]:
            cnt[j] += 1
        tabu[r] = it + 3
        for j in range(nt):
            if cnt[j] == 0:
                w[j] += 1
    print(f"END best cover {best_found} orbits; now {len(chosen)} orbits with {sum(1 for j in range(nt) if cnt[j]==0)} uncovered; iters {it}", flush=True)


if __name__ == "__main__":
    main()
