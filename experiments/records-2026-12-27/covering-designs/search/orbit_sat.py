#!/usr/bin/env python3
"""Fewest-orbit covering design C(v,k,t) invariant under s = (c cycles of length p)(f fixed points), by SAT.

Usage: orbit_sat.py v k t p c TARGET_BLOCKS SECONDS_PER_CALL [OUTPREFIX] [descend]
  descend: step the bound down by one from the greedy solution instead of jumping to the target.
  v = c*p + f. Only k-orbits of full size p are used (a restriction, not a loss of correctness).
  Looks for m orbits with m*p < TARGET_BLOCKS, from a greedy start downwards: each m is one SAT call
  (Glucose 4.2 via pysat; CaDiCaL cannot be interrupted there) with an incremental totalizer bound, interrupted after SECONDS_PER_CALL.
Writes OUTPREFIX_C_v_k_t_b.txt for every solution found (points 1..v).
"""
import sys, time, threading
from itertools import combinations
from pysat.card import ITotalizer
from pysat.solvers import Solver


def main():
    v, k, t, p, c = map(int, sys.argv[1:6])
    target = int(sys.argv[6]); secs = float(sys.argv[7])
    pre = sys.argv[8] if len(sys.argv) > 8 else "os"
    f = v - c * p
    assert f >= 0
    perm = []
    for j in range(c):
        perm += [j * p + (i + 1) % p for i in range(p)]
    perm += list(range(c * p, v))
    pows = [tuple(range(v))]
    for _ in range(p - 1):
        pows.append(tuple(perm[x] for x in pows[-1]))
    assert tuple(perm[x] for x in pows[-1]) == pows[0]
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
    covers = [[] for _ in range(nt)]
    for i, B in enumerate(reps):
        for j in {torb[T] for T in combinations(B, t)}:
            covers[j].append(i + 1)
    if any(not cl for cl in covers):
        print("some t-orbit has no full k-orbit covering it; infeasible for this group")
        return
    print(f"v={v} k={k} t={t} group {c}x{p}+{f}: {nt} t-orbits, {len(reps)} full k-orbits, setup {time.time()-t0:.1f}s", flush=True)
    # greedy start
    unc = set(range(nt)); orb_t = [set() for _ in reps]
    for j, cl in enumerate(covers):
        for l in cl:
            orb_t[l - 1].add(j)
    chosen = []
    while unc:
        best = max(range(len(reps)), key=lambda i: len(orb_t[i] & unc))
        chosen.append(best); unc -= orb_t[best]
    m = len(chosen)
    print(f"greedy: {m} orbits = {m*p} blocks", flush=True)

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

    if m * p < target:
        print("greedy beats target:", write(chosen), flush=True)
    lits = list(range(1, len(reps) + 1))
    descend = len(sys.argv) > 9 and sys.argv[9] == "descend"
    ub = m if descend else min(m, (target - 1) // p + 1)  # first bound: m-1 (descend) or (target-1)//p
    tot = ITotalizer(lits=lits, ubound=ub, top_id=len(reps))
    s = Solver(name="g42", bootstrap_with=covers)
    s.append_formula(tot.cnf.clauses)
    bound = m - 1 if descend else min(m - 1, (target - 1) // p)
    while bound >= 1:
        assum = [-tot.rhs[bound]]
        timer = threading.Timer(secs, lambda: s.interrupt())
        timer.start()
        r = s.solve_limited(assumptions=assum, expect_interrupt=True)
        timer.cancel(); s.clear_interrupt()
        if r is True:
            model = s.get_model()
            sol = [l - 1 for l in model if 0 < l <= len(reps)]
            fn, nb = write(sol) if len(sol) * p < target or not descend else ("(not written)", len(sol) * p)
            print(f"SAT  m<={bound}: {len(sol)} orbits, {nb} blocks -> {fn}  ({time.time()-t0:.0f}s)", flush=True)
            bound = len(sol) - 1
        elif r is False:
            print(f"UNSAT m<={bound}: no {c}x{p}+{f}-invariant cover with <= {bound} full orbits ({time.time()-t0:.0f}s)", flush=True)
            break
        else:
            print(f"TIMEOUT m<={bound} after {secs}s ({time.time()-t0:.0f}s)", flush=True)
            break
    s.delete()


if __name__ == "__main__":
    main()
