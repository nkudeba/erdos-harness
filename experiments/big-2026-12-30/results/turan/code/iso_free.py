"""Hypothesis H(n,c): no graph property f on n vertices with f(empty)=0 and s(f) <= c-1 has all
of its minimum-edge positive graphs free of isolated vertices.

Scenario m (m = minimum number of edges of a positive graph, ceil(n/2) <= m <= c-1):
  known: every class with < m edges is 0, every m-edge class having an isolated vertex is 0.
  For each isolated-free m-edge class K: probe K = 1 (propagate, no level limit); a conflict
  proves K = 0 in the scenario, which is then added.  If every K is refuted, scenario m is
  impossible.  If all scenarios are impossible, H(n,c) holds.
Combined with sigma(n0) >= c this gives sigma(n) >= c for all n >= n0 (restriction to graphs with
an isolated vertex), see ANSWER.md.
Usage: python iso_free.py n c maxseconds [budget]"""
import sys, time, pickle, os, math
from lazy3 import Engine, Conflict, Abort
from canon import canon_aut, decode, pair_list

def levels_upto(n, L):
    levels = [[0]]
    P = pair_list(n)
    for m in range(L):
        nxt = set()
        for c in levels[-1]:
            adj = decode(n, c)
            for (i, j) in P:
                if not (adj[i] >> j) & 1:
                    adj[i] |= 1 << j; adj[j] |= 1 << i
                    nxt.add(canon_aut(n, adj)[0])
                    adj[i] ^= 1 << j; adj[j] ^= 1 << i
        levels.append(sorted(nxt))
    return levels

def has_isolated(n, code):
    return any(a == 0 for a in decode(n, code))

def main():
    n = int(sys.argv[1]); c = int(sys.argv[2]); maxsec = float(sys.argv[3])
    budget = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 12
    global WEXTRA
    WEXTRA = int(sys.argv[5]) if len(sys.argv) > 5 else 3
    s = c - 1; t0 = time.time()
    cachef = f'isocache_n{n}.pkl'
    info = {}
    if os.path.exists(cachef):
        with open(cachef, 'rb') as fh: info = pickle.load(fh)
    mmin = (n + 1) // 2
    if mmin > s:
        print(f'n={n} c={c}: automatic (an isolated-free graph needs >= {mmin} > s = {s} edges)'); return
    levels = levels_upto(n, s)
    print(f'n={n} c={c} (s<={s}): class counts by level {[len(L) for L in levels]} ({time.time()-t0:.0f}s)', flush=True)
    allok = True
    for m in range(mmin, s + 1):
        E = Engine(n, s, info)
        E.deadline = 1e18
        known0 = [g for L in levels[:m] for g in L] + [g for g in levels[m] if has_isolated(n, g)]
        cand = [g for g in levels[m] if not has_isolated(n, g)]
        W = m + WEXTRA            # permanent consequences only recorded up to W edges (sound)
        basebad = False
        for g in known0:
            if g in E.val:
                if E.val[g] != 0: basebad = True; break
                continue
            r, _ = E.run(g, 0, W, 10 ** 12, True)
            if r == 'conflict': basebad = True; break
            assert r == 'ok', r
        if basebad:
            print(f' m={m}: the scenario base itself is contradictory -> scenario impossible', flush=True)
            continue
        print(f' m={m}: base zeros {len(known0)}, isolated-free candidates {len(cand)}, '
              f'propagated {len(E.trail)} ({time.time()-t0:.0f}s)', flush=True)
        E.deadline = t0 + maxsec
        open_ = []
        for K in cand:
            if K in E.val:
                if E.val[K] == 0: continue
                print('   candidate forced to 1 by base?!', K); open_.append(K); continue
            r, size = E.run(K, 1, 10 ** 9, budget, False)
            if r == 'conflict':
                E.deadline = 1e18; r2, _ = E.run(K, 0, W, 10 ** 12, True); E.deadline = t0 + maxsec; assert r2 == "ok"
            else:
                open_.append(K)
            adj = decode(n, K)
            print(f'   K degs={sorted([a.bit_count() for a in adj], reverse=True)}: {r} (trail {size}) '
                  f'infos {len(E.info)} t={time.time()-t0:.0f}s', flush=True)
            if time.time() > t0 + maxsec: break
        # second pass for open ones (more zeros known now)
        for K in list(open_):
            if K in E.val and E.val[K] == 0:
                open_.remove(K); continue
            r, size = E.run(K, 1, 10 ** 9, budget, False)
            if r == 'conflict':
                E.deadline = 1e18; r2, _ = E.run(K, 0, W, 10 ** 12, True); E.deadline = t0 + maxsec; assert r2 == "ok"; open_.remove(K)
        print(f' m={m}: open candidates {len(open_)}', flush=True)
        if open_: allok = False
        if time.time() > t0 + maxsec:
            allok = False; print(' timeout'); break
    with open(cachef + '.tmp', 'wb') as fh: pickle.dump(info, fh, protocol=pickle.HIGHEST_PROTOCOL)
    os.replace(cachef + '.tmp', cachef)
    print(f'RESULT H(n={n}, c={c}): ' + ('HOLDS' if allok else 'not established') + f' ({time.time()-t0:.0f}s)', flush=True)

if __name__ == '__main__':
    main()
