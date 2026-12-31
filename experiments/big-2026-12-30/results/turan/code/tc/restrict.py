"""Component restriction for an open scenario candidate (tc/scen.py scenarios).
Let G0 = X + Y (disjoint union), Y a union of components of the candidate G0 (Y isolated-free, k vertices).
For a property f on n vertices put phi(Z) = f(Z + Y) for graphs Z on n' = n - k vertices.  phi is a
graph property and s(phi, Z) <= s(f, Z + Y) <= S (flip pairs inside Z only).  The scenario facts give
facts on phi:
  (a)-scenario (T, m), Y = (components of the candidate) + j of its isolated vertices:
                        Z + Y has (#isolated of Z) + j isolated vertices, so: Z with > T - j isolated
                        vertices -> 0;  Z with exactly T - j isolated vertices and e(Z) < m - e(Y) -> 0;
                        candidate phi(X) = 1
  (c)-scenario (b, kind, m):  Z with an isolated vertex -> 0 (Z+Y has one; no vertex of Z+Y can be
                        dominating since k >= 2 and n' >= 2);  Z isolated-free with e(Z) < m - e(Y) ->
                        background value v (0 for kind 'neg', 1 for 'pos'), since Z+Y is then in M below
                        level m;  candidate phi(X) = 1 - v.
If no phi on n' vertices with s(phi) <= S satisfies these facts (exhaustive full-data search), the
candidate G0 is refuted in its scenario.
Usage: python tc/restrict.py n S maxsec nlo nhi [per-option seconds]    (open candidates from tc/state_n{n}_S{S}.pkl)
"""
import sys, os, time, pickle, itertools
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.setrecursionlimit(1000000)
from canon import decode, canon
from fsolve import FS, Timeout
from memutil import mem

def components(n, code):
    adj = decode(n, code)
    seen = [False] * n; comps = []
    for s in range(n):
        if seen[s] or adj[s] == 0:
            continue
        stack = [s]; seen[s] = True; comp = [s]
        while stack:
            u = stack.pop()
            for w in range(n):
                if (adj[u] >> w) & 1 and not seen[w]:
                    seen[w] = True; stack.append(w); comp.append(w)
        comps.append(sorted(comp))
    return adj, comps

def subgraph_code(adj, verts, ntot):
    """canonical code (on ntot vertices) of the subgraph induced on verts, padded with isolated vertices"""
    pos = {v: i for i, v in enumerate(verts)}
    a = [0] * ntot
    for v in verts:
        for w in verts:
            if (adj[v] >> w) & 1:
                a[pos[v]] |= 1 << pos[w]
    return canon(ntot, a)

def options(n, code, key, nlo, nhi):
    """restrictions Y = (union of components) + j isolated vertices (j only for (a)-scenarios, j < T+1)."""
    adj, comps = components(n, code)
    isov = [v for v in range(n) if adj[v] == 0]
    out = []
    jmax = len(isov) if key[0] == 'a' else 0
    for r in range(0, len(comps) + 1):
        for Ysel in itertools.combinations(range(len(comps)), r):
            for j in range(0, jmax + 1):
                Yv = sorted([v for i in Ysel for v in comps[i]] + isov[:j])
                k = len(Yv); n2 = n - k
                if k == 0 or (r > 0 and k < 2) or not (nlo <= n2 <= nhi):
                    continue
                if r == len(comps) and j == len(isov):
                    continue
                Xv = [v for v in range(n) if v not in set(Yv)]
                eY = sum(bin(adj[v]).count('1') for v in Yv) // 2
                Xcode = subgraph_code(adj, Xv, n2)
                out.append((n2, eY, j, Xcode, Yv))
    out.sort(key=lambda t: -t[0])
    return out

def run_option(fsd, n2, S, key, eY, j, Xcode, deadline):
    fs = fsd.get(n2)
    if fs is None:
        fs = fsd[n2] = FS(n2, S)
    C = len(fs.codes)
    facts = []
    if key[0] == 'a':
        _, T, m = key
        T -= j                         # Z + Y has (#isolated of Z) + j isolated vertices
        for g in range(C):
            t = fs.degs[g].count(0)
            if t > T or (t == T and fs.level[g] < m - eY):
                facts.append((fs.B[g], 0))
        v = 0
    else:
        _, b, kind, m = key
        v = 0 if kind == 'neg' else 1
        for g in range(C):
            if min(fs.degs[g]) == 0:
                facts.append((fs.B[g], 0))
            elif fs.level[g] < m - eY:
                facts.append((fs.B[g], v))
    ok, base = fs.setfacts(facts)
    if not ok:
        fs.pb.undo(base); return 'refuted (facts)'
    K = fs.B[fs.idx[Xcode]]
    try:
        if fs.pb.val[K] == v:
            res = 'refuted (forced)'
        else:
            mk = len(fs.pb.trail)
            if fs.pb.val[K] < 0:
                fs.pb.assign(K, 1 - v)
            sol = fs.search(deadline, 400) if fs.pb.propagate(mk) else None
            fs.pb.undo(mk)
            res = 'refuted' if sol is None else 'SOLUTION'
    except Timeout:
        res = 'timeout'
    fs.pb.undo(base)
    return res

def main():
    n = int(sys.argv[1]); S = int(sys.argv[2]); maxsec = float(sys.argv[3])
    nlo = int(sys.argv[4]); nhi = int(sys.argv[5])
    global PER
    PER = float(sys.argv[6]) if len(sys.argv) > 6 else maxsec / 4
    t0 = time.time()
    st = pickle.load(open(f'tc/state_n{n}_S{S}.pkl', 'rb'))
    rf = f'tc/rstate_n{n}_S{S}.pkl'
    rst = pickle.load(open(rf, 'rb')) if os.path.exists(rf) else {}
    fsd = {}
    for key, val in sorted(st.items(), key=lambda kv: str(kv[0])):
        if val[0] != 'open':
            continue
        for code in val[1]:
            if (key, code) in rst and rst[(key, code)][0].startswith('refuted'):
                continue
            opts = options(n, code, key, nlo, nhi)
            done = None
            for n2, eY, j, Xcode, Yv in opts:
                per = min(PER, t0 + maxsec - time.time())
                if per <= 0: break
                ts = time.time()
                res = run_option(fsd, n2, S, key, eY, j, Xcode, time.time() + per)
                print(f'  {key} cand {code}: restrict to n\'={n2} (Y on {len(Yv)} vertices incl. {j} isolated, '
                      f'e(Y)={eY}): {res} ({time.time()-ts:.0f}s) mem {mem()[0]}MB', flush=True)
                if res.startswith('refuted'):
                    done = (res, n2, eY, j, Xcode); break
                if res == 'SOLUTION':
                    continue
            rst[(key, code)] = done if done else ('open', opts and len(opts))
            pickle.dump(rst, open(rf, 'wb'))
            if time.time() > t0 + maxsec:
                print('time limit'); return
    left = [(k, c) for k, v in st.items() if v[0] == 'open' for c in v[1]
            if not ((k, c) in rst and rst[(k, c)][0].startswith('refuted'))]
    print(f'remaining open candidates: {len(left)} {left} ({time.time()-t0:.0f}s)', flush=True)

if __name__ == '__main__':
    main()
