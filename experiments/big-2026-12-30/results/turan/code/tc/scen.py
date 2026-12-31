"""Classification TC(n, S): every graph property f on n vertices with f(empty) = 0 and s(f) <= S
lies in {0, A, B, C}, where A = [Delta = n-1], B = [delta >= 1], C = [delta >= 1 and Delta <= n-2].
(For S = n-1 this is the Turan-tight classification at n.)

Proof structure (every scenario below is refuted by the lazy engine with oracle facts; a refuted
candidate K := v means: no f with s(f) <= S satisfies the scenario facts and f(K) = v):

 (a) Z: f = 0 on every graph with an isolated vertex.  Otherwise let T = the largest number of
     isolated vertices of a positive graph (1 <= T <= n-2), and m = the fewest edges of a positive
     graph with exactly T isolated vertices.  Facts (oracle): f = 0 on graphs with > T isolated
     vertices, and on graphs with exactly T isolated vertices and < m edges.  A positive graph G
     with T isolated vertices and m edges has all m deletions sensitive (each deletion keeps >= T
     isolated vertices and lowers the edge count), so ceil((n-T)/2) <= m <= S.  Scenario (T, m):
     every class with exactly T isolated vertices and m edges is probed := 1.
 (b) applying (a) to G -> f(co-G) (or 1 - f(co-G) if f(K_n) = 1): f = b := f(K_n) on every graph
     with a vertex of degree n-1.  (No computation.)
 (c) M = graphs with delta >= 1 and Delta <= n-2.  PM = the unique isolated-free graph with
     p = ceil(n/2) edges (perfect matching, or P3 + matching for odd n); PM is in M, and every other
     graph in M has more edges.  For b in {0,1}:
     PMneg (f(PM) = 0): if some M-graph is positive, let m1 = fewest edges of a positive M-graph
       (m1 > p).  Facts: iso -> 0, dom -> b, M-graphs with < m1 edges -> 0.  A positive M-graph
       with m1 edges has all m1 deletions sensitive (each lands in iso or in M below m1), plus the
       d(G) dom-creating additions if b = 0, so m1 + [b=0] d(G) <= S.  Probe those := 1.
     PMpos (f(PM) = 1): if some M-graph is negative, m0 = fewest edges of a negative M-graph.
       Facts: iso -> 0, dom -> b, M-graphs with < m0 edges -> 1.  At a negative M-graph G with m0
       edges, the core(G) deletions of edges not touching a leaf land in M below m0 (value 1), and
       the d(G) dom-creating additions are sensitive if b = 1: core(G) + [b=1] d(G) <= S.  Probe
       those := 0.  (The set of M-graphs with core <= S is generated from the star forests by
       adding edges, since deleting a core edge keeps a graph in that set.)
     All refuted => f is constant on M, so f is 0 or C (b = 0) or A or B (b = 1).

Usage: python tc/scen.py n S part maxsec [depth top budget WX]
   part in {a, c0neg, c0pos, c1neg, c1pos, all}; progress saved in tc/state_n{n}_S{S}.pkl (resumable)
"""
import sys, os, time, pickle
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from oracle_engine import OEngine
from lookahead import refute, tree_size
from canon import decode, canon_aut, pair_list
from cache4 import load_cache, save_cache
from memutil import mem

def degs(n, g):
    return [a.bit_count() for a in decode(n, g)]

def ecount(g):
    return g.bit_count()

def a_core_d(n, g):
    """a = #edges touching a leaf, core = #edges not touching a leaf, d = #non-edges touching a vertex of
    degree n-2 (adding one creates a dominating vertex)."""
    adj = decode(n, g); d = [x.bit_count() for x in adj]
    a = core = dd = 0
    for i in range(n):
        for j in range(i + 1, n):
            if (adj[i] >> j) & 1:
                if d[i] == 1 or d[j] == 1: a += 1
                else: core += 1
            else:
                if d[i] == n - 2 or d[j] == n - 2: dd += 1
    return a, core, dd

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

def partitions_min2(n, maxpart):
    if n == 0:
        yield []
        return
    for p in range(min(n, maxpart), 1, -1):
        for rest in partitions_min2(n - p, p):
            yield [p] + rest

def phi_levels(n, S):
    """all M-graphs (delta >= 1, Delta <= n-2) with core <= S, by edge count."""
    P = pair_list(n)
    roots = {}
    for parts in partitions_min2(n, n - 1):
        adj = [0] * n; v = 0
        for p in parts:
            c = v
            for j in range(1, p):
                adj[c] |= 1 << (v + j); adj[v + j] |= 1 << c
            v += p
        g = canon_aut(n, adj)[0]
        roots.setdefault(ecount(g), set()).add(g)
    levels = {}
    cur = set(); m = min(roots)
    while True:
        cur = set(cur) | roots.get(m, set())
        if not cur:
            if m > max(roots): break
        levels[m] = sorted(cur)
        nxt = set()
        for c in cur:
            adj = decode(n, c)
            for (i, j) in P:
                if not (adj[i] >> j) & 1:
                    adj[i] |= 1 << j; adj[j] |= 1 << i
                    dmax = max(x.bit_count() for x in adj)
                    if dmax <= n - 2:
                        h = canon_aut(n, adj)[0]
                        if h not in nxt:
                            if a_core_d(n, h)[1] <= S:
                                nxt.add(h)
                    adj[i] ^= 1 << j; adj[j] ^= 1 << i
        cur = nxt; m += 1
        if not cur and m > max(roots):
            break
    return levels

def oracle_a(n, T, m):
    memo = {}
    def orc(g):
        r = memo.get(g, -1)
        if r == -1:
            t = degs(n, g).count(0)
            r = 0 if (t > T or (t == T and ecount(g) < m)) else None
            if len(memo) < 3_000_000: memo[g] = r
        return r
    return orc

def oracle_c(n, b, m, v):
    memo = {}
    def orc(g):
        r = memo.get(g, -1)
        if r == -1:
            d = degs(n, g)
            if min(d) == 0: r = 0
            elif max(d) == n - 1: r = b
            elif ecount(g) < m: r = v
            else: r = None
            if len(memo) < 3_000_000: memo[g] = r
        return r
    return orc

def run_scenario(n, S, info, orc, cands, v, opts, deadline, log):
    """probe every candidate := v under the oracle facts; refuted candidates become facts (:= 1-v).
    returns list of open candidates (empty = scenario refuted) or None on timeout."""
    E = OEngine(n, S, info, orc)
    E.deadline = deadline
    open_ = []
    for rnd in range(2):
        open_ = []
        for K in cands:
            if E.val.get(K) == 1 - v:
                continue
            if time.time() > deadline:
                return None
            if E.val.get(K) == v:
                open_.append(K); continue
            r, size = E.run(K, v, 10 ** 9, opts['bigbudget'], False)
            how = ('prop',)
            if r == 'abort' and time.time() > deadline:
                return None
            if r != 'conflict' and rnd == 1 and opts['depth'] >= 0:
                ok, tree = refute(E, [(K, v)], opts['depth'], opts)
                if ok:
                    r = 'conflict'; how = ('lookahead', tree)
                elif time.time() > deadline:
                    return None
            if r == 'conflict':
                log.append((K, v, how))
                # keep K := 1-v as a scenario fact; its consequences are recorded only up to the
                # level window W = e(K) + WX and a budget (skipping deductions is sound)
                r2, _ = E.run(K, 1 - v, K.bit_count() + opts['WX'], opts['keepbudget'], True)
                if r2 == 'conflict':
                    log.append(('base-conflict',))
                    return []
                if r2 == 'abort' and time.time() > deadline:
                    return None
            else:
                open_.append(K)
        if not open_:
            return []
    return open_

def main():
    n = int(sys.argv[1]); S = int(sys.argv[2]); part = sys.argv[3]; maxsec = float(sys.argv[4])
    depth = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    top = int(sys.argv[6]) if len(sys.argv) > 6 else 40
    budget = int(sys.argv[7]) if len(sys.argv) > 7 else 20000
    WX = int(sys.argv[8]) if len(sys.argv) > 8 else 2
    opts = {'depth': depth, 'top': top, 'budget': budget, 'bigbudget': 300000, 'rounds': 4, 'tries': 3,
            'WX': WX, 'keepbudget': 300000}
    t0 = time.time(); deadline = t0 + maxsec
    stf = f'tc/state_n{n}_S{S}.pkl'
    state = pickle.load(open(stf, 'rb')) if os.path.exists(stf) else {}
    info = load_cache(n); n0 = len(info)
    levf = f'tc/levels_n{n}_L{S}.pkl'
    if os.path.exists(levf):
        levels = pickle.load(open(levf, 'rb'))
    else:
        levels = levels_upto(n, S); pickle.dump(levels, open(levf, 'wb'))
    print(f'n={n} S={S} part={part}: level sizes {[len(L) for L in levels]}; infos {n0} ({time.time()-t0:.0f}s)', flush=True)
    jobs = []
    if part in ('a', 'all'):
        for T in range(1, n - 1):
            N = n - T
            for m in range((N + 1) // 2, min(S, N * (N - 1) // 2) + 1):
                cands = [g for g in levels[m] if degs(n, g).count(0) == T]
                jobs.append((('a', T, m), oracle_a(n, T, m), cands, 1))
    p = (n + 1) // 2
    for b in (0, 1):
        if part in (f'c{b}neg', 'all'):
            for m1 in range(p + 1, S + 1):
                cands = []
                for g in levels[m1]:
                    d = degs(n, g)
                    if min(d) >= 1 and max(d) <= n - 2:
                        if m1 + (a_core_d(n, g)[2] if b == 0 else 0) <= S:
                            cands.append(g)
                jobs.append((('c', b, 'neg', m1), oracle_c(n, b, m1, 0), cands, 1))
        if part in (f'c{b}pos', 'all'):
            phf = f'tc/phi_n{n}_S{S}.pkl'
            if os.path.exists(phf):
                phi = pickle.load(open(phf, 'rb'))
            else:
                phi = phi_levels(n, S); pickle.dump(phi, open(phf, 'wb'))
            for m0 in sorted(phi):
                if m0 <= p: continue
                cands = []
                for g in phi[m0]:
                    a, core, dd = a_core_d(n, g)
                    if core + (dd if b == 1 else 0) <= S:
                        cands.append(g)
                jobs.append((('c', b, 'pos', m0), oracle_c(n, b, m0, 1), cands, 0))
    allok = True
    for key, orc, cands, v in jobs:
        if key in state and state[key][0] == 'refuted':
            continue
        if time.time() > deadline:
            print('  time limit reached; rerun to continue', flush=True); allok = None; break
        ts = time.time(); log = []
        res = run_scenario(n, S, info, orc, cands, v, opts, deadline, log)
        if res is None:
            print(f'  {key}: TIMEOUT (partial, not saved)', flush=True); allok = None; break
        nla = sum(1 for x in log if len(x) == 3 and x[2][0] == 'lookahead')
        if res:
            state[key] = ('open', res, log)
            allok = False
            print(f'  {key}: {len(cands)} candidates, OPEN {len(res)}: {res[:5]} ({time.time()-ts:.0f}s)', flush=True)
        else:
            state[key] = ('refuted', None, log)
            print(f'  {key}: {len(cands)} candidates, all refuted ({nla} by lookahead) ({time.time()-ts:.0f}s, '
                  f'infos {len(info)}, mem {mem()[0]}MB)', flush=True)
        with open(stf + '.tmp', 'wb') as fh:
            pickle.dump(state, fh)
        os.replace(stf + '.tmp', stf)
    if len(info) > n0 + 2000:
        save_cache(n, info)
    print(f'part {part}: {"ALL REFUTED" if allok else ("INCOMPLETE" if allok is None else "OPEN SCENARIOS")} '
          f'({time.time()-t0:.0f}s) mem {mem()}', flush=True)

if __name__ == '__main__':
    main()
