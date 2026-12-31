"""Component-region solver for the scenarios of tc/scen.py (part c; part a also works).

R_Y = n-vertex graphs with a connected component isomorphic to Y.  G in R_Y <-> Z = G - (one Y-component),
a graph on n2 = n - |Y| vertices; this is a bijection of isomorphism classes (unique decomposition into
connected components).  Variables phi(Z) := f(Z + Y).
Constraint at Z (G = Z + Y, f(G) = phi(Z)): over the flips e of G,
   - G^e in R_Y: contributes w [phi(G^e - Y) != phi(Z)]      (all flips inside Z are of this kind),
   - G^e not in R_Y but its value is known from the scenario oracle: contributes w [known != phi(Z)],
   - otherwise: dropped (sound: the true constraint has these terms too, all >= 0).
   Sum <= S.
Facts: phi(Z) = oracle(Z + Y) whenever the oracle knows it.  The candidate K (in R_Y) is probed
(phi(K - Y) := v) and the search is exhaustive; no phi => K := v is impossible in the scenario, so
K = 1 - v becomes a scenario fact for the later candidates.
Scenario oracles exactly as tc/scen.py (oracle_a, oracle_c) plus the refuted candidates.
Usage: python tc/ysolve.py n S key maxsec        key like c0neg7 | c1pos8 | a1-7 (T-m)
"""
import sys, os, time, pickle
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.setrecursionlimit(1000000)
import threading
import numpy as np
from solve import load
from canon import decode, canon, canon_aut
from memutil import mem

TAG = os.environ.get('TAG', '')
OPENF = f'tc/t1_open_m9{"_" + TAG if TAG else ""}.pkl'

class Timeout(Exception):
    pass

def components(n, adj):
    seen = 0; comps = []
    for s in range(n):
        if (seen >> s) & 1: continue
        comp = 1 << s; frontier = 1 << s
        while frontier:
            nf = 0
            x = frontier
            while x:
                lb = x & -x; i = lb.bit_length() - 1; x ^= lb
                nf |= adj[i]
            nf &= ~comp
            comp |= nf; frontier = nf
        seen |= comp
        comps.append([i for i in range(n) if (comp >> i) & 1])
    return comps

def induced(adj, verts):
    pos = {u: i for i, u in enumerate(verts)}
    A = [0] * len(verts)
    for u in verts:
        x = adj[u]
        for w in verts:
            if (x >> w) & 1: A[pos[u]] |= 1 << pos[w]
    return A

class PB2:
    """blocks with per-constraint, per-value bounds: constraint (b, lst, s0, s1)."""
    def __init__(self, nblocks, cons):
        self.nb = nblocks; self.cons = cons
        self.val = [-1] * nblocks; self.trail = []
        self.watch = [[] for _ in range(nblocks)]
        for ci, (b, lst, s0, s1) in enumerate(cons):
            self.watch[b].append(ci)
            for K, W in lst:
                self.watch[K].append(ci)
    def assign(self, K, v):
        self.val[K] = v; self.trail.append(K)
    def undo(self, mark):
        while len(self.trail) > mark:
            self.val[self.trail.pop()] = -1
    def propagate(self, start):
        val = self.val; cons = self.cons
        i = start
        while i < len(self.trail):
            K = self.trail[i]; i += 1
            for ci in self.watch[K]:
                b, lst, s0, s1 = cons[ci]
                vb = val[b]
                if vb >= 0:
                    s = s1 if vb == 1 else s0
                    D = 0
                    for L, W in lst:
                        vl = val[L]
                        if vl >= 0 and vl != vb: D += W
                    if D > s: return False
                    for L, W in lst:
                        if val[L] < 0 and D + W > s: self.assign(L, vb)
                else:
                    D0 = D1 = 0          # D0: sensitivity if b = 0 (neighbours = 1); D1: if b = 1
                    for L, W in lst:
                        vl = val[L]
                        if vl == 1: D0 += W
                        elif vl == 0: D1 += W
                    if D0 > s0 and D1 > s1: return False
                    if D0 > s0: self.assign(b, 1)
                    elif D1 > s1: self.assign(b, 0)
        return True

def region_struct(n, ycode, ysize, codes2, idx2, cachef):
    """per Z: (gcode of Z+Y, [(Z', w)] region results of Y-touching flips, [(hcode, w)] outside results)."""
    if os.path.exists(cachef):
        return pickle.load(open(cachef, 'rb'))
    n2 = n - ysize
    Yadj = decode(ysize, ycode)
    ycan = canon(ysize, Yadj)
    out = []
    for c in codes2:
        Z = decode(n2, c)
        G = list(Z) + [0] * ysize
        for i in range(ysize):
            G[n2 + i] = Yadj[i] << n2
        gcode = canon_aut(n, G)[0]
        reg = {}; outs = {}
        for i in range(n):
            for j in range(max(i + 1, n2), n):
                G[i] ^= 1 << j; G[j] ^= 1 << i
                hit = None
                for comp in components(n, G):
                    if len(comp) == ysize and canon(ysize, induced(G, comp)) == ycan:
                        hit = comp; break
                if hit is not None:
                    rest = [u for u in range(n) if u not in hit]
                    z2 = idx2[canon(n2, induced(G, rest))]
                    reg[z2] = reg.get(z2, 0) + 1
                else:
                    h = canon_aut(n, G)[0]
                    outs[h] = outs.get(h, 0) + 1
                G[i] ^= 1 << j; G[j] ^= 1 << i
        out.append((gcode, sorted(reg.items()), sorted(outs.items())))
    pickle.dump(out, open(cachef, 'wb'))
    return out

def degs(n, g):
    return [a.bit_count() for a in decode(n, g)]

def make_oracle(n, key, refuted, v):
    kind = key[0]
    def orc(g):
        d = degs(n, g)
        if kind == 'g1':
            # T = 1 problem at (11,9) on N = 10 vertices (tc/t1_k11.py): isolated -> 0, isolated-free
            # with < 9 edges -> 0 (scenario m = 9)
            if min(d) == 0 or g.bit_count() < 9: return 0
            if g in refuted: return 1 - v
            return None
        if kind == 'a':
            T, m = key[1], key[2]
            t = d.count(0)
            if t > T or (t == T and g.bit_count() < m): return 0
        else:
            b, m = key[1], key[3]
            if min(d) == 0: return 0
            if max(d) == n - 1: return b
            if g.bit_count() < m: return 0 if key[2] == 'neg' else 1
        if g in refuted: return 1 - v
        return None
    return orc

def solve_candidate(n, S, key, K, v, refuted, deadline, log):
    """returns 'refuted', 'solution', 'connected' or raises Timeout."""
    adjK = decode(n, K)
    comps = components(n, adjK)
    if len(comps) == 1:
        return 'connected'
    comps.sort(key=len)
    Yv = comps[0]; ysize = len(Yv); n2 = n - ysize
    ycode = canon(ysize, induced(adjK, Yv))
    zK = canon(n2, induced(adjK, [u for u in range(n) if u not in Yv]))
    m_, comp_, nb = load(n2) if n2 >= 4 else (None, None, None)
    d = np.load(f'data_n{n2}.npz'); codes2 = [int(c) for c in d['codes']]
    idx2 = {c: i for i, c in enumerate(codes2)}
    C = len(codes2)
    level = [c.bit_count() for c in codes2]
    st = region_struct(n, ycode, ysize, codes2, idx2, f'tc/ystruct_n{n}_y{ysize}_{ycode}.pkl')
    orc = make_oracle(n, key, refuted, v)
    # constraints per class
    s0 = [S] * C; s1 = [S] * C; nbr = []; fact = [None] * C
    for g in range(C):
        gcode, reg, outs = st[g]
        if key[0] == 'g1':                     # per-class bounds of the T = 1 problem
            t = degs(n, gcode).count(0)
            s0[g] = s1[g] = 4 if t == 1 else (3 if t == 2 else S)
        fact[g] = orc(gcode)
        agg = dict(nb[g]) if nb is not None else {}
        for h, w in reg: agg[h] = agg.get(h, 0) + w
        k0 = k1 = 0
        for h, w in outs:
            kv = orc(h)
            if kv == 1: k0 += w
            elif kv == 0: k1 += w
        s0[g] -= k0; s1[g] -= k1
        nbr.append(agg)
    # closure: w(g,h) > max(s0, s1) at g forces equality
    par = list(range(C))
    def fnd(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for g in range(C):
        mx = max(s0[g], s1[g])
        for h, w in nbr[g].items():
            if h != g and w > mx:
                a, b2 = fnd(g), fnd(h)
                if a != b2: par[a] = b2
    roots = {}; B = [0] * C
    for g in range(C):
        rt = fnd(g)
        if rt not in roots: roots[rt] = len(roots)
        B[g] = roots[rt]
    nbl = len(roots)
    cons = []
    for g in range(C):
        agg = {}
        for h, w in nbr[g].items():
            if B[h] != B[g]: agg[B[h]] = agg.get(B[h], 0) + w
        cons.append((B[g], sorted(agg.items()), s0[g], s1[g]))
    pb = PB2(nbl, cons)
    blev = [10 ** 9] * nbl
    for g in range(C): blev[B[g]] = min(blev[B[g]], level[g])
    order = sorted(range(nbl), key=lambda X: blev[X])
    mk0 = len(pb.trail)
    for g in range(C):
        if s0[g] < 0 and s1[g] < 0: return 'refuted'           # base contradiction
        want = fact[g]
        if want is None:
            if s0[g] < 0: want = 1
            elif s1[g] < 0: want = 0
        if want is not None:
            if pb.val[B[g]] == 1 - want: return 'refuted'
            if pb.val[B[g]] < 0: pb.assign(B[g], want)
    if not pb.propagate(mk0): return 'refuted'
    KB = B[idx2[zK]]
    if pb.val[KB] == 1 - v: return 'refuted'
    mk = len(pb.trail)
    if pb.val[KB] < 0: pb.assign(KB, v)
    if not pb.propagate(mk): return 'refuted'
    nodes = [0]
    def probe_fix(blocks):
        changed = True
        while changed:
            changed = False
            for X in blocks:
                if pb.val[X] >= 0: continue
                for vv in (1, 0):
                    m2 = len(pb.trail); pb.assign(X, vv); ok = pb.propagate(m2); pb.undo(m2)
                    if not ok:
                        m2 = len(pb.trail); pb.assign(X, 1 - vv)
                        if not pb.propagate(m2): return False
                        changed = True; break
        return True
    def search():
        nodes[0] += 1
        if time.time() > deadline: raise Timeout
        m2 = len(pb.trail)
        free = [X for X in order if pb.val[X] < 0]
        if not free: return True
        if not probe_fix(free[:400]):
            pb.undo(m2); return False
        free = [X for X in order if pb.val[X] < 0]
        if not free:
            pb.undo(m2); return True
        X = free[0]
        for vv in (1, 0):
            m3 = len(pb.trail); pb.assign(X, vv)
            if pb.propagate(m3) and search():
                pb.undo(m2); return True
            pb.undo(m3)
        pb.undo(m2); return False
    found = search()
    log.append((K, ysize, ycode, nodes[0]))
    return 'solution' if found else 'refuted'

def scen_candidates(n, S, key):
    from scen import levels_upto, a_core_d, phi_levels
    p = (n + 1) // 2
    if key[0] == 'g1':
        return pickle.load(open(OPENF, 'rb')), 1
    if key[0] == 'a':
        levf = f'tc/levels_n{n}_L{S}.pkl'
        levels = pickle.load(open(levf, 'rb')) if os.path.exists(levf) else levels_upto(n, S)
        T, m = key[1], key[2]
        return [g for g in levels[m] if degs(n, g).count(0) == T], 1
    b, kind, m = key[1], key[2], key[3]
    if kind == 'neg':
        levf = f'tc/levels_n{n}_L{S}.pkl'
        levels = pickle.load(open(levf, 'rb')) if os.path.exists(levf) else levels_upto(n, S)
        out = []
        for g in levels[m]:
            d = degs(n, g)
            if min(d) >= 1 and max(d) <= n - 2 and m + (a_core_d(n, g)[2] if b == 0 else 0) <= S:
                out.append(g)
        return out, 1
    phf = f'tc/phi_n{n}_S{S}.pkl'
    phi = pickle.load(open(phf, 'rb')) if os.path.exists(phf) else phi_levels(n, S)
    out = []
    for g in phi.get(m, []):
        a, core, dd = a_core_d(n, g)
        if core + (dd if b == 1 else 0) <= S:
            out.append(g)
    return out, 0

def parse_key(s):
    if s == 'g1': return ('g1',)
    if s[0] == 'a':
        T, m = s[1:].split('-'); return ('a', int(T), int(m))
    b = int(s[1]); kind = s[2:5]; m = int(s[5:])
    return ('c', b, kind, m)

def main():
    n = int(sys.argv[1]); S = int(sys.argv[2]); keys = sys.argv[3].split(','); maxsec = float(sys.argv[4])
    t0 = time.time(); deadline = t0 + maxsec
    stf = f'tc/ystate_n{n}_S{S}{"_" + TAG if TAG else ""}.pkl'
    state = pickle.load(open(stf, 'rb')) if os.path.exists(stf) else {}
    try:
        for ks in keys:
            key = parse_key(ks)
            ent = state.setdefault(key, {'refuted': set(), 'open': {}})
            if key[0] == 'g1' and not ent.get('init'):
                # the other isolated-free 9-edge classes were refuted or forced to 0 by tc/t1_k11.py
                levels = pickle.load(open('tc/levels_n10_L9.pkl', 'rb'))
                opn = set(pickle.load(open(OPENF, 'rb')))
                ent['refuted'] |= {g for g in levels[9] if min(degs(n, g)) > 0 and g not in opn}
                ent['init'] = True
            cands, v = scen_candidates(n, S, key)
            ts = time.time()
            for rnd in range(3):
                progress = False
                for K in cands:
                    if K in ent['refuted']: continue
                    log = []
                    r = solve_candidate(n, S, key, K, v, ent['refuted'], deadline, log)
                    if r == 'refuted':
                        ent['refuted'].add(K); ent['open'].pop(K, None); progress = True
                    else:
                        ent['open'][K] = r
                    with open(stf + '.tmp', 'wb') as fh: pickle.dump(state, fh)
                    os.replace(stf + '.tmp', stf)
                if not progress or all(K in ent['refuted'] for K in cands): break
            nopen = len([K for K in cands if K not in ent['refuted']])
            kinds = {}
            for K, r in ent['open'].items():
                if K not in ent['refuted']: kinds[r] = kinds.get(r, 0) + 1
            print(f'  {key}: {len(cands)} candidates, refuted {len(ent["refuted"])}, open {nopen} {kinds} '
                  f'({time.time()-ts:.0f}s) mem {mem()[0]}MB', flush=True)
    except Timeout:
        with open(stf + '.tmp', 'wb') as fh: pickle.dump(state, fh)
        os.replace(stf + '.tmp', stf)
        print('  TIMEOUT (resumable)', flush=True)
    print(f'done ({time.time()-t0:.0f}s)', flush=True)

if __name__ == '__main__':
    threading.stack_size(200 * 1024 * 1024)
    t = threading.Thread(target=main); t.start(); t.join()
