"""Full-data scenario solver (n <= 9): the same scenarios as tc/scen.py, decided exhaustively on the
complete class data (dpll.PB on the closure blocks for bound S).
For a scenario (oracle facts + candidate K := v):
   assign all oracle facts (every class, not only touched ones) and propagate;
   assign K := v, propagate, failed-literal probing to fixpoint, then DPLL with probing at each node.
A complete assignment that survives propagation satisfies every constraint (propagation checks the
constraint of each assigned class), so it is a genuine solution and is reported.  Otherwise the
candidate is refuted (exhaustive search) and K := 1-v becomes a fact of the scenario.
Environment FS_TAG=name: independent run (ignores the lazy-engine state; own state file), used for
the clean full-data replay.
Usage: python tc/fsolve.py n S keys maxsec [width]   keys: 'open' (the open scenarios in
       tc/state_n{n}_S{S}.pkl), 'a', 'c' or 'all' (scenarios of tc/scen.py not yet refuted)
"""
import sys, os, time, pickle
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.setrecursionlimit(1000000)
import numpy as np
from dpll import PB, build
from canon import decode
from memutil import mem

class Timeout(Exception):
    pass

class FS:
    def __init__(self, n, S):
        self.n = n; self.S = S
        m, comp, nb, B, nbl, cons = build(n, S)
        d = np.load(f'data_n{n}.npz')
        self.codes = [int(c) for c in d['codes']]
        self.idx = {c: i for i, c in enumerate(self.codes)}
        self.level = [int(x) for x in m]
        self.B = B; self.nbl = nbl
        self.pb = PB(nbl, cons, S)
        self.degs = [[a.bit_count() for a in decode(n, c)] for c in self.codes]
        blev = [10 ** 9] * nbl
        for g in range(len(m)):
            blev[B[g]] = min(blev[B[g]], self.level[g])
        self.blev = blev
        self.order = sorted(range(nbl), key=lambda K: blev[K])
        self.nodes = 0
        self.best = None

    def setfacts(self, pairs):
        pb = self.pb; mk = len(pb.trail)
        for K, v in pairs:
            if pb.val[K] >= 0:
                if pb.val[K] != v:
                    return False, mk
                continue
            pb.assign(K, v)
        return pb.propagate(mk), mk

    def probe_fix(self, blocks):
        """failed-literal probing over the given blocks to fixpoint (assignments kept); False = conflict.
        Records in self.best the probed block with the largest min(#implied by :=1, #implied by :=0)."""
        pb = self.pb
        changed = True
        while changed:
            changed = False
            best = (-1, None)
            for K in blocks:
                if pb.val[K] >= 0:
                    continue
                sz = {}
                for v in (1, 0):
                    mk = len(pb.trail); pb.assign(K, v)
                    ok = pb.propagate(mk); sz[v] = len(pb.trail) - mk; pb.undo(mk)
                    if not ok:
                        mk = len(pb.trail); pb.assign(K, 1 - v)
                        if not pb.propagate(mk):
                            return False
                        changed = True
                        break
                else:
                    sc = min(sz[0], sz[1])
                    if sc > best[0]:
                        best = (sc, K)
            self.best = best[1]
        return True

    def search(self, deadline, width):
        """exhaustive: returns a solution (list of block values) or None."""
        pb = self.pb
        self.nodes += 1
        if time.time() > deadline:
            raise Timeout
        free = [K for K in self.order if pb.val[K] < 0]
        if not free:
            return list(pb.val)
        mk = len(pb.trail)
        if not self.probe_fix(free[:width]):
            pb.undo(mk); return None
        free = [K for K in free[:width] if pb.val[K] < 0] or [K for K in self.order if pb.val[K] < 0]
        if not free:
            sol = self.search(deadline, width); pb.undo(mk); return sol
        K = free[0]
        for v in (1, 0):
            mk2 = len(pb.trail); pb.assign(K, v)
            if pb.propagate(mk2):
                sol = self.search(deadline, width)
                if sol is not None:
                    pb.undo(mk); return sol
            pb.undo(mk2)
        pb.undo(mk)
        return None

def scenario_facts(fs, key):
    """oracle facts and candidates of a tc/scen.py scenario, on the full class list."""
    n, S = fs.n, fs.S
    C = len(fs.codes)
    facts = [(fs.B[fs.idx[0]], 0)]
    cands = []
    if key[0] == 'a':
        _, T, m = key
        for g in range(C):
            t = fs.degs[g].count(0)
            if t > T or (t == T and fs.level[g] < m):
                facts.append((fs.B[g], 0))
            elif t == T and fs.level[g] == m:
                cands.append(g)
        return facts, cands, 1
    _, b, kind, mm = key
    v = 0 if kind == 'neg' else 1
    for g in range(C):
        d = fs.degs[g]
        if min(d) == 0: facts.append((fs.B[g], 0))
        elif max(d) == n - 1: facts.append((fs.B[g], b))
        elif fs.level[g] < mm: facts.append((fs.B[g], v))
    from scen import a_core_d
    for g in range(C):
        d = fs.degs[g]
        if fs.level[g] == mm and min(d) >= 1 and max(d) <= n - 2:
            a, core, dd = a_core_d(n, fs.codes[g])
            if kind == 'neg' and mm + (dd if b == 0 else 0) <= S: cands.append(g)
            if kind == 'pos' and core + (dd if b == 1 else 0) <= S: cands.append(g)
    return facts, cands, (1 if kind == 'neg' else 0)

def main():
    n = int(sys.argv[1]); S = int(sys.argv[2]); keys = sys.argv[3]; maxsec = float(sys.argv[4])
    width = int(sys.argv[5]) if len(sys.argv) > 5 else 400
    t0 = time.time(); deadline = t0 + maxsec
    tag = os.environ.get('FS_TAG', '')
    stf = f'tc/state_n{n}_S{S}.pkl'
    state = pickle.load(open(stf, 'rb')) if (os.path.exists(stf) and not tag) else {}
    fstf = f'tc/fstate_n{n}_S{S}{"_" + tag if tag else ""}.pkl'
    fstate = pickle.load(open(fstf, 'rb')) if os.path.exists(fstf) else {}
    if keys == 'open':
        todo = [k for k, v in state.items() if v[0] == 'open' and k not in fstate]
    else:
        allkeys = []
        if keys in ('all', 'a'):
            for T in range(1, n - 1):
                N = n - T
                for m in range((N + 1) // 2, min(S, N * (N - 1) // 2) + 1):
                    allkeys.append(('a', T, m))
        if keys in ('all', 'c'):
            from scen import phi_levels
            p = (n + 1) // 2
            phf = f'tc/phi_n{n}_S{S}.pkl'
            phi = pickle.load(open(phf, 'rb')) if os.path.exists(phf) else phi_levels(n, S)
            for b in (0, 1):
                allkeys += [('c', b, 'neg', m1) for m1 in range(p + 1, S + 1)]
                allkeys += [('c', b, 'pos', m0) for m0 in sorted(phi) if m0 > p]
        todo = [k for k in allkeys if not (k in state and state[k][0] == 'refuted')
                and not (k in fstate and fstate[k][0].startswith('refuted'))]
    fs = FS(n, S)
    print(f'n={n} S={S}: blocks {fs.nbl}; scenarios to decide: {todo} ({time.time()-t0:.0f}s) mem {mem()}', flush=True)
    for key in todo:
        ts = time.time()
        facts, cands, v = scenario_facts(fs, key)
        ok, base = fs.setfacts(facts)
        if not ok:
            fstate[key] = ('refuted-base', [])
            print(f'  {key}: facts contradictory -> refuted', flush=True)
            fs.pb.undo(base)
        else:
            res = []
            status = 'refuted'
            try:
                for g in cands:
                    K = fs.B[g]
                    if fs.pb.val[K] == 1 - v:
                        res.append((fs.codes[g], 'forced')); continue
                    if fs.pb.val[K] == v:
                        sol = fs.search(deadline, width)
                    else:
                        mk = len(fs.pb.trail); fs.pb.assign(K, v)
                        sol = fs.search(deadline, width) if fs.pb.propagate(mk) else None
                        fs.pb.undo(mk)
                    if sol is not None:
                        f = [sol[fs.B[h]] for h in range(len(fs.codes))]
                        np.save(f'tc/sol_n{n}_S{S}_{"_".join(map(str, key))}.npy', np.array(f))
                        status = 'SOLUTION'; res.append((fs.codes[g], 'solution')); break
                    res.append((fs.codes[g], 'refuted'))
                    mk = len(fs.pb.trail); fs.pb.assign(K, 1 - v)
                    if not fs.pb.propagate(mk):
                        break
            except Timeout:
                status = 'timeout'
            fs.pb.undo(base)
            cnt = {}
            for _, r in res: cnt[r] = cnt.get(r, 0) + 1
            print(f'  {key}: {status}; {len(cands)} candidates {cnt} (nodes {fs.nodes}, {time.time()-ts:.0f}s) mem {mem()[0]}MB', flush=True)
            if status == 'timeout':
                break
            fstate[key] = (status, res)
        pickle.dump(fstate, open(fstf, 'wb'))
    print(f'done ({time.time()-t0:.0f}s)', flush=True)

if __name__ == '__main__':
    main()
