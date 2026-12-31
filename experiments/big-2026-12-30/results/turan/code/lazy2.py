"""Lazy propagation engine, version 2 (compact memory, budgets, resumable).

Same mathematics as lazy.py (see its docstring):  classes are canonical codes; the neighbour
list of a class is computed only when it gets a value;  w(g,h) = w(h,g)|Aut g|/|Aut h|.
Rules: at assigned h (value v): D = weight of assigned neighbours with value != v; D > s ->
conflict; unassigned neighbour g with D + w(h,g) > s -> g := v.  At unassigned g: assigned
neighbours with value 1 (0) of weight > s -> g := 1 (0); both -> conflict.
Level-ordered failed-literal probing over classes with <= n-2 edges, permanent facts recorded
only for classes with <= W edges; probes have an assignment budget (an aborted probe teaches
nothing, which is sound).  Decisions (K, value) are saved so a later run can replay them.
Usage: python lazy2.py n W budget1,budget2,... maxseconds
"""
import sys, time, pickle, os
from array import array
from canon import canon_aut, decode, pair_list

class Conflict(Exception):
    pass
class Abort(Exception):
    pass

MASK = (1 << 20) - 1

class Engine:
    def __init__(self, n, s, info):
        self.n = n; self.s = s
        self.P = pair_list(n)
        self.info = info          # code -> (aut, codes array, w bytes, auts array)
        self.val = {}
        self.cnt = {}             # code -> c0 | c1 << 20
        self.trail = []
        self.processed = 0
        self.limit = 10 ** 9
        self.budget = 10 ** 12
        self.deadline = 1e18
        self.newinfo = 0

    def get_info(self, code):
        I = self.info.get(code)
        if I is None:
            n = self.n
            adj = decode(n, code)
            d = {}
            for (i, j) in self.P:
                adj[i] ^= 1 << j; adj[j] ^= 1 << i
                c, a = canon_aut(n, adj)
                adj[i] ^= 1 << j; adj[j] ^= 1 << i
                e = d.get(c)
                if e is None:
                    d[c] = [1, a]
                else:
                    e[0] += 1
            me = canon_aut(n, adj)
            assert me[0] == code
            ks = list(d.keys())
            I = (me[1], array('q', ks), bytes(d[k][0] for k in ks), array('q', [d[k][1] for k in ks]))
            self.info[code] = I
            self.newinfo += 1
        return I

    def assign(self, g, v):
        u = self.val.get(g)
        if u is not None:
            if u != v:
                raise Conflict
            return
        if g.bit_count() > self.limit:
            return
        self.val[g] = v
        self.trail.append(g)
        if len(self.trail) > self.budget:
            raise Abort

    def propagate(self):
        s = self.s; val = self.val; cnt = self.cnt; info = self.info
        k = 0
        while self.processed < len(self.trail):
            k += 1
            if (k & 255) == 0 and time.time() > self.deadline:
                raise Abort
            h = self.trail[self.processed]
            v = val[h]
            ah, codes, ws, auts = self.get_info(h)
            sh = 20 * v
            for g, w, ag in zip(codes, ws, auts):
                cnt[g] = cnt.get(g, 0) + ((w * ag // ah) << sh)
            self.processed += 1
            c = cnt.get(h, 0)
            D = (c >> 20) if v == 0 else (c & MASK)
            if D > s:
                raise Conflict
            for g, w in zip(codes, ws):
                if D + w > s and g not in val:
                    self.assign(g, v)
            for g in codes:
                cg = cnt[g]
                u = val.get(g)
                if u is None:
                    c0 = cg & MASK; c1 = cg >> 20
                    if c0 > s and c1 > s:
                        raise Conflict
                    if c1 > s:
                        self.assign(g, 1)
                    elif c0 > s:
                        self.assign(g, 0)
                elif u != v:
                    Dg = (cg >> 20) if u == 0 else (cg & MASK)
                    if Dg > s:
                        raise Conflict
                    Ig = info.get(g)
                    if Ig is not None:
                        for g2, w2 in zip(Ig[1], Ig[2]):
                            if Dg + w2 > s and g2 not in val:
                                self.assign(g2, u)

    def undo(self, mark):
        val = self.val; cnt = self.cnt; info = self.info
        while len(self.trail) > mark:
            h = self.trail.pop()
            if len(self.trail) < self.processed:
                self.processed -= 1
                sh = 20 * val[h]
                ah, codes, ws, auts = info[h]
                for g, w, ag in zip(codes, ws, auts):
                    c = cnt[g] - ((w * ag // ah) << sh)
                    if c:
                        cnt[g] = c
                    else:
                        del cnt[g]
            del val[h]
        self.processed = min(self.processed, len(self.trail))

    def run(self, g, v, limit, budget, keep):
        """assign g := v, propagate.  Returns 'ok', 'conflict' or 'abort'.  State restored
        unless keep and result is ok."""
        mark = len(self.trail)
        assert self.processed == mark
        self.limit = limit; self.budget = mark + budget
        try:
            self.assign(g, v)
            self.propagate()
            res = 'ok'
        except Conflict:
            res = 'conflict'
        except Abort:
            res = 'abort'
        size = len(self.trail) - mark
        if not (keep and res == 'ok'):
            self.undo(mark)
        return res, size

def low_classes(n, L):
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

def save(obj, f):
    tmp = f + '.tmp'
    with open(tmp, 'wb') as fh:
        pickle.dump(obj, fh, protocol=pickle.HIGHEST_PROTOCOL)
    os.replace(tmp, f)

def main():
    n = int(sys.argv[1]); W = int(sys.argv[2])
    budgets = [int(x) for x in sys.argv[3].split(',')]
    maxsec = float(sys.argv[4])
    s = n - 2
    t0 = time.time()
    cachef = f'lazy2cache_n{n}.pkl'; decf = f'lazy2dec_n{n}_W{W}.pkl'
    info = {}
    if os.path.exists(cachef):
        with open(cachef, 'rb') as fh:
            info = pickle.load(fh)
    decisions = []
    if os.path.exists(decf):
        with open(decf, 'rb') as fh:
            decisions = pickle.load(fh)
    print(f'n={n} W={W}: loaded {len(info)} infos, {len(decisions)} decisions ({time.time()-t0:.0f}s)', flush=True)
    E = Engine(n, s, info)
    E.deadline = t0 + maxsec
    lastsave = [time.time(), 0]
    def maybe_save(force=False):
        if E.newinfo - lastsave[1] > 0 and (force or time.time() - lastsave[0] > 150):
            save(E.info, cachef); save(decisions, decf)
            lastsave[0] = time.time(); lastsave[1] = E.newinfo
            print(f'   [saved cache {len(E.info)} infos]', flush=True)
    levels = low_classes(n, n - 2)
    low = [c for L in levels for c in L]
    print('classes with <= n-2 edges:', len(low), [len(L) for L in levels], flush=True)
    E.deadline = 1e18
    r, _ = E.run(0, 0, W, 10 ** 12, True); assert r == 'ok'
    for (K, v) in decisions:            # replay saved permanent decisions (each was justified
        if K in E.val:                  # by a refuted probe of the opposite value)
            assert E.val[K] == v; continue
        r, _ = E.run(K, v, W, 10 ** 12, True); assert r == 'ok'
    print(f'replayed; permanent {len(E.trail)} ({time.time()-t0:.0f}s)', flush=True)
    E.deadline = t0 + maxsec
    timeout = False
    for bi, budget in enumerate(budgets):
        changed = True
        while changed and not timeout:
            changed = False
            for K in low:
                if K in E.val:
                    continue
                if time.time() > E.deadline:
                    timeout = True; break
                n0 = E.newinfo
                outcome = 'stuck'
                for v in (1, 0):
                    r, size = E.run(K, v, 10 ** 9, budget, False)
                    if r == 'abort':
                        outcome = 'abort'
                        if time.time() > E.deadline: timeout = True
                        break
                    if r == 'conflict':
                        E.deadline = 1e18
                        r2, _ = E.run(K, 1 - v, W, 10 ** 12, True)
                        E.deadline = t0 + maxsec
                        assert r2 == 'ok', 'top-level contradiction'
                        decisions.append((K, 1 - v))
                        outcome = f'refuted K={v} -> {1-v}'
                        changed = True
                        break
                print(f'budget {budget} level {K.bit_count()} K={K}: {outcome} (trail {size}) | new infos '
                      f'{E.newinfo-n0}, cache {len(E.info)}, permanent {len(E.trail)}, t={time.time()-t0:.0f}s',
                      flush=True)
                maybe_save()
                if timeout: break
        if timeout: break
    bad = [K for K in low if E.val.get(K) != 0]
    maybe_save(force=True)
    save(decisions, decf)
    print(f'RESULT n={n} W={W}: low classes not forced 0: {len(bad)} / {len(low)}; timeout={timeout}; '
          f'cache {len(E.info)}; decisions {len(decisions)}; t={time.time()-t0:.0f}s', flush=True)
    for K in bad[:50]:
        print('  unresolved:', K.bit_count(), K, E.val.get(K))

if __name__ == '__main__':
    main()
