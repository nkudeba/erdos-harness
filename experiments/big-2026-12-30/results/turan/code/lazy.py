"""Lazy (on-demand) propagation engine on isomorphism classes, keyed by canonical codes.
No global enumeration: the neighbour list of a class is computed (and cached) only when the
class gets a value.  Weights seen from an unassigned class g are obtained from the assigned
neighbour h via  w(g,h) = w(h,g) * |Aut g| / |Aut h|  (double counting of labelled pairs).

Rules (all sound consequences of s(f,G) <= s for every G):
  at an assigned class h with value v: D = weight of assigned neighbours with value != v;
     D > s -> conflict;  unassigned neighbour g with D + w(h,g) > s  -> g := v
  at an unassigned class g: weight of assigned neighbours with value 1 (resp. 0) > s -> g := 1
     (resp. 0); both > s -> conflict.
Procedure (level-ordered failed-literal probing):
  f(empty) := 0.  Repeat passes over the classes with <= n-2 edges (by edge count): for an
  unassigned K, assume K = 1 and propagate (no level limit); on conflict K := 0 permanently.
  Permanent consequences are only recorded for classes with <= W edges (a sound restriction).
  If all classes with <= n-2 edges end up 0, Lemma R gives f == 0.
Usage: python lazy.py n W [maxseconds]
"""
import sys, time, pickle, os
from canon import canon_aut, decode, pair_list

class Conflict(Exception):
    pass

class Engine:
    def __init__(self, n, s, info=None):
        self.n = n; self.s = s
        self.P = pair_list(n)
        self.info = info if info is not None else {}
        self.val = {}
        self.cnt = {}
        self.trail = []
        self.processed = 0      # trail[:processed] have contributed to counters
        self.limit = 10 ** 9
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
                if c in d:
                    d[c][0] += 1
                else:
                    d[c] = [1, a]
            me = canon_aut(n, adj)
            assert me[0] == code
            I = (me[1], tuple((c, w, a) for c, (w, a) in d.items()))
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

    def propagate(self):
        s = self.s; val = self.val; cnt = self.cnt
        while self.processed < len(self.trail):
            h = self.trail[self.processed]
            v = val[h]
            ah, nbrs = self.get_info(h)
            # 1. counters of neighbours (atomic)
            for g, w, ag in nbrs:
                wg = w * ag // ah
                c = cnt.get(g)
                if c is None:
                    c = cnt[g] = [0, 0]
                c[v] += wg
            self.processed += 1
            # 2. constraint at h
            c = cnt.get(h, (0, 0))
            D = c[1 - v]
            if D > s:
                raise Conflict
            for g, w, ag in nbrs:
                if g not in val and D + w > s:
                    self.assign(g, v)
            # 3. constraints at neighbours
            for g, w, ag in nbrs:
                cg = cnt[g]
                u = val.get(g)
                if u is None:
                    if cg[0] > s and cg[1] > s:
                        raise Conflict
                    if cg[1] > s:
                        self.assign(g, 1)
                    elif cg[0] > s:
                        self.assign(g, 0)
                elif u != v:
                    Dg = cg[1 - u]
                    if Dg > s:
                        raise Conflict
                    # g is assigned; if processed we know its list, else it will be checked later
                    if g in self.info:
                        for g2, w2, a2 in self.info[g][1]:
                            if g2 not in val and Dg + w2 > s:
                                self.assign(g2, u)

    def undo(self, mark):
        val = self.val; cnt = self.cnt
        while len(self.trail) > mark:
            h = self.trail.pop()
            if len(self.trail) < self.processed:      # h had been processed
                self.processed -= 1
                v = val[h]
                ah, nbrs = self.info[h]
                for g, w, ag in nbrs:
                    c = cnt[g]
                    c[v] -= w * ag // ah
                    if c[0] == 0 and c[1] == 0:
                        del cnt[g]
            del val[h]
        self.processed = min(self.processed, len(self.trail))

    def try_assign(self, g, v, limit):
        """assign g:=v and propagate with the given level limit; True if consistent.
        On conflict the state is restored."""
        mark = len(self.trail)
        assert self.processed == mark
        self.limit = limit
        try:
            self.assign(g, v)
            self.propagate()
            return True
        except Conflict:
            self.undo(mark)
            return False

def low_classes(n, L):
    """all canonical codes of graphs with <= L edges, by level (orderly expansion)."""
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

def probe(E, g, v):
    """assume g := v, propagate without level limit, then restore; True if consistent."""
    mark = len(E.trail)
    assert E.processed == mark
    E.limit = 10 ** 9
    try:
        E.assign(g, v)
        E.propagate()
        ok = True
    except Conflict:
        ok = False
    size = len(E.trail) - mark
    E.undo(mark)
    return ok, size

def save(info, cachef):
    tmp = cachef + '.tmp'
    with open(tmp, 'wb') as fh:
        pickle.dump(info, fh, protocol=pickle.HIGHEST_PROTOCOL)
    os.replace(tmp, cachef)

def main():
    n = int(sys.argv[1]); W = int(sys.argv[2])
    maxsec = float(sys.argv[3]) if len(sys.argv) > 3 else 1e9
    s = n - 2
    t0 = time.time()
    cachef = f'lazycache_n{n}.pkl'
    info = {}
    if os.path.exists(cachef):
        with open(cachef, 'rb') as fh:
            info = pickle.load(fh)
    print(f'n={n} W={W}: loaded {len(info)} cached infos ({time.time()-t0:.0f}s)', flush=True)
    E = Engine(n, s, info)
    levels = low_classes(n, n - 2)
    low = [c for L in levels for c in L]
    print('classes with <= n-2 edges:', len(low), [len(L) for L in levels], flush=True)
    assert E.try_assign(0, 0, W)
    passes = 0; timeout = False; changed = True
    log = []
    while changed and not timeout:
        changed = False; passes += 1
        for K in low:
            if K in E.val:
                continue
            if time.time() - t0 > maxsec:
                timeout = True; break
            n0 = E.newinfo
            for v in (1, 0):
                ok, size = probe(E, K, v)
                if not ok:
                    assert E.try_assign(K, 1 - v, W), 'top-level contradiction'
                    changed = True
                    break
            log.append((passes, K, v if not ok else None, size))
            print(f'pass {passes} level {K.bit_count()} K={K}: ' +
                  (f'K={v} refuted (trail {size}) -> K={1-v}' if not ok else f'stuck (trail {size})') +
                  f' | new infos {E.newinfo-n0}, cache {len(E.info)}, permanent {len(E.trail)}, '
                  f't={time.time()-t0:.0f}s', flush=True)
    bad = [K for K in low if E.val.get(K) != 0]
    print(f'RESULT n={n} W={W}: low classes not forced 0: {len(bad)} / {len(low)}; '
          f'timeout={timeout}; cache {len(E.info)}; t={time.time()-t0:.0f}s', flush=True)
    for K in bad:
        print('  unresolved:', K.bit_count(), K, E.val.get(K))
    if E.newinfo:
        save(E.info, cachef)
    with open(f'lazylog_n{n}_W{W}.pkl', 'wb') as fh:
        pickle.dump({'log': log, 'bad': bad, 'timeout': timeout}, fh)

if __name__ == '__main__':
    main()
