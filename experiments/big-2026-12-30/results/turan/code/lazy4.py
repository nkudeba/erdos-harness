"""Lazy propagation engine, version 4: same rules as lazy2.Engine (see its docstring), with
 - compact info: code -> (codes array('q'), fw bytes, rv bytes) where for neighbour g of h
   fw = w(h,g) = #pairs e with h^e ~ g and rv = w(g,h) = w(h,g)|Aut g|/|Aut h| (double counting,
   computed once at creation from exact automorphism group orders);
 - optional batched parallel computation of missing infos (multiprocessing pool).
Neighbour codes are stored in array('q') for n <= 11 and in tuples for n >= 12 (codes > 63 bits).
Rules (s = sensitivity bound):
 at assigned h (value v): D = weight of assigned neighbours with value != v (counted at h);
   D > s -> conflict; unassigned neighbour g with D + w(h,g) > s -> g := v.
 at unassigned g: assigned neighbours with value 1 (0) weigh > s -> g := 1 (0); both -> conflict.
"""
import time
from array import array
from canon import canon_aut, decode, pair_list

class Conflict(Exception):
    pass
class Abort(Exception):
    pass

MASK = (1 << 20) - 1
_N = None
_P = None

def compute_info(code, n=None):
    global _N, _P
    if n is not None and _N != n:
        _N = n; _P = pair_list(n)
    n = _N
    adj = decode(n, code)
    d = {}
    for (i, j) in _P:
        adj[i] ^= 1 << j; adj[j] ^= 1 << i
        c, a = canon_aut(n, adj)
        adj[i] ^= 1 << j; adj[j] ^= 1 << i
        e = d.get(c)
        if e is None:
            d[c] = [1, a]
        else:
            e[0] += 1
    me, ah = canon_aut(n, adj)
    assert me == code
    ks = list(d.keys())
    fw = bytes(d[k][0] for k in ks)
    rvl = []
    for k in ks:
        w, ag = d[k]
        x = w * ag
        assert x % ah == 0
        rvl.append(x // ah)
    return code, (array('q', ks) if n <= 11 else tuple(ks)), fw, bytes(rvl)

def _init_worker(n):
    global _N, _P
    _N = n; _P = pair_list(n)

def _work(code):
    return compute_info(code)

class Engine:
    def __init__(self, n, s, info, pool=None, batch=192):
        self.n = n; self.s = s
        self.info = info
        self.val = {}
        self.cnt = {}
        self.trail = []
        self.processed = 0
        self.limit = 10 ** 9
        self.budget = 10 ** 12
        self.deadline = 1e18
        self.newinfo = 0
        self.pool = pool; self.batch = batch
        compute_info(0, n)  # set module globals for the serial path

    def get_info(self, code):
        I = self.info.get(code)
        if I is None:
            if self.pool is not None:
                self._prefetch()
                I = self.info.get(code)
            if I is None:
                _, a, b, c = compute_info(code)
                I = (a, b, c); self.info[code] = I; self.newinfo += 1
        return I

    def _prefetch(self):
        info = self.info
        need = []
        for h in self.trail[self.processed:self.processed + 4 * self.batch]:
            if h not in info:
                need.append(h)
                if len(need) >= self.batch:
                    break
        if len(need) < 8:
            return
        for code, a, b, c in self.pool.imap_unordered(_work, need, chunksize=4):
            if code not in info:
                info[code] = (a, b, c); self.newinfo += 1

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
            if (k & 127) == 0 and time.time() > self.deadline:
                raise Abort
            h = self.trail[self.processed]
            v = val[h]
            codes, fw, rv = self.get_info(h)
            sh = 20 * v
            for g, r in zip(codes, rv):
                cnt[g] = cnt.get(g, 0) + (r << sh)
            self.processed += 1
            c = cnt.get(h, 0)
            D = (c >> 20) if v == 0 else (c & MASK)
            if D > s:
                raise Conflict
            for g, w in zip(codes, fw):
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
                        for g2, w2 in zip(Ig[0], Ig[1]):
                            if Dg + w2 > s and g2 not in val:
                                self.assign(g2, u)

    def undo(self, mark):
        val = self.val; cnt = self.cnt; info = self.info
        while len(self.trail) > mark:
            h = self.trail.pop()
            if len(self.trail) < self.processed:
                self.processed -= 1
                sh = 20 * val[h]
                codes, fw, rv = info[h]
                for g, r in zip(codes, rv):
                    c = cnt[g] - (r << sh)
                    if c:
                        cnt[g] = c
                    else:
                        del cnt[g]
            del val[h]
        self.processed = min(self.processed, len(self.trail))

    def run(self, g, v, limit, budget, keep):
        """assign g := v and propagate; returns ('ok'|'conflict'|'abort', size).
        The state is restored unless keep and the result is ok."""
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

    def run_many(self, assigns, limit, budget, keep):
        """assign several (g, v) and propagate (used for case splits)."""
        mark = len(self.trail)
        assert self.processed == mark
        self.limit = limit; self.budget = mark + budget
        try:
            for g, v in assigns:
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
