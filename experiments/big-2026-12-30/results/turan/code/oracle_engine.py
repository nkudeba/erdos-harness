"""lazy4.Engine plus an oracle of known facts: every class g touched by propagation for which
oracle(g) is not None is assigned that value (as a hypothesis of the scenario) before the rules
are applied.  Soundness: a contradiction derived is a contradiction with (constraints + oracle facts
+ assignments)."""
import time
from lazy4 import Engine, Conflict, Abort, MASK
from canon import decode

class OEngine(Engine):
    def __init__(self, n, s, info, oracle, pool=None):
        super().__init__(n, s, info, pool)
        self.oracle = oracle

    def propagate(self):
        s = self.s; val = self.val; cnt = self.cnt; info = self.info; oracle = self.oracle
        k = 0
        while self.processed < len(self.trail):
            k += 1
            if (k & 127) == 0 and time.time() > self.deadline:
                raise Abort
            h = self.trail[self.processed]
            v = val[h]
            codes, fw, rv = self.get_info(h)
            for g in codes:
                if g not in val:
                    o = oracle(g)
                    if o is not None:
                        self.assign(g, o)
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

def niso_oracle(n, tmin, value=0):
    """oracle: classes with >= tmin isolated vertices have the given value."""
    memo = {}
    def oracle(g):
        r = memo.get(g, -1)
        if r == -1:
            t = sum(1 for a in decode(n, g) if a == 0)
            r = value if t >= tmin else None
            if len(memo) < 5_000_000:
                memo[g] = r
        return r
    return oracle
