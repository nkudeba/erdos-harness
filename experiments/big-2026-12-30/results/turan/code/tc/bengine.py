"""OEngine with a per-class sensitivity bound sb(g) <= s (constraint at g: #sensitive weight <= sb(g)).
Identical to oracle_engine.OEngine.propagate except that every comparison with s at class x uses sb(x)."""
import time
from lazy4 import Conflict, Abort, MASK
from oracle_engine import OEngine

class BEngine(OEngine):
    def __init__(self, n, s, info, oracle, sbound, pool=None):
        super().__init__(n, s, info, oracle, pool)
        self.sbound = sbound

    def propagate(self):
        sb = self.sbound; val = self.val; cnt = self.cnt; info = self.info; oracle = self.oracle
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
            sh_ = sb(h)
            D = (c >> 20) if v == 0 else (c & MASK)
            if D > sh_:
                raise Conflict
            for g, w in zip(codes, fw):
                if D + w > sh_ and g not in val:
                    self.assign(g, v)
            for g in codes:
                cg = cnt[g]
                u = val.get(g)
                sg = sb(g)
                if u is None:
                    c0 = cg & MASK; c1 = cg >> 20
                    if c0 > sg and c1 > sg:
                        raise Conflict
                    if c1 > sg:
                        self.assign(g, 1)
                    elif c0 > sg:
                        self.assign(g, 0)
                elif u != v:
                    Dg = (cg >> 20) if u == 0 else (cg & MASK)
                    if Dg > sg:
                        raise Conflict
                    Ig = info.get(g)
                    if Ig is not None:
                        for g2, w2 in zip(Ig[0], Ig[1]):
                            if Dg + w2 > sg and g2 not in val:
                                self.assign(g2, u)
