"""lazy2.Engine with codes stored as Python tuples (canonical codes exceed 64 bits for n >= 12).
Same rules and code paths otherwise (subclass overriding get_info only)."""
from array import array
from lazy2 import Engine as E2, Conflict, Abort
from canon import canon_aut, decode

class Engine(E2):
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
            I = (me[1], tuple(ks), bytes(d[k][0] for k in ks), tuple(d[k][1] for k in ks))
            self.info[code] = I
            self.newinfo += 1
        return I
