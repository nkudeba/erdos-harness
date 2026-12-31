"""Oracle scenarios "f0 = X": for f on n vertices with s(f) <= S, hypothesis
    f(H + K1) = X(H) for every graph H on n-1 vertices,
where X is one of the (n-1)-vertex properties
    A = [Delta = n-2], B = [delta >= 1], C = [delta >= 1 and Delta <= n-3]
(i.e. f restricted to graphs with an isolated vertex is the lift of X).  For g on n vertices with an
isolated vertex, H = g minus one isolated vertex, so (degrees of H = degrees of g minus one zero):
    A(H) = [g has a vertex of degree n-2],  B(H) = [g has exactly one isolated vertex],
    C(H) = [exactly one isolated vertex and max degree <= n-3].
The scenario is refuted if propagation (lazy4 rules + oracle values on touched classes) reaches a
contradiction; then no f with s(f) <= S has f0 = X.  Seeds: the empty graph and one oracle-positive
class, both assigned their oracle values.
Usage: python tc/lift_oracle.py n S X maxsec [limit] [budget]"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from oracle_engine import OEngine
from lazy4 import Conflict, Abort
from canon import decode, canon
from cache4 import load_cache, save_cache
from memutil import mem

def lift_oracle(n, X):
    memo = {}
    def oracle(g):
        r = memo.get(g, -1)
        if r == -1:
            d = [a.bit_count() for a in decode(n, g)]
            t = d.count(0)
            if t == 0:
                r = None
            elif X == 'Z':
                r = 0
            elif X == 'A':
                r = int(max(d) == n - 2)
            elif X == 'B':
                r = int(t == 1)
            else:
                r = int(t == 1 and max(d) <= n - 3)
            if len(memo) < 3_000_000:
                memo[g] = r
        return r
    return oracle

def code_of(n, edges):
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j; adj[j] |= 1 << i
    return canon(n, adj)

def main():
    n = int(sys.argv[1]); S = int(sys.argv[2]); X = sys.argv[3]; maxsec = float(sys.argv[4])
    args = [a for a in sys.argv if not a.startswith('--')]
    limit = int(args[5]) if len(args) > 5 else 10 ** 9
    budget = int(args[6]) if len(args) > 6 else 10 ** 7
    t0 = time.time()
    info = {} if '--nocache' in sys.argv else load_cache(n); n0 = len(info)
    orc = lift_oracle(n, X)
    E = OEngine(n, S, info, orc)
    E.deadline = t0 + maxsec
    # seeds: empty graph, and an oracle-positive class
    if X == 'Z':
        pos = None
    elif X == 'A':
        pos = code_of(n, [(0, j) for j in range(1, n - 1)])          # K_{1,n-2} + K1
    else:
        m = n - 1                                                      # spanning graph of n-1 vertices, Delta <= 2
        pos = code_of(n, [(i, i + 1) for i in range(0, m - 1, 2)] + ([(m - 3, m - 1)] if m % 2 else []))
    seeds = [(0, 0)] + ([(pos, 1)] if pos is not None else [])
    assert all(orc(g) == v for g, v in seeds)
    res, size = E.run_many(seeds, limit, budget, True)
    print(f'n={n} S={S} X={X}: {res} after {size} assignments; infos {n0} -> {len(info)} '
          f'({time.time()-t0:.0f}s) mem {mem()}', flush=True)
    if len(info) > n0 + 1000 and '--save' in sys.argv:
        save_cache(n, info)

if __name__ == '__main__':
    main()
