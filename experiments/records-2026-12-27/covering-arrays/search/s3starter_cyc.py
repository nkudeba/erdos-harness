"""Like s3starter_sat.py, but the starter is prescribed to be invariant under Z_m acting on rows (shift) and on columns:
b column orbits of length m (column (o,c) at row r equals column (o,0) at row r-c) plus f in {0,1} constant columns.
k = b*m + f.  usage: s3starter_cyc.py m b f v seconds out.json"""
import sys, json, itertools, time, threading
from pysat.solvers import Solver
m, b, f, v, secs, out = map(str, sys.argv[1:7]); m, b, f, v, secs = int(m), int(b), int(f), int(v), float(secs)
k = b * m + f
cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
G = [[[new() for s in range(v)] for r in range(m)] for o in range(b)]   # generator columns
def X(r, c):
    if c < b * m:
        o, sh = divmod(c, m)
        return G[o][(r - sh) % m]
    return None  # constant column, symbol 0
cls = []
for o in range(b):
    for r in range(m):
        cls.append([G[o][r][s] for s in range(v)])
        for s, t in itertools.combinations(range(v), 2):
            cls.append([-G[o][r][s], -G[o][r][t]])
TRUE = new(); cls.append([TRUE])
def lit(r, c, s):
    x = X(r, c)
    if x is None:
        return TRUE if s == 0 else -TRUE
    return x[s]
E = {}
for r in range(m):
    for i, j in itertools.combinations(range(k), 2):
        e = new(); E[r, i, j] = e
        for s in range(v):
            cls.append([-e, -lit(r, i, s), lit(r, j, s)])
            cls.append([e, -lit(r, i, s), -lit(r, j, s)])
for i, j, l in itertools.combinations(range(k), 3):
    # by the cyclic symmetry it suffices to impose triples whose first generator-column index has shift 0, but all is fine
    for typ in range(4):
        ys = []
        for r in range(m):
            y = new(); ys.append(y)
            eij, eil, ejl = E[r, i, j], E[r, i, l], E[r, j, l]
            lits = [[-eij, -eil, -ejl], [eij, -eil], [eil, -eij], [ejl, -eij]][typ]
            for L in lits: cls.append([-y, L])
        cls.append(ys)
# symmetry: relabel symbols globally -> G[0][0] = 0
cls.append([G[0][0][0]])
t0 = time.time()
with Solver(name="cadical153", bootstrap_with=cls) as S:
    timer = threading.Timer(secs, S.interrupt); timer.start()
    res = S.solve_limited(expect_interrupt=True); timer.cancel()
    dt = time.time() - t0
    if res is True:
        model = set(l for l in S.get_model() if l > 0)
        A = [[(next(s for s in range(v) if X(r, c)[s] in model) if X(r, c) else 0) for c in range(k)] for r in range(m)]
        json.dump({"m": m, "k": k, "v": v, "starter": A, "structure": f"Z_{m} cyclic, {b} orbits + {f} constant"}, open(out, "w"))
        print("SAT", m, b, f, "k=", k, f"{dt:.1f}s", flush=True)
    elif res is False:
        print("UNSAT", m, b, f, "k=", k, f"{dt:.1f}s", flush=True)
    else:
        print("UNKNOWN", m, b, f, "k=", k, f"{dt:.1f}s", flush=True)
