"""Partition-type starter (see s3starter_sat.py) with a prescribed cyclic automorphism.
Rows: Z_n plus fr fixed rows.  Columns: b orbits (o, c), c in Z_n, plus fc fixed columns.
  row r in Z_n, column (o,c):  g_o[(r - c) mod n]        row r in Z_n, fixed column j: w_j
  fixed row i, column (o,c):   h_{o,i}                   fixed row i, fixed column j: z_{i,j}
m = n + fr starter rows, k = b n + fc columns; developed under S_v (+ v constant rows) it is a CA(m v!/(v-3)! + v; 3, k, v)
for v = 3, 4.  usage: cyc_starter.py n fr b fc v out.json   (stop it with an outer timeout)"""
import sys, json, itertools, time
from pysat.solvers import Solver
n, fr, b, fc, v = map(int, sys.argv[1:6]); out = sys.argv[6]
m, k = n + fr, b * n + fc
cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
def var(): return [new() for s in range(v)]
g = [[var() for x in range(n)] for o in range(b)]
h = [[var() for i in range(fr)] for o in range(b)]
w = [var() for j in range(fc)]
z = [[var() for j in range(fc)] for i in range(fr)]
cls = []
for vs in [x for o in g for x in o] + [x for o in h for x in o] + w + [x for i in z for x in i]:
    cls.append(vs)
    for a, c in itertools.combinations(vs, 2): cls.append([-a, -c])
def X(r, c):
    if c < b * n:
        o, sh = divmod(c, n)
        return g[o][(r - sh) % n] if r < n else h[o][r - n]
    j = c - b * n
    return w[j] if r < n else z[r - n][j]
E = {}
for r in range(m):
    for i, j in itertools.combinations(range(k), 2):
        e = new(); E[r, i, j] = e
        for s in range(v):
            cls.append([-e, -X(r, i)[s], X(r, j)[s]])
            cls.append([e, -X(r, i)[s], -X(r, j)[s]])
def rep(S):
    """keep one triple per orbit of the column shift (orbit columns shifted by 1, fixed columns fixed)"""
    best = None
    for d in range(n):
        T = tuple(sorted((c // n * n + (c % n + d) % n) if c < b * n else c for c in S))
        if best is None or T < best: best = T
    return best == tuple(S)
ntrip = 0
for S in itertools.combinations(range(k), 3):
    if not rep(S): continue
    ntrip += 1
    i, j, l = S
    for typ in range(4):
        ys = []
        for r in range(m):
            y = new(); ys.append(y)
            eij, eil, ejl = E[r, i, j], E[r, i, l], E[r, j, l]
            for L in [[-eij, -eil, -ejl], [eij, -eil], [eil, -eij], [ejl, -eij]][typ]: cls.append([-y, L])
        cls.append(ys)
cls.append([g[0][0][0]])
t0 = time.time()
print(f"n={n} fr={fr} b={b} fc={fc} v={v}: m={m} k={k} N={m*{3:6,4:24}[v]+v}, {ntrip} triple orbits, {cnt[0]} vars, {len(cls)} clauses", flush=True)
with Solver(name="cadical153", bootstrap_with=cls) as So:
    res = So.solve()
    dt = time.time() - t0
    if res:
        M = set(l for l in So.get_model() if l > 0)
        A = [[next(s for s in range(v) if X(r, c)[s] in M) for c in range(k)] for r in range(m)]
        json.dump({"m": m, "k": k, "v": v, "starter": A, "structure": f"Z_{n} cyclic: {fr} fixed rows, {b} column orbits, {fc} fixed columns"}, open(out, "w"))
        print("SAT", f"m={m} k={k} v={v}", f"{dt:.1f}s", flush=True)
    else:
        print("UNSAT", f"m={m} k={k} v={v}", f"{dt:.1f}s", flush=True)
