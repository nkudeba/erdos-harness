"""SAT search for a 'partition-type starter': an m x k array over v symbols in which every 3 columns show, in some row,
each of the 4 equality types (all distinct; c1=c2!=c3; c1=c3!=c2; c2=c3!=c1).  Developed under a sharply 3-transitive
group G on the v symbols (S3 for v=3, PGL(2,3) for v=4) plus v constant rows it is a CA(m|G|+v; 3, k, v).
usage: s3starter_sat.py m k v seconds out.json"""
import sys, json, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc
m, k, v, secs, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
X = [[[new() for s in range(v)] for c in range(k)] for r in range(m)]
cls = []
for r in range(m):
    for c in range(k):
        cls.append([X[r][c][s] for s in range(v)])
        for s, t in itertools.combinations(range(v), 2):
            cls.append([-X[r][c][s], -X[r][c][t]])
E = {}
for r in range(m):
    for i, j in itertools.combinations(range(k), 2):
        e = new(); E[r, i, j] = e
        for s in range(v):
            cls.append([-e, -X[r][i][s], X[r][j][s]])
            cls.append([e, -X[r][i][s], -X[r][j][s]])
for i, j, l in itertools.combinations(range(k), 3):
    for typ in range(4):
        ys = []
        for r in range(m):
            y = new(); ys.append(y)
            eij, eil, ejl = E[r, i, j], E[r, i, l], E[r, j, l]
            if typ == 0: lits = [-eij, -eil, -ejl]
            elif typ == 1: lits = [eij, -eil]
            elif typ == 2: lits = [eil, -eij]
            else: lits = [ejl, -eij]
            for L in lits: cls.append([-y, L])
        cls.append(ys)
# symmetry breaking: each row may be relabelled by G independently -> column 0 all zero, column 1 in {0,1};
# rows may be permuted -> column 1 non-decreasing
for r in range(m):
    cls.append([X[r][0][0]])
    for s in range(2, v): cls.append([-X[r][1][s]])
for r in range(m - 1):
    cls.append([-X[r][1][1], X[r + 1][1][1]])
t0 = time.time()
with Solver(name="cadical153", bootstrap_with=cls) as S:
    # time limit via interrupt
    import threading
    timer = threading.Timer(secs, S.interrupt); timer.start()
    res = S.solve_limited(expect_interrupt=True)
    timer.cancel()
    dt = time.time() - t0
    if res is True:
        model = set(l for l in S.get_model() if l > 0)
        A = [[next(s for s in range(v) if X[r][c][s] in model) for c in range(k)] for r in range(m)]
        json.dump({"m": m, "k": k, "v": v, "starter": A}, open(out, "w"))
        print("SAT", m, k, v, f"{dt:.1f}s", flush=True)
    elif res is False:
        print("UNSAT", m, k, v, f"{dt:.1f}s (with symmetry breaking)", flush=True)
    else:
        print("UNKNOWN", m, k, v, f"{dt:.1f}s", flush=True)
