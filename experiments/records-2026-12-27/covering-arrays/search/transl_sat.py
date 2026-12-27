"""SAT search for a translation starter: an m x k array over an abelian group H of order v (Z_v, or Z_2^2 when
v = 4 and the flag 'klein' is given) such that every 3 columns i<j<l show, in some row, every pair of differences
(x_j - x_i, x_l - x_i) in H^2.  Developing every row by the v translations gives a CA(v*m; 3, k, v).
usage: transl_sat.py m k v seconds out.json [klein]"""
import sys, json, itertools, time, threading
from pysat.solvers import Solver
m, k, v, secs, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
klein = len(sys.argv) > 6 and sys.argv[6] == "klein"
if klein:
    assert v == 4
    sub = lambda a, b: a ^ b
else:
    sub = lambda a, b: (a - b) % v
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
# D[r,i,j,d] <-> x_rj - x_ri = d
D = {}
for r in range(m):
    for i, j in itertools.combinations(range(k), 2):
        ds = [new() for d in range(v)]
        for d in range(v):
            D[r, i, j, d] = ds[d]
        for a in range(v):
            for bb in range(v):
                d = sub(bb, a)
                cls.append([-X[r][i][a], -X[r][j][bb], ds[d]])
        # at most one difference (implied, but helps)
        for d, e in itertools.combinations(range(v), 2):
            cls.append([-ds[d], -ds[e]])
for i, j, l in itertools.combinations(range(k), 3):
    for d1 in range(v):
        for d2 in range(v):
            ys = []
            for r in range(m):
                y = new(); ys.append(y)
                cls.append([-y, D[r, i, j, d1]]); cls.append([-y, D[r, i, l, d2]])
            cls.append(ys)
# symmetry breaking: translate each row so column 0 is 0; sort rows by column 1 (non-decreasing)
for r in range(m):
    cls.append([X[r][0][0]])
for r in range(m - 1):
    for a in range(v):
        # x_{r,1} >= a  ->  x_{r+1,1} >= a
        cls.append([-X[r][1][a]] + [X[r + 1][1][b] for b in range(a, v)])
t0 = time.time()
with Solver(name="cadical153", bootstrap_with=cls) as S:
    timer = threading.Timer(secs, S.interrupt); timer.start()
    res = S.solve_limited(expect_interrupt=True); timer.cancel()
    dt = time.time() - t0
    tag = "klein" if klein else f"Z{v}"
    if res is True:
        model = set(l for l in S.get_model() if l > 0)
        A = [[next(s for s in range(v) if X[r][c][s] in model) for c in range(k)] for r in range(m)]
        json.dump({"m": m, "k": k, "v": v, "group": tag, "starter": A}, open(out, "w"))
        print("SAT", tag, m, k, "N=", v * m, f"{dt:.1f}s", flush=True)
    else:
        print("UNSAT" if res is False else "UNKNOWN", tag, m, k, "N=", v * m, f"{dt:.1f}s", flush=True)
