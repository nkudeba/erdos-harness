"""Add p columns and e rows to a covering array of strength t (base kept fixed) by SAT.
Every t-set of columns that contains a new column must be covered by the base rows (with their new entries) or by
the new rows; t-sets of old columns are covered by the base already (checked).
usage: extend_sat.py base.txt t v p e seconds out.txt"""
import sys, itertools, time, threading
from pysat.solvers import Solver
base_path, t, v, p, e, secs, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), sys.argv[7]
B = [list(map(int, l.split())) for l in open(base_path) if l.strip() and not l.startswith("#")]
N, k = len(B), len(B[0])
K = k + p
cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
Z = [[[new() for s in range(v)] for q in range(p)] for r in range(N)]      # new entries of base rows
W = [[[new() for s in range(v)] for c in range(K)] for w in range(e)]      # new rows
cls = []
def onehot(vs):
    cls.append(list(vs))
    for a, b in itertools.combinations(vs, 2): cls.append([-a, -b])
for r in range(N):
    for q in range(p): onehot(Z[r][q])
for w in range(e):
    for c in range(K): onehot(W[w][c])
def cell(r, c, s):
    """literal (or True/False) for base row r, column c having symbol s"""
    if c < k:
        return B[r][c] == s
    return Z[r][c - k][s]
for S in itertools.combinations(range(K), t):
    if max(S) < k: continue
    old = [c for c in S if c < k]
    for tup in itertools.product(range(v), repeat=t):
        clause = []
        sat = False
        for r in range(N):
            if any(B[r][c] != tup[S.index(c)] for c in old): continue
            lits = [Z[r][c - k][tup[S.index(c)]] for c in S if c >= k]
            if len(lits) == 1: clause.append(lits[0])
            else:
                y = new(); clause.append(y)
                for L in lits: cls.append([-y, L])
        for w in range(e):
            y = new(); clause.append(y)
            for idx, c in enumerate(S): cls.append([-y, W[w][c][tup[idx]]])
        cls.append(clause)
t0 = time.time()
with Solver(name="cadical153", bootstrap_with=cls) as So:
    timer = threading.Timer(secs, So.interrupt); timer.start()
    res = So.solve_limited(expect_interrupt=True); timer.cancel()
    dt = time.time() - t0
    if res is True:
        M = set(l for l in So.get_model() if l > 0)
        rows = [B[r] + [next(s for s in range(v) if Z[r][q][s] in M) for q in range(p)] for r in range(N)]
        rows += [[next(s for s in range(v) if W[w][c][s] in M) for c in range(K)] for w in range(e)]
        with open(out, "w") as f:
            f.write(f"# CA({len(rows)};{t},{K},{v}) = base {base_path.split('/')[-1]} + {p} columns + {e} rows (SAT)\n")
            for row in rows: f.write(" ".join(map(str, row)) + "\n")
        print("SAT", f"N={N+e} k={K}", f"{dt:.1f}s", flush=True)
    else:
        print("UNSAT" if res is False else "UNKNOWN", f"N={N+e} k={K}", f"{dt:.1f}s", flush=True)
