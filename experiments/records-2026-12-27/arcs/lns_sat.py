#!/usr/bin/env python3
"""lns_sat.py q r arcfile target secs_per_call total_secs seed [outdir] : exact large-neighbourhood search for an
(target, r)-arc in PG(2,q), q prime, around a given arc S.

One CNF, rebuilt only when the target moves (Glucose 4: pysat's CaDiCaL cannot be interrupted): a variable per point, "at most r on every line" (sequential counter), "at least target points"
(totalizer). Each call keeps most of S by assumptions and lets CaDiCaL choose everything else exactly: the freed points
of S are those on a few random lines, or a random subset; their number d cycles through 20..110. SAT gives a better
arc (written to outdir and adopted as the new S, and the target goes up by one); UNSAT proves that no (target, r)-arc
contains the kept part K (counted, not stored); UNKNOWN = the call ran out of time."""
import sys, time, random, os, threading
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

q, r, fn, target = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4])
per, total, seed = int(sys.argv[5]), float(sys.argv[6]), int(sys.argv[7])
outdir = sys.argv[8] if len(sys.argv) > 8 else "."
rng = random.Random(seed)
INV = [0] + [pow(a, q - 2, q) for a in range(1, q)]
def norm(v):
    for c in v:
        if c % q:
            i = INV[c % q]; return tuple((i * x) % q for x in v)
pts = sorted({norm((x, y, z)) for x in range(q) for y in range(q) for z in range(q)} - {None})
idx = {p: i for i, p in enumerate(pts)}
lines = [[idx[p] for p in pts if (L[0] * p[0] + L[1] * p[1] + L[2] * p[2]) % q == 0] for L in pts]
S = set()
for l in open(fn):
    l = l.split("#", 1)[0].split()
    if l: S.add(idx[norm(tuple(int(t) for t in l))])
assert max(sum(p in S for p in L) for L in lines) <= r, "start is not an (n,r)-arc"
print("start n=%d target=%d" % (len(S), target), flush=True)

def build(tgt):
    pool = IDPool(start_from=len(pts) + 1); cnf = CNF()
    for L in lines:
        cnf.extend(CardEnc.atmost(lits=[p + 1 for p in L], bound=r, vpool=pool, encoding=EncType.seqcounter).clauses)
    cnf.extend(CardEnc.atleast(lits=[p + 1 for p in range(len(pts))], bound=tgt, vpool=pool, encoding=EncType.totalizer).clauses)
    s = Solver(name=os.environ.get("LNS_SOLVER", "glucose4"), bootstrap_with=cnf.clauses)
    return s

s = build(target)
t0 = time.time(); calls = sat = unsat = unk = 0
ds = [int(x) for x in os.environ.get("LNS_DS", "20,35,50,65,80,95,110").split(",")]
while time.time() - t0 < total:
    d = ds[calls % len(ds)]; mode = "lines" if calls % 2 == 0 else "random"
    Sl = sorted(S)
    if mode == "random":
        D = set(rng.sample(Sl, min(d, len(Sl))))
    else:
        D = set()
        while len(D) < d:
            D |= {p for p in lines[rng.randrange(len(lines))] if p in S}
    K = [p + 1 for p in Sl if p not in D]
    calls += 1
    t1 = time.time()
    timer = threading.Timer(per, s.interrupt); timer.start()   # a SIGALRM handler would wait for the C call to return
    res = s.solve_limited(assumptions=K, expect_interrupt=True)
    timer.cancel()
    s.clear_interrupt()
    if res is True:
        m = s.get_model()
        S2 = {i for i in range(len(pts)) if m[i] > 0}
        worst = max(sum(p in S2 for p in L) for L in lines)
        sat += 1
        out = os.path.join(outdir, "lns_q%d_r%d_n%d_s%d.txt" % (q, r, len(S2), seed))
        with open(out, "w") as f:
            f.write("# (%d,%d)-arc in PG(2,%d) from lns_sat.py (start %s, seed %d)\n" % (len(S2), r, q, os.path.basename(fn), seed))
            for i in sorted(S2): f.write("%d %d %d\n" % pts[i])
        print("SAT call=%d d=%d mode=%s n=%d max_on_line=%d secs=%.1f wrote %s" % (calls, len(D), mode, len(S2), worst, time.time() - t1, out), flush=True)
        S = S2; target = len(S2) + 1
        s.delete(); s = build(target)
    elif res is False:
        unsat += 1
    else:
        unk += 1
    if calls % 7 == 0:
        print("calls=%d sat=%d unsat=%d unknown=%d last d=%d mode=%s secs=%.0f" % (calls, sat, unsat, unk, len(D), mode, time.time() - t0), flush=True)
print("END calls=%d sat=%d unsat=%d unknown=%d n=%d" % (calls, sat, unsat, unk, len(S)))
