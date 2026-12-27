#!/usr/bin/env python3
"""conic_sat.py q r k force secs [free] : SAT decision "is there an (n,r)-arc S in PG(2,q) with |S| >= k that contains
the point classes in `force` and draws its other points from the classes in `free`?"  q odd prime.
Classes: C = conic y^2 = xz (q+1 points), E = external points (on 2 tangents), I = internal points (on no tangent).
  force: string over {I, C, E, -} (e.g. "IC" = all internal and conic points are in S; "-" = nothing forced)
  free : classes the solver may pick from (default: the classes not forced)
Encoding: one variable per non-forced allowed point; every line gets "at most r - (forced points on it)" by a
sequential-counter / totalizer cardinality encoding; sum of variables >= k - |forced| by a totalizer.
Solver: CaDiCaL 1.5.3 (pysat).  SAT -> writes the arc to conic_q<q>_r<r>_n<n>_<force>.txt; UNSAT -> a proof of
non-existence for THIS restricted shape only.
"""
import sys, time, signal
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

q, r, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
force = "" if sys.argv[4] == "-" else sys.argv[4]
secs = int(sys.argv[5]) if len(sys.argv) > 5 else 300
free = sys.argv[6] if len(sys.argv) > 6 else "".join(c for c in "ICE" if c not in force)
INV = [0] + [pow(a, q - 2, q) for a in range(1, q)]
def norm(v):
    for c in v:
        if c % q:
            i = INV[c % q]; return tuple((i * x) % q for x in v)
pts = sorted({norm((x, y, z)) for x in range(q) for y in range(q) for z in range(q)} - {None})
on = {L: [p for p in pts if (L[0] * p[0] + L[1] * p[1] + L[2] * p[2]) % q == 0] for L in pts}
C = {p for p in pts if (p[1] * p[1] - p[0] * p[2]) % q == 0}
tang = [L for L in pts if sum(p in C for p in on[L]) == 1]
ntan = {p: sum(p in on[L] for L in tang) for p in pts}
E = {p for p in pts if p not in C and ntan[p] == 2}
I = {p for p in pts if p not in C and ntan[p] == 0}
assert len(C) == q + 1 and len(E) == q * (q + 1) // 2 and len(I) == q * (q - 1) // 2
cls = {"I": I, "C": C, "E": E}
F = set().union(*[cls[c] for c in force]) if force else set()
A = set().union(*[cls[c] for c in free]) - F
pool = IDPool(); var = {p: pool.id(p) for p in sorted(A)}
cnf = CNF()
for L in pts:
    cap = r - sum(p in F for p in on[L])
    if cap < 0:
        print("forced classes already violate r on a line: impossible shape"); sys.exit(2)
    lits = [var[p] for p in on[L] if p in A]
    if len(lits) > cap:
        if cap == 0:
            for l in lits: cnf.append([-l])
        else:
            cnf.extend(CardEnc.atmost(lits=lits, bound=cap, vpool=pool, encoding=EncType.seqcounter).clauses)
need = k - len(F)
if need > 0:
    cnf.extend(CardEnc.atleast(lits=list(var.values()), bound=need, vpool=pool, encoding=EncType.totalizer).clauses)
print("q=%d r=%d k=%d force=%s(%d) free=%s(%d vars) need=%d clauses=%d" % (q, r, k, force or "-", len(F), free, len(var), need, len(cnf.clauses)), flush=True)
t0 = time.time()
with Solver(name="cadical153", bootstrap_with=cnf.clauses) as s:
    def stop(*a):
        s.interrupt()
    signal.signal(signal.SIGALRM, stop); signal.alarm(secs)
    res = s.solve_limited(expect_interrupt=True)
    signal.alarm(0)
    if res is True:
        m = set(l for l in s.get_model() if l > 0)
        S = sorted(F | {p for p in var if var[p] in m})
        worst = max(sum(p in set(S) for p in on[L]) for L in pts)
        print("SAT n=%d max_on_line=%d secs=%.1f" % (len(S), worst, time.time() - t0), flush=True)
        fn = "conic_q%d_r%d_n%d_%s.txt" % (q, r, len(S), force or "none")
        with open(fn, "w") as f:
            f.write("# (%d,%d)-arc in PG(2,%d) from conic_sat.py, forced classes %s, free %s\n" % (len(S), r, q, force or "-", free))
            for p in S: f.write("%d %d %d\n" % p)
        print("wrote", fn)
    elif res is False:
        print("UNSAT (no such arc of this shape) secs=%.1f" % (time.time() - t0))
    else:
        print("UNKNOWN (time limit %d s)" % secs)
