#!/usr/bin/env python3
"""conic_maxsat.py q r mode secs : exact search for (n,r)-arcs inside the conic structure of PG(2,q), q odd prime.
Points split into C (conic, q+1), E (external, on 2 tangents), I (internal, on no tangent).
  mode I   : S subset of I only (n = |I| - |B| where B must meet every line holding more than r internal points)
  mode IC  : S subset of I u C
  mode ICE : S subset of everything (the full problem; only for checking small q)
Maximises |S| with at most r points of S on every line, by RC2 MaxSAT (pysat), cardinality constraints by
totalizers.  Prints the optimum found and writes the arc to conic_q<q>_r<r>_<mode>_n<n>.txt.
"""
import sys, itertools, time, signal
from pysat.formula import WCNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.examples.rc2 import RC2

q, r, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
secs = int(sys.argv[4]) if len(sys.argv) > 4 else 300
signal.signal(signal.SIGALRM, lambda *a: (_ for _ in ()).throw(TimeoutError()))
INV = [0] + [pow(a, q - 2, q) for a in range(1, q)]
def norm(v):
    for c in v:
        if c % q:
            i = INV[c % q]; return tuple((i * x) % q for x in v)
pts = sorted({norm((x, y, z)) for x in range(q) for y in range(q) for z in range(q)} - {None})
lines = pts
on = {L: [p for p in pts if (L[0] * p[0] + L[1] * p[1] + L[2] * p[2]) % q == 0] for L in lines}
conic = {p for p in pts if (p[1] * p[1] - p[0] * p[2]) % q == 0}   # y^2 = x z
assert len(conic) == q + 1
tang = [L for L in lines if sum(p in conic for p in on[L]) == 1]
assert len(tang) == q + 1
ntan = {p: sum(p in on[L] for L in tang) for p in pts}
E = {p for p in pts if p not in conic and ntan[p] == 2}
I = {p for p in pts if p not in conic and ntan[p] == 0}
assert len(E) == q * (q + 1) // 2 and len(I) == q * (q - 1) // 2
allowed = {"I": I, "IC": I | conic, "ICE": set(pts)}[mode]
pool = IDPool()
var = {p: pool.id(("x", p)) for p in sorted(allowed)}
w = WCNF()
ncons = 0
for L in lines:
    lits = [var[p] for p in on[L] if p in allowed]
    if len(lits) <= r: continue
    enc = CardEnc.atmost(lits=lits, bound=r, vpool=pool, encoding=EncType.totalizer)
    for c in enc.clauses: w.append(c)
    ncons += 1
for p in var: w.append([var[p]], weight=1)
print("q=%d r=%d mode=%s allowed=%d constrained lines=%d vars=%d clauses=%d" % (q, r, mode, len(allowed), ncons, pool.top, len(w.hard)), flush=True)
t0 = time.time()
signal.alarm(secs)
best = None
try:
    with RC2(w, solver="g4", adapt=True, exhaust=True, minz=True) as rc2:
        m = rc2.compute()
        if m is not None:
            S = [p for p in var if m[var[p] - 1] > 0]
            best = S
            print("OPTIMUM n=%d (proved optimal for this mode) secs=%.1f" % (len(S), time.time() - t0), flush=True)
except TimeoutError:
    print("TIMEOUT after %d s (no optimum proved)" % secs, flush=True)
signal.alarm(0)
if best:
    fn = "conic_q%d_r%d_%s_n%d.txt" % (q, r, mode, len(best))
    with open(fn, "w") as f:
        f.write("# (%d,%d)-arc candidate in PG(2,%d) from conic_maxsat.py mode %s\n" % (len(best), r, q, mode))
        for p in sorted(best): f.write("%d %d %d\n" % p)
    print("wrote", fn)
