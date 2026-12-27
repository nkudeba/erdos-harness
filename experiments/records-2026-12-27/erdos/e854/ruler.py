"""Ruler test: F(k) = least even g that does not occur, by SAT, for k in a range; compare with OEIS A389839 (k=2..12)."""
import sys, time
from pysat.solvers import Solver
from gapsat import build

KNOWN = {2: 6, 3: 8, 4: 12, 5: 16, 6: 20, 7: 28, 8: 32, 9: 42, 10: 48, 11: 60, 12: 68}


def occurs(k, g, solver="cd19"):
    P, odd, var, cnf, pool = build(k, g)
    with Solver(name=solver, bootstrap_with=cnf.clauses) as s:
        return s.solve()


def F(k, start=2):
    g = start
    while occurs(k, g):
        g += 2
    return g


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    prev = 2
    for k in range(lo, hi + 1):
        t0 = time.time()
        f = F(k, start=prev)          # F is non-decreasing in k (lifting lemma), so start from F(k-1)
        prev = f
        tag = "" if k not in KNOWN else ("OK" if KNOWN[k] == f else f"MISMATCH (OEIS {KNOWN[k]})")
        print(k, f, f"{time.time()-t0:.1f}s", tag, flush=True)
