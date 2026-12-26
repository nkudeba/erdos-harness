"""How sparse can the overflow of a cover of [4,A] be?
A 'straddler' is a triple whose smallest entry is <= A and whose middle entry is > A.  By the balance identity
(analyze.py) any cover of [4,A] has  #odd-singleton straddlers >= #fully-inside triples - 1 >= (m-6)/3,
m = max{u : u(u+1) <= A}.  This script finds, by SAT with a cardinality bound, the least number of straddlers
over all covers of [4,A] (binary search; UNSAT answers are exact for the encoded family).
Usage (WSL): python3 minstraddle.py A [outfile]"""
import sys, time, math
from pysat.solvers import Cadical153, Minicard
from pysat.card import CardEnc, EncType
from cover_sat import spf_table, triples_upto


def build(A):
    spf = spf_table(A)
    T = triples_upto(A, 4, spf)
    occ = {}
    for i, t in enumerate(T):
        for x in t:
            occ.setdefault(x, []).append(i + 1)
    top = len(T)
    cl = []
    for x, lst in occ.items():
        if x <= A:
            cl.append(lst)
        if len(lst) >= 2:
            enc = CardEnc.atmost(lits=lst, bound=1, top_id=top, encoding=EncType.seqcounter if len(lst) > 6 else EncType.pairwise)
            top = max(top, enc.nv)
            cl.extend(enc.clauses)
    strad = [i + 1 for i, t in enumerate(T) if t[1] > A]
    return T, cl, top, strad


BUDGET = 300000  # conflicts per call; an exhausted budget is reported as UNKNOWN, never as UNSAT


def solve_with(T, cl, top, strad, K):
    s = Minicard(bootstrap_with=cl)
    if K < len(strad):
        s.add_atmost(strad, K)
    s.conf_budget(BUDGET)
    ok = s.solve_limited()
    model = s.get_model() if ok else None
    s.delete()
    return ok, model


def main():
    A = int(sys.argv[1])
    out = sys.argv[2] if len(sys.argv) > 2 else None
    t0 = time.time()
    T, cl, top, strad = build(A)
    m = (math.isqrt(4 * A + 1) - 1) // 2
    lo, hi = max(0, (m - 6) // 3), None
    s0 = Cadical153(bootstrap_with=cl)
    ok = s0.solve()
    model = s0.get_model()
    s0.delete()
    if not ok:
        print('no cover at all'); return
    best = model
    hi = sum(1 for v in model if 0 < v <= len(T) and T[v - 1][1] > A)
    print(f'A={A} unconstrained cover has {hi} straddlers; lower bound from balance identity {lo}', flush=True)
    # binary search for least K in [lo, hi]
    proved_lo = lo
    while lo < hi:
        mid = (lo + hi) // 2
        ok, model = solve_with(T, cl, top, strad, mid)
        print(f'  K={mid}: {"SAT" if ok else ("UNSAT" if ok is False else "UNKNOWN")}  ({time.time()-t0:.0f}s)', flush=True)
        if ok:
            hi = sum(1 for v in model if 0 < v <= len(T) and T[v - 1][1] > A)
            best = model
        else:
            if ok is False and proved_lo == lo:
                proved_lo = mid + 1
            lo = mid + 1
    print(f'A={A} straddlers: best cover found has {hi}; proved lower bound {proved_lo}  (sqrt(A)={math.sqrt(A):.1f})  time={time.time()-t0:.0f}s', flush=True)
    if out:
        with open(out, 'w') as fh:
            for v in best:
                if 0 < v <= len(T):
                    fh.write('%d %d %d\n' % T[v - 1])


if __name__ == '__main__':
    main()
