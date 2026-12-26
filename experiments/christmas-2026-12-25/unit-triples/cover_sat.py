"""Exact SAT search: disjoint triples {c<a<b} with 1/a+1/b=1/c (i.e. ab = c(a+b)), all elements >= START,
covering every integer in [START, N].  Elements > N may be used at most once and need not be covered.

Every triple with some element <= N has smallest element c <= N, and is (c, c+d, c+c^2/d) with d | c^2, d < c.
Usage (WSL):  python3 cover_sat.py N [START] [outfile]
Writes the triples (one 'c a b' per line) to outfile if SAT."""
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType


def spf_table(n):
    spf = list(range(n + 1))
    i = 2
    while i * i <= n:
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


def divisors_of_square(c, spf):
    f = {}
    m = c
    while m > 1:
        p = spf[m]
        f[p] = f.get(p, 0) + 2
        m //= p
    ds = [1]
    for p, e in f.items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


def triples_upto(N, start, spf):
    T = []
    for c in range(start, N + 1):
        for d in divisors_of_square(c, spf):
            if d < c:
                T.append((c, c + d, c + c * c // d))
    return T


def main():
    N = int(sys.argv[1])
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    out = sys.argv[3] if len(sys.argv) > 3 else None
    t0 = time.time()
    spf = spf_table(N)
    T = triples_upto(N, start, spf)
    occ = {}
    for i, t in enumerate(T):
        for x in t:
            occ.setdefault(x, []).append(i + 1)
    top = len(T)
    clauses = []
    for x, lst in occ.items():
        if x <= N:
            clauses.append(lst)  # at least one
        if len(lst) >= 2:
            if len(lst) <= 6:
                for i in range(len(lst)):
                    for j in range(i + 1, len(lst)):
                        clauses.append([-lst[i], -lst[j]])
            else:
                enc = CardEnc.atmost(lits=lst, bound=1, top_id=top, encoding=EncType.seqcounter)
                top = max(top, enc.nv)
                clauses.extend(enc.clauses)
    missing = [x for x in range(start, N + 1) if x not in occ]
    print(f'N={N} start={start} triples={len(T)} vars={top} clauses={len(clauses)} uncoverable={missing[:5]} build={time.time()-t0:.1f}s', flush=True)
    s = Cadical153(bootstrap_with=clauses)
    t1 = time.time()
    ok = s.solve()
    print(f'SAT={ok} solve={time.time()-t1:.1f}s', flush=True)
    if ok and out:
        model = s.get_model()
        chosen = [T[v - 1] for v in model if 0 < v <= len(T)]
        with open(out, 'w') as fh:
            for c, a, b in chosen:
                fh.write(f'{c} {a} {b}\n')
        print('wrote', len(chosen), 'triples to', out)


if __name__ == '__main__':
    main()
