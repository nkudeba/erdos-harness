"""Rolling-horizon search: how much lookahead does a commit-as-you-go construction need?
State: a set of committed disjoint triples covering [4, K).  Step: SAT-solve 'cover every uncovered n in [K, K+W]
with new triples avoiding used elements', then COMMIT only the triples whose smallest element is < K+STEP and set
K += STEP.  (A new triple's smallest element is an uncovered number, hence >= K.)  If some window is UNSAT the
commitments made so far cannot be extended within that window: report it.
Variant (PROTECT=1 as 5th arg): also require that every prime p beyond the window whose two triples
(p-1,p,p(p-1)), (p,p+1,p(p+1)) meet an element of a candidate triple keeps at least one of them entirely free
(or is covered inside the window).
Usage (WSL): python3 rolling.py W STEP NMAX [outfile] [PROTECT] [VERBOSE]   (W, STEP may be x<alpha>: alpha*K)"""
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType


def divisors_of_square(c):
    f = {}
    m, p = c, 2
    while p * p <= m:
        while m % p == 0:
            f[p] = f.get(p, 0) + 2
            m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        f[m] = f.get(m, 0) + 2
    ds = [1]
    for p, e in f.items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


def opts(c):
    return [(c, c + d, c + c * c // d) for d in sorted(divisors_of_square(c)) if d < c]


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def add_protection(T, occ, used, hi, cl, top):
    from math import isqrt
    primes = set()
    for e in occ:
        if e <= hi:
            continue
        for p in (e - 1, e + 1, e):
            if p > hi and is_prime(p):
                primes.add(p)
        r = isqrt(e)
        for p in (r, r + 1):
            if p > hi and (p * (p + 1) == e or p * (p - 1) == e) and is_prime(p):
                primes.add(p)
    for p in primes:
        if p in used:
            continue
        lits = []
        for tri in ((p, p + 1, p * (p + 1)), (p - 1, p, p * (p - 1))):
            if any(x in used for x in tri):
                continue
            top += 1
            a = top
            lits.append(a)
            for x in tri:
                for v in occ.get(x, []):
                    cl.append([-a, -v])
        cov = [v for v in occ.get(p, []) if T[v - 1][0] <= hi]
        cl.append(lits + cov)
    return top


def main():
    # W and STEP may be given as 'x<alpha>' meaning max(20, int(alpha*K)) at each step (multiplicative lookahead)
    def size(arg, K):
        return max(20, int(float(arg[1:]) * K)) if arg.startswith('x') else int(arg)
    Warg, Sarg, NMAX = sys.argv[1], sys.argv[2], int(sys.argv[3])
    out = sys.argv[4] if len(sys.argv) > 4 else None
    protect = len(sys.argv) > 5 and sys.argv[5] == '1'
    used = set()
    committed = []
    cache = {}
    K = 4
    t0 = time.time()
    while K <= NMAX:
        W, STEP = size(Warg, K), size(Sarg, K)
        STEP = max(1, min(STEP, W // 2))
        hi = K + W
        T = []
        for c in range(K, hi + 1):
            if c in used:
                continue
            if c not in cache:
                cache[c] = opts(c)
            for t in cache[c]:
                if t[1] not in used and t[2] not in used:
                    T.append(t)
        occ = {}
        for i, t in enumerate(T):
            for x in t:
                occ.setdefault(x, []).append(i + 1)
        top = len(T)
        cl = []
        for n in range(K, hi + 1):
            if n not in used:
                if n not in occ:
                    print(f'STUCK K={K}: {n} has no available triple', flush=True)
                    return finish(committed, out, K, t0, False)
        for x, lst in occ.items():
            if K <= x <= hi and x not in used:
                cl.append(lst)
            if len(lst) >= 2:
                enc = CardEnc.atmost(lits=lst, bound=1, top_id=top, encoding=EncType.seqcounter if len(lst) > 6 else EncType.pairwise)
                top = max(top, enc.nv)
                cl.extend(enc.clauses)
        if protect:
            top = add_protection(T, occ, used, hi, cl, top)
        s = Cadical153(bootstrap_with=cl)
        if not s.solve():
            print(f'UNSAT window K={K} W={W}', flush=True)
            few = [(n, [T[v - 1] for v in occ.get(n, [])]) for n in range(K, hi + 1) if n not in used]
            few = [(n, ts) for n, ts in few if len(ts) <= 2]
            print('  uncovered window numbers with <=2 available triples:', few[:8], flush=True)
            return finish(committed, out, K, t0, False)
        model = s.get_model()
        chosen = [T[v - 1] for v in model if 0 < v <= len(T)]
        for t in chosen:
            if t[0] < K + STEP:
                committed.append(t)
                used.update(t)
        s.delete()
        K += STEP
        while K in used:
            K += 1
        if len(sys.argv) > 6:
            print(f'progress K={K} time={time.time()-t0:.0f}s', flush=True)
    return finish(committed, out, K, t0, True)


def finish(committed, out, K, t0, ok):
    print(f'{"REACHED" if ok else "FAILED"} K={K} triples={len(committed)} time={time.time()-t0:.1f}s', flush=True)
    if out:
        with open(out, 'w') as fh:
            for t in committed:
                fh.write('%d %d %d\n' % t)


if __name__ == '__main__':
    main()
