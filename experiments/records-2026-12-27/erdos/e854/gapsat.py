"""Erdős #854 / OEIS A389839: does the even gap g occur between consecutive integers coprime to P_k = p_1...p_k?

Reformulation (exact, by CRT). g occurs iff there is x with gcd(x, P_k) = gcd(x+g, P_k) = 1 and gcd(x+i, P_k) > 1 for
0 < i < g. For even g, p = 2 forces x odd and covers every odd offset. Each odd prime p <= p_k picks the class
c_p = -x mod p, with c_p != 0 and c_p != g (mod p); it covers the offsets i == c_p (mod p). So g occurs iff the even
offsets 2, 4, ..., g-2 can be covered by one class c_p per odd prime p <= p_k avoiding {0, g mod p}. Any choice of
classes gives an x by CRT, so SAT <=> g occurs, and UNSAT <=> g does not occur.

CNF: one variable per (p, c) for allowed c; exactly one class per prime (at-least-one clause + pairwise at-most-one, or
none: at-least-one is enough, since choosing several classes for one prime only covers more, and any satisfying
assignment can be thinned to one class per prime that still covers... NO: thinning can uncover offsets. So we keep
at-most-one). One clause per even offset: OR of the (p, i mod p) variables.

Usage: python3 gapsat.py K G [--solver cd19] [--time S] [--cnf out.cnf] [--symbreak]
Prints SAT with the classes (and a CRT x) or UNSAT, and the solver statistics.
"""
import argparse, sys, time, json
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def first_primes(k):
    n = 10
    while True:
        P = primes_upto(n)
        if len(P) >= k: return P[:k]
        n *= 2


def build(k, g, amo="pairwise"):
    assert g % 2 == 0 and g >= 2
    P = first_primes(k)
    odd = [p for p in P if p > 2]
    pool = IDPool()
    var = {}
    cnf = CNF()
    for p in odd:
        allowed = [c for c in range(p) if c != 0 and c != g % p]
        lits = [pool.id(("x", p, c)) for c in allowed]
        for c, v in zip(allowed, lits): var[(p, c)] = v
        cnf.append(lits)                               # at least one class
        if amo == "pairwise":
            for a in range(len(lits)):
                for b in range(a + 1, len(lits)):
                    cnf.append([-lits[a], -lits[b]])
        else:
            enc = CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.seqcounter)
            cnf.extend(enc.clauses)
    for i in range(2, g - 1, 2):                       # every even interior offset is covered
        cl = [var[(p, i % p)] for p in odd if (p, i % p) in var]
        cnf.append(cl)
    return P, odd, var, cnf, pool


def crt_x(P, classes):
    """x odd with x == -c_p (mod p) for odd p."""
    x, M = 1, 2
    for p in P:
        if p == 2: continue
        r = (-classes[p]) % p
        # solve x + M*t == r mod p
        t = ((r - x) * pow(M, -1, p)) % p
        x += M * t; M *= p
    return x, M


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("k", type=int); ap.add_argument("g", type=int)
    ap.add_argument("--solver", default="cd19"); ap.add_argument("--time", type=float, default=0)
    ap.add_argument("--cnf"); ap.add_argument("--amo", default="pairwise")
    ap.add_argument("--symbreak", action="store_true",
                    help="reflection i -> g-i maps class c to g-c; require class of largest prime <= its mirror")
    a = ap.parse_args()
    P, odd, var, cnf, pool = build(a.k, a.g, a.amo)
    if a.symbreak:
        # The map x -> -x-g (mod P) sends a solution with classes c_p to one with classes (g - c_p) mod p.
        # For the largest prime q, forbid classes c with c > (g - c) mod q, unless c is its own mirror.
        q = odd[-1]
        for c in range(q):
            if (q, c) in var and c > (a.g - c) % q:
                cnf.append([-var[(q, c)]])
    if a.cnf:
        cnf.to_file(a.cnf)
    nv = pool.top
    print(f"k={a.k} p_k={P[-1]} g={a.g} vars={nv} clauses={len(cnf.clauses)} offsets={len(range(2, a.g - 1, 2))}", flush=True)
    t0 = time.time()
    with Solver(name=a.solver, bootstrap_with=cnf.clauses) as s:
        if a.time > 0:
            import threading
            timer = threading.Timer(a.time, lambda: s.interrupt()); timer.start()
            res = s.solve_limited(expect_interrupt=True); timer.cancel()
        else:
            res = s.solve()
        dt = time.time() - t0
        st = s.accum_stats()
        if res is True:
            model = set(l for l in s.get_model() if l > 0)
            classes = {p: c for (p, c), v in var.items() if v in model}
            x, M = crt_x(P, classes)
            # self-check from the definition
            from math import gcd
            assert gcd(x, M) == 1 and gcd(x + a.g, M) == 1 and all(gcd(x + i, M) > 1 for i in range(1, a.g))
            print(json.dumps({"k": a.k, "g": a.g, "result": "SAT", "seconds": round(dt, 2), "x": str(x),
                              "classes": classes, "stats": st}))
        elif res is False:
            print(json.dumps({"k": a.k, "g": a.g, "result": "UNSAT", "seconds": round(dt, 2), "stats": st}))
        else:
            print(json.dumps({"k": a.k, "g": a.g, "result": "UNKNOWN", "seconds": round(dt, 2), "stats": st}))


if __name__ == "__main__":
    main()
