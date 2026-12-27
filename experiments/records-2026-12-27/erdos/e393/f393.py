"""Erdős #393 / OEIS A388302: f(n) = least m >= 1 such that n! = b_1 * ... * b_t with b_1 < ... < b_t = b_1 + m, t >= 2.

Exhaustive window method, written from the definition (independent of the public programs, same standard idea):
if S = {a = s_1 < ... < s_t = a + m} has product N = n!, then a^t < N < (a+m)^t, so a <= R_t := floor(N^(1/t)) and
a > R_t - m. Also t <= m + 1. Hence every solution with spread m <= M has its least element in
    C(M) = union over t = 2..M+1 of [max(1, R_t - M + 1), R_t].
For each candidate a dividing N and each b in (a, a + best) dividing N (b ascending), decide by DFS whether some subset
of the integers strictly between a and b has product N / (a b). The first feasible b for this a gives the least spread
with least element a; the minimum over a is f(n). The DFS prunes by prime-exponent capacity and memoises failures.

Usage: python3 f393.py LO HI  -> prints n, f(n), the witness window, element count, seconds; JSON lines.
"""
import sys, time, json
from math import isqrt


def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def iroot(N, t):
    """floor(N ** (1/t)) exactly."""
    x = int(round(N ** (1.0 / t))) if N.bit_length() < 1000 else 1 << ((N.bit_length() + t - 1) // t)
    # Newton from above
    if x < 1: x = 1
    while True:
        y = ((t - 1) * x + N // x ** (t - 1)) // t
        if y >= x: break
        x = y
    while x ** t > N: x -= 1
    while (x + 1) ** t <= N: x += 1
    return x


def legendre(n, p):
    e, q = 0, p
    while q <= n:
        e += n // q; q *= p
    return e


def factor_small(c, P):
    """exponent vector of c over P, or None if c has a prime factor outside P."""
    v = []
    for p in P:
        e = 0
        while c % p == 0:
            c //= p; e += 1
        v.append(e)
    return v if c == 1 else None


def subset_with_product(elems, need):
    """elems: list of (c, vec) sorted descending; need: list of exponents. Return chosen list or None."""
    k = len(need); L = len(elems)
    cap = [[0] * k for _ in range(L + 1)]
    for i in range(L - 1, -1, -1):
        v = elems[i][1]; ci = cap[i + 1]
        cap[i] = [ci[j] + v[j] for j in range(k)]
    fail = set()
    chosen = []
    sys.setrecursionlimit(10000)

    def dfs(i, need):
        if not any(need): return True
        if i == L: return False
        ci = cap[i]
        for j in range(k):
            if need[j] > ci[j]: return False
        key = (i, tuple(need))
        if key in fail: return False
        c, v = elems[i]
        if all(v[j] <= need[j] for j in range(k)):
            chosen.append(c)
            if dfs(i + 1, [need[j] - v[j] for j in range(k)]): return True
            chosen.pop()
        if dfs(i + 1, need): return True
        fail.add(key)
        return False

    return list(chosen) if dfs(0, list(need)) else None


def f(n):
    if n == 2: return 1, [1, 2]
    N = 1
    for i in range(2, n + 1): N *= i
    P = primes_upto(n)
    E = [legendre(n, p) for p in P]
    best, wit = n - 2, list(range(2, n + 1))          # trivial witness 2*3*...*n
    M = best - 1                                         # look for spread <= n-3
    cands = set()
    for t in range(2, M + 2):
        R = iroot(N, t)
        for a in range(max(1, R - M + 1), R + 1): cands.add(a)
    for a in sorted(cands):                              # low windows first
        if N % a: continue
        if a + 1 >= a + best: continue
        va = factor_small(a, P)
        for b in range(a + 1, a + best):
            if N % b: continue
            if N % (a * b): continue
            Q = N // (a * b)
            if Q == 1:
                best, wit = b - a, [a, b]; break
            vb = factor_small(b, P)
            need = [E[j] - va[j] - vb[j] for j in range(len(P))]
            if min(need) < 0: continue
            elems = []
            for c in range(b - 1, a, -1):
                if Q % c == 0:
                    vc = factor_small(c, P)
                    if vc is not None and all(vc[j] <= need[j] for j in range(len(P))):
                        elems.append((c, vc))
            S = subset_with_product(elems, need)
            if S is not None:
                best, wit = b - a, sorted([a, b] + S)
                break
    return best, wit


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi + 1):
        t0 = time.time()
        m, W = f(n)
        print(json.dumps({"n": n, "f": m, "t": len(W), "lo": W[0], "hi": W[-1], "s": round(time.time() - t0, 2),
                          "witness": W}), flush=True)
