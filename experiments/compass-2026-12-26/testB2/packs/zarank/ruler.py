"""Zarankiewicz z(n; 2, 2): many ones in an n by n 0-1 matrix with no 2 by 2 all-ones submatrix, measured against the Reiman bound."""
import math
import random


def prime_power(q):
    if q < 2:
        return False
    p = 2
    while p * p <= q and q % p:
        p += 1
    if q % p:
        return True                       # q is prime
    while q % p == 0:
        q //= p
    return q == 1


def plane_size(n):
    """n = q^2 + q + 1 for a prime power q: there the incidence matrix of PG(2, q) meets the Reiman bound."""
    q = (math.isqrt(4 * n - 3) - 1) // 2
    return q * q + q + 1 == n and prime_power(q)


def reiman(n):
    """The largest integer E with E <= n (1 + sqrt(4n - 3)) / 2."""
    return (n + math.isqrt(n * n + 4 * n * n * (n - 1))) // 2


def instances(size, seed, k):
    rng = random.Random(seed * 104729 + size)
    out, seen = [], set()
    while len(out) < k:
        n = rng.randrange(size, size + size // 5)
        if n not in seen and not plane_size(n):
            seen.add(n)
            out.append({"n": n})
    return out


def check(x, out):
    n = x["n"]
    if not isinstance(out, list) or len(out) != n:
        return 0
    col = [0] * n                         # col[c]: the rows with a one in column c, as bits
    ones, top = 0, reiman(n)
    for r, row in enumerate(out):
        if not isinstance(row, list) or ones + len(row) > top:     # more ones than the bound: a 2 by 2 is certain
            return 0
        bit = 1 << r
        for c in row:
            if type(c) is not int or not 0 <= c < n or col[c] & bit:
                return 0
            col[c] |= bit
        ones += len(row)
    for r, row in enumerate(out):         # the other rows meeting row r in each of its columns must be disjoint sets
        acc, me = 0, 1 << r
        for c in row:
            m = col[c] ^ me
            if acc & m:
                return 0
            acc |= m
    low = 2 * n - 1
    if ones <= low:
        return 0
    return min(1.0, max(0.0, 1.0 - math.log1p(top - ones) / math.log1p(top - low)))
