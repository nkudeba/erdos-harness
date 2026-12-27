"""Mutually orthogonal Latin squares of an order n that is not a prime power. The mark is log(k) / log(n - 1) for k valid
squares: the exponent e with k = (n - 1)^e. A complete set of n - 1 squares is known for no such n."""
import math
import random
from operator import add


def prime_power(n):
    if n < 2:
        return False
    p = 2
    while p * p <= n:
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
        p += 1
    return True


def instances(size, seed, k):
    """Orders n in [size, 2 size) that are not prime powers, all different."""
    rng = random.Random(seed)
    pool = [n for n in range(size, 2 * size) if not prime_power(n)]
    out = rng.sample(pool, min(k, len(pool)))
    return [{"n": n} for n in out]


def check(x, out):
    n = x["n"]
    if not (isinstance(out, list) and 1 <= len(out) <= n - 1) or n < 3:
        return 0
    full, ints = set(range(n)), {int}
    flats = []
    for sq in out:
        if not (isinstance(sq, list) and len(sq) == n):
            return 0
        for row in sq:
            if not (isinstance(row, list) and len(row) == n and set(row) == full and set(map(type, row)) == ints):
                return 0
        for col in zip(*sq):
            if set(col) != full:
                return 0
        flats.append([v for row in sq for v in row])
    cells = n * n
    for a in range(len(flats)):
        na = [n * v for v in flats[a]]
        for b in range(a + 1, len(flats)):
            if len(set(map(add, na, flats[b]))) != cells:
                return 0
    return math.log(len(out)) / math.log(n - 1)


def decoys(size, seed, k):
    """Order 6: Tarry (1900) showed that no two Latin squares of order 6 are orthogonal, so no certificate has a mark above 0."""
    return [{"n": 6}]
