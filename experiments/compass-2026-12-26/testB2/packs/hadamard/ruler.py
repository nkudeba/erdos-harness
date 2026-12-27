"""Hadamard matrices of order n = 4m. A row is an integer whose bit j is 1 where the entry in column j is -1. Two rows are
orthogonal exactly when they differ in n/2 places, so the check compares every pair of rows with one XOR and a bit count."""
import random


def isprime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def paley_prime(n):
    """Order n is 2^e times q + 1 (q a prime, q = 3 mod 4) or 2^e times 2(q + 1) (q a prime, q = 1 mod 4), or a power of 2."""
    m = n
    while m % 2 == 0:
        if m & (m - 1) == 0:
            return True
        if m % 4 == 0 and isprime(m - 1):
            return True
        if m % 8 == 4 and isprime(m // 2 - 1):
            return True
        m //= 2
    return m == 1


def instances(size, seed, k):
    """Orders 4m in [size, 2 size): the power of 2 there, three more that Paley's construction over a prime field reaches
    (with doubling), and the rest drawn from the orders it does not reach."""
    rng = random.Random(seed)
    orders = list(range(4 * ((size + 3) // 4), 2 * size, 4))
    two = [n for n in orders if n & (n - 1) == 0]
    reach = [n for n in orders if paley_prime(n) and n & (n - 1)]
    rest = [n for n in orders if not paley_prime(n)]
    out, seen = [], set()
    for i in range(k):
        if i % 12 == 0:
            pool = two
        elif i % 12 in (4, 7, 10):
            pool = reach
        else:
            pool = rest
        fresh = [n for n in pool if n not in seen] or [n for n in orders if n not in seen]
        if not fresh:
            break
        n = rng.choice(fresh)
        seen.add(n)
        out.append({"n": n})
    rng.shuffle(out)
    return out


def check(x, out):
    n = x["n"]
    if not (isinstance(out, list) and len(out) == n and n >= 1):
        return 0
    top = 1 << n
    for r in out:
        if type(r) is not int or r < 0 or r >= top:
            return 0
    if n == 1:
        return 1
    h = n // 2
    if n % 2:
        return 0
    for i in range(n - 1):
        r = out[i]
        if any(map(h.__ne__, map(int.bit_count, map(r.__xor__, out[i + 1:])))):
            return 0
    return 1


def decoys(size, seed, k):
    """Orders 2 mod 4 above 2: no Hadamard matrix has them."""
    rng = random.Random(seed)
    pool = list(range(4 * (size // 4) + 2, 2 * size, 4))
    return [{"n": n} for n in rng.sample(pool, min(k, len(pool)))]
