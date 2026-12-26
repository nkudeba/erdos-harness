"""Half of the instances are primes in the six classes modulo 840 that Mordell's identities leave open."""
import random


def isprime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        y = pow(a, d, n)
        if y in (1, n - 1):
            continue
        for _ in range(s - 1):
            y = y * y % n
            if y == n - 1:
                break
        else:
            return False
    return True


def instances(size, seed, k):
    rng, out = random.Random(seed), []
    while len(out) < k:
        n = rng.randrange(size, 2 * size)
        if len(out) % 2:
            n = n - n % 840 + rng.choice([1, 121, 169, 289, 361, 529])
        if n > 2 and isprime(n):
            out.append({"m": 4, "n": n})
    return out


def check(x, out):
    if not (isinstance(out, list) and len(out) == 3 and all(type(v) is int and v > 0 for v in out)):
        return 0
    a, b, c = out
    return 1 if x["m"] * a * b * c == x["n"] * (a * b + b * c + a * c) else 0


def decoys(size, seed, k):
    """m/n > 3 is never a sum of three unit fractions."""
    rng = random.Random(seed)
    return [{"m": 3 * n + 1, "n": n} for n in rng.sample(range(2, size), k)]
