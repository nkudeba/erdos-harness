import math
import numpy as np


def sieve(N):
    s = np.ones(N + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return s


def prime_powers_upto(primes, Z):
    """list of (q, p) with q = p^j <= Z"""
    out = []
    for p in primes:
        if p > Z:
            break
        q = p
        while q <= Z:
            out.append((q, p))
            q *= p
    return out


def ceil_div(a, b):
    return -((-a) // b)


def W_bound(k, u, v, primes):
    """log upper bound for prod of elements of B not divisible by u (all divide lcm(1..Z))"""
    Z = (k - 1) * (u + v)
    W = 0.0
    for q, p in prime_powers_upto(primes, Z):
        L = q * u // math.gcd(q, u)
        cnt = ceil_div(k, q) - k // L
        if cnt > 0:
            W += cnt * math.log(p)
    return W


def W2_refined(k, s, primes):
    """u=2,v=1: odd elements of B form s consecutive odd numbers."""
    Z = 3 * (k - 1)
    W = 0.0
    for q, p in prime_powers_upto(primes, Z):
        if p == 2:
            continue
        c1 = (s - 1) // q + 1
        c2 = ceil_div(k, q) - k // (2 * q)
        W += min(c1, c2) * math.log(p)
    return W


def logE(k, primes):
    """log lcm(1..k) / k"""
    s = 0.0
    for q, p in prime_powers_upto(primes, k):
        s += math.log(p)
    return s / k
