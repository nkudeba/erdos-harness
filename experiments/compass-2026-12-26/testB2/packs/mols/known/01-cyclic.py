"""Euler's cyclic squares: L_c(i, j) = c*i + j mod n for c = 1, ..., p - 1, where p is the smallest prime factor of n (for odd n this includes the pair i + j, 2i + j)."""


def solve(x):
    n = x["n"]
    p = 2
    while n % p:
        p += 1
    return [[[(c * i + j) % n for j in range(n)] for i in range(n)] for c in range(1, p)]
