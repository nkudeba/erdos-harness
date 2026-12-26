"""The identities for n = 2 mod 3 and for n = 3 mod 4."""


def solve(x):
    n = x["n"]
    if n % 3 == 2:
        return [n, (n + 1) // 3, n * (n + 1) // 3]
    if n % 4 == 3:
        a = (n + 1) // 4
        return [a, a * n + 1, a * n * (a * n + 1)]
    return None
