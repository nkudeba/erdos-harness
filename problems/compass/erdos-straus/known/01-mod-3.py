"""The identity for n = 2 mod 3."""


def solve(x):
    n = x["n"]
    return [n, (n + 1) // 3, n * (n + 1) // 3] if n % 3 == 2 else None
