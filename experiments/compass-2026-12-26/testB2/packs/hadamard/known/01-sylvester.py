"""Sylvester's construction (1867): for n a power of 2, double H -> [[H, H], [H, -H]] starting from the 1x1 matrix [1]."""


def solve(x):
    n = x["n"]
    if n < 1 or n & (n - 1):
        return None
    rows, m = [0], 1
    while m < n:
        full = (1 << m) - 1
        rows = [r | (r << m) for r in rows] + [r | ((r ^ full) << m) for r in rows]
        m *= 2
    return rows
