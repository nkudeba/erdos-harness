def solve(x):
    n = x["n"]
    k = n + 1
    if k % 3 == 0:
        t = k // 3
        return [t, n, n * t]
    return None
