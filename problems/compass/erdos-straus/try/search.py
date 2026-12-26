def solve(x):
    m, n = x["m"], x["n"]
    a = n // m
    while True:
        a += 1
        p, q = m * a - n, n * a
        if p <= 0:
            continue
        for b in range(q // p + 1, 2 * q // p + 1):
            s = p * b - q
            if s > 0 and q * b % s == 0:
                return [a, b, q * b // s]
