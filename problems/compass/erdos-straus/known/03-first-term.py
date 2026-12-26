"""The first denominator is (n + r)/4 with r = 3 or 7, and the rest comes from a divisor of its square."""
def square_divisors(a):
    """The divisors of a*a."""
    out, p = [1], 2
    while a > 1:
        if p * p > a:
            p = a
        e = 0
        while a % p == 0:
            a, e = a // p, e + 1
        if e:
            out = [d * p ** i for d in out for i in range(2 * e + 1)]
        p += 1
    return sorted(out)


def solve(x):
    n = x["n"]
    for r in (3, 7) if n % 4 == 1 else (1, 5):
        a = (n + r) // 4
        t = n * a
        for d in square_divisors(a):
            for e in (d, d * n):
                if (t + e) % r == 0 and (t + t * t // e) % r == 0:
                    return [a, (t + e) // r, (t + t * t // e) // r]
    return None
