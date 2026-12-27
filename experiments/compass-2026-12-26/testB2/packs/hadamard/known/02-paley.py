"""Paley's constructions (1933) over a prime field: order q+1 for a prime q = 3 mod 4 (type I) and 2(q+1) for a prime q = 1 mod 4 (type II), then Sylvester doubling."""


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


def nonresidues(q):
    sq = {x * x % q for x in range(1, q)}
    a = 0
    for d in range(1, q):
        if d not in sq:
            a |= 1 << d
    return a


def rotations(a, q):
    full = (1 << q) - 1
    return [((a << i) | (a >> (q - i))) & full for i in range(q)]


def paley1(q):
    # H = I + C, C = [[0, 1^T], [-1, Q]], Q[i][j] = chi(j - i); bit 1 marks an entry -1
    return [0] + [1 | (r << 1) for r in rotations(nonresidues(q), q)]


def paley2(q):
    # C symmetric conference matrix of order q+1; H = C (x) [[1,1],[1,-1]] + I (x) [[1,-1],[-1,-1]]
    m = q + 1
    cneg = [0] + [r << 1 for r in rotations(nonresidues(q), q)]
    odd = int("10" * m, 2)
    rows = []
    for i, c in enumerate(cneg):
        s = int(format(c, "b").replace("1", "11").replace("0", "00"), 2) if c else 0
        rows.append(s | (1 << (2 * i + 1)))
        rows.append((s ^ odd) | (3 << (2 * i)))
    return rows


def double(rows, m):
    full = (1 << m) - 1
    return [r | (r << m) for r in rows] + [r | ((r ^ full) << m) for r in rows], 2 * m


def solve(x):
    n = x["n"]
    m, e = n, 0
    while True:
        rows = None
        if m == 1:
            rows = [0]
        elif m == 2:
            rows = [0, 2]
        elif m % 4 == 0 and isprime(m - 1):
            rows = paley1(m - 1)
        elif m % 8 == 4 and isprime(m // 2 - 1):
            rows = paley2(m // 2 - 1)
        if rows is not None:
            for _ in range(e):
                rows, m = double(rows, m)
            return rows
        if m % 2:
            return None
        m, e = m // 2, e + 1
