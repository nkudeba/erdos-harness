"""MacNeish's theorem (1922): if n = q_1 q_2 ... q_r with prime powers q_i, take the q_i - 1 squares a*x + y over GF(q_i) and form direct products, giving min(q_i) - 1 squares."""
from itertools import product


def factor(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            q, e = 1, 0
            while n % p == 0:
                n //= p
                q *= p
                e += 1
            out.append((p, e, q))
        p += 1
    if n > 1:
        out.append((n, 1, n))
    return out


def polymul(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i + j] = (r[i + j] + u * v) % p
    return r


def polymod(a, m, p):
    a = a[:]
    inv = pow(m[-1], p - 2, p)
    while len(a) >= len(m):
        c = a[-1] * inv % p
        s = len(a) - len(m)
        for i, v in enumerate(m):
            a[s + i] = (a[s + i] - c * v) % p
        while a and a[-1] == 0:
            a.pop()
    return a


def irreducible(p, e):
    if e == 1:
        return [0, 1]
    for tail in product(range(p), repeat=e):
        f = list(tail) + [1]
        if f[0] == 0:
            continue
        ok = True
        for d in range(1, e // 2 + 1):
            for g in product(range(p), repeat=d):
                if not polymod(f, list(g) + [1], p):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return f


def field(p, e):
    """Addition and multiplication tables of GF(p^e); element i <-> base-p digits of i as polynomial coefficients."""
    q = p ** e
    vec = [[(i // p ** t) % p for t in range(e)] for i in range(q)]
    num = lambda v: sum(c * p ** t for t, c in enumerate(v))
    add = [[num([(a + b) % p for a, b in zip(vec[i], vec[j])]) for j in range(q)] for i in range(q)]
    f = irreducible(p, e)
    mul = [[0] * q for _ in range(q)]
    for i in range(q):
        for j in range(i, q):
            r = polymod(polymul(vec[i], vec[j], p), f, p) if e > 1 else [vec[i][0] * vec[j][0] % p]
            mul[i][j] = mul[j][i] = num(r + [0] * (e - len(r)))
    return add, mul


def solve(x):
    n = x["n"]
    fs = factor(n)
    m = min(q for _, _, q in fs) - 1
    squares = None
    size = 1
    for p, e, q in fs:
        add, mul = field(p, e)
        local = [[[add[mul[a][i]][j] for j in range(q)] for i in range(q)] for a in range(1, m + 1)]
        if squares is None:
            squares, size = local, q
            continue
        new = []
        for S, T in zip(squares, local):
            rows = []
            for i2 in range(q):
                for i1 in range(size):
                    s, t = S[i1], T[i2]
                    rows.append([a + size * b for b in t for a in s])
            new.append(rows)
        squares, size = new, size * q
    return squares
