"""Affine-plane construction (Bose, via a resolvable transversal design): for g a prime power >= s, players (i, x) with i < s, x in GF(g), week a has the groups {(i, a*e_i + b)}; then the greedy method adds weeks."""
import random
import time
from itertools import product


def prime_power(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            return (p, e) if n == 1 else None
        p += 1
    return (n, 1) if n > 1 else None


def polymod(a, m, p):
    a = a[:]
    while len(a) >= len(m):
        c = a[-1]
        s = len(a) - len(m)
        for i, v in enumerate(m):
            a[s + i] = (a[s + i] - c * v) % p
        while a and a[-1] == 0:
            a.pop()
    return a


def field(p, e):
    f = [0, 1]
    if e > 1:
        for tail in product(range(p), repeat=e):
            f = list(tail) + [1]
            if f[0] and all(polymod(f, list(h) + [1], p) for d in range(1, e // 2 + 1) for h in product(range(p), repeat=d)):
                break
    vec = lambda i: [(i // p ** t) % p for t in range(e)]
    num = lambda v: sum(c * p ** t for t, c in enumerate(v))

    add = lambda i, j: num([(a + b) % p for a, b in zip(vec(i), vec(j))])

    def mul(i, j):
        r = [0] * (2 * e)
        for a, u in enumerate(vec(i)):
            for b, w in enumerate(vec(j)):
                r[a + b] = (r[a + b] + u * w) % p
        while r and r[-1] == 0:
            r.pop()
        r = polymod(r, f, p) if e > 1 else [r[0] % p] if r else []
        return num(r + [0] * (e - len(r)))
    return add, mul


def low(m):
    return (m & -m).bit_length() - 1


def pick(m, v, rng):
    r = rng.randrange(v)
    return low(m >> r) + r if m >> r else low(m)


def one_week(v, g, s, met, rng, tries=8):
    free = (1 << v) - 1
    groups = []
    for _ in range(g):
        best, opt = -1, 1 << 30
        for _ in range(tries):
            p = pick(free, v, rng)
            k = (free & ~met[p]).bit_count()
            if k < opt:
                best, opt = p, k
        p = best
        free &= ~(1 << p)
        grp, cand = [p], free & ~met[p]
        for need in range(s - 1, 0, -1):
            if cand.bit_count() < need:
                return None
            best, opt = -1, 1 << 30
            for _ in range(tries):
                c = pick(cand, v, rng)
                left = (cand & ~met[c]).bit_count()
                if left < need - 1:
                    continue
                k = (free & ~met[c]).bit_count()
                if k < opt:
                    best, opt = c, k
            if best < 0:
                return None
            grp.append(best)
            free &= ~(1 << best)
            cand &= ~met[best]
        groups.append(grp)
    return groups


def extend(g, s, weeks, t0, budget=1.6):
    v = g * s
    rng = random.Random(12345)
    met = [1 << p for p in range(v)]

    def add(wk):
        for grp in wk:
            m = 0
            for p in grp:
                m |= 1 << p
            for p in grp:
                met[p] |= m
    for wk in weeks:
        add(wk)
    top = (v - 1) // (s - 1)
    while len(weeks) < top:
        wk = None
        while wk is None and time.process_time() - t0 < budget:
            wk = one_week(v, g, s, met, rng)
        if wk is None:
            break
        weeks.append(wk)
        add(wk)
    return weeks


def solve(x):
    t0 = time.process_time()
    g, s = x["g"], x["s"]
    pe = prime_power(g)
    if not pe or g < s:
        return extend(g, s, [], t0)
    add, mul = field(*pe)
    ax = [[mul(a, i) for i in range(s)] for a in range(g)]
    plus = [[add(c, b) for b in range(g)] for c in range(g)]
    weeks = [[[i * g + plus[ax[a][i]][b] for i in range(s)] for b in range(g)] for a in range(g)]
    if g == s:
        weeks.append([[i * g + b for b in range(g)] for i in range(s)])
    return extend(g, s, weeks, t0)
