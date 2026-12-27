"""Bush/Bose orthogonal arrays OA(q^2, q+1, q, 2) over GF(q), then the standard recursive product CA(N1+N2; 2, k1*k2, v) sharing constant rows (q: least prime power >= v, extra symbols fused); the AETG greedy instead when smaller."""
import random
import time
from itertools import product


def field(q):
    p = next(d for d in range(2, q + 1) if q % d == 0)
    e = 1
    while p ** e < q:
        e += 1
    if p ** e != q:
        return None
    vec, num = lambda i: [(i // p ** t) % p for t in range(e)], lambda w: sum(c * p ** t for t, c in enumerate(w))

    def mul(i, j, f):              # product modulo the monic x^e + f(x)
        r = [0] * (2 * e)
        for a, u in enumerate(vec(i)):
            for b, w in enumerate(vec(j)):
                r[a + b] += u * w
        for s in range(2 * e - 1, e - 1, -1):
            for t, c in enumerate(f):
                r[s - e + t] -= r[s] * c
        return num([c % p for c in r[:e]])
    for f in product(range(p), repeat=e):
        M = [[mul(i, j, f) for j in range(q)] for i in range(q)]
        if all(M[i][j] for i in range(1, q) for j in range(1, q)):         # no zero divisors: f is irreducible
            return [[num([(a + b) % p for a, b in zip(vec(i), vec(j))]) for j in range(q)] for i in range(q)], M


def oa(q, F, wide):
    add, mul = F
    return [[add[mul[a][j]][b] for j in range(q)] + ([a] if wide else []) for a in range(q) for b in range(q)], not wide


def prod(A, B):
    (ra, ca), (rb, cb) = A, B
    return ([[x for x in r for _ in range(len(rb[0]))] for r in ra] +
            [r * len(ra[0]) for r in rb if not (ca and cb and len(set(r)) == 1)], ca or cb)


def algebraic(k, v):
    q = v
    while field(q) is None:
        q += 1
    F = field(q)
    n, t, u = min((t * q * q - q * max(0, u - 1), t, u) for t in range(1, 12) for u in range(t + 1)
                  if (q + 1) ** (t - u) * q ** u >= k)
    A = None
    for i in range(t):
        B = oa(q, F, i >= u)
        A = B if A is None else prod(A, B)
    return [[min(a, v - 1) for a in r[:k]] for r in A[0]]


def aetg(k, v, t0, budget, seed):
    rng = random.Random(seed)
    full = (1 << (k * v)) - 1
    G = [[full & ~(((1 << v) - 1) << (d * v)) for a in range(v)] for d in range(k)]
    left = k * (k - 1) // 2 * v * v
    rows, cols, tries = [], list(range(k)), 50
    while left:
        t1 = time.process_time()
        cnt = [G[d][a].bit_count() for d in range(k) for a in range(v)]
        top = max(cnt)
        starts = [i for i in range(k * v) if cnt[i] == top]
        best, gain = None, -1
        for _ in range(tries):
            d0, a0 = divmod(rng.choice(starts), v)
            row = [0] * k
            row[d0] = a0
            R = 1 << (d0 * v + a0)
            rng.shuffle(cols)
            for d in cols:
                if d != d0:
                    sc = [(G[d][a] & R).bit_count() for a in range(v)]
                    m = max(sc)
                    a = rng.choice([a for a in range(v) if sc[a] == m])
                    row[d] = a
                    R |= 1 << (d * v + a)
            new = sum((G[d][a] & R).bit_count() for d, a in enumerate(row)) // 2
            if new > gain:
                best, gain, keep = row, new, R
        for d, a in enumerate(best):
            G[d][a] &= ~keep
        rows.append(best)
        left -= gain
        rest, spent = budget - (time.process_time() - t0), time.process_time() - t1
        tries = max(1, min(50, int(tries * rest / ((2 + left / max(1, gain)) * spent + 1e-9))))
    return rows


def greedy(x):
    t0, best, seed = time.process_time(), None, 0
    while True:
        t1 = time.process_time()
        rows, seed = aetg(x["k"], x["v"], t0, 1.6, seed), seed + 1
        best = rows if best is None or len(rows) < len(best) else best
        if 2 * (time.process_time() - t1) > 1.6 - (time.process_time() - t0):
            return best


def solve(x):
    a, g = algebraic(x["k"], x["v"]), greedy(x)
    return g if len(g) < len(a) else a
