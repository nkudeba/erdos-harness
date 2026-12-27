"""The incidence matrix of the projective plane PG(2, p) for the largest prime p with p^2 + p + 1 <= n (Reiman; Brown, Erdos-Renyi-Sos), then the remaining rows and columns filled greedily (row by row, then column by column)."""
import math
import random


def isprime(q):
    return q > 1 and all(q % d for d in range(2, math.isqrt(q) + 1))


def plane(p):
    inv = [0] + [pow(a, p - 2, p) for a in range(1, p)]
    vecs = [(a, b, 1) for a in range(p) for b in range(p)] + [(a, 1, 0) for a in range(p)] + [(1, 0, 0)]
    rows = []
    for a, b, c in vecs:                  # points (x, y, 1) -> x p + y, (x, 1, 0) -> p^2 + x, (1, 0, 0) -> p^2 + p
        pts = []
        if b:
            pts += [x * p + (-(a * x + c) * inv[b]) % p for x in range(p)]
        elif a:
            x = (-c * inv[a]) % p
            pts += [x * p + y for y in range(p)]
        if a:
            pts.append(p * p + (-b * inv[a]) % p)
        elif not b:
            pts += [p * p + x for x in range(p)]
        if not a:
            pts.append(p * p + p)
        rows.append(pts)
    return rows


def fill(n, rows, todo, cap, rng):
    full = (1 << n) - 1
    C, R = [0] * n, [0] * n
    for r, row in enumerate(rows):
        for c in row:
            C[r] |= 1 << c
            R[c] |= 1 << r
    for r in todo:
        S = 0
        for c in rows[r]:
            S |= R[c]
        S &= ~(1 << r)
        B = C[r]
        while S:
            low = S & -S
            B |= C[low.bit_length() - 1]
            S ^= low
        rot = rng.randrange(n)
        while len(rows[r]) < cap:
            av = ~(((B >> rot) | (B << (n - rot))) & full) & full
            if not av:
                break
            j = ((av & -av).bit_length() - 1 + rot) % n
            rows[r].append(j)
            C[r] |= 1 << j
            s = R[j]
            R[j] |= 1 << r
            while s:
                low = s & -s
                B |= C[low.bit_length() - 1]
                s ^= low
            B |= 1 << j


def solve(x):
    n = x["n"]
    rng = random.Random(n)
    p, q = 2, 3
    while q * q + q + 1 <= n:
        if isprime(q):
            p = q
        q += 1
    P = p * p + p + 1
    rows = plane(p) + [[] for _ in range(n - P)]
    cap = (1 + math.isqrt(4 * n - 3)) // 2 + 1
    fill(n, rows, range(P, n), cap, rng)
    cols = [[] for _ in range(n)]
    for r, row in enumerate(rows):
        for c in row:
            cols[c].append(r)
    fill(n, cols, range(P, n), cap, rng)
    rows = [[] for _ in range(n)]
    for c, col in enumerate(cols):
        for r in col:
            rows[r].append(c)
    return rows
