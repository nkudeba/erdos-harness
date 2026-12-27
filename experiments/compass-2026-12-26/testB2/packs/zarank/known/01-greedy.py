"""Greedy insertion: row by row, add every one that keeps the matrix free of 2 by 2 all-ones submatrices, scanning the columns cyclically from a random start, up to the row degree (1 + sqrt(4n - 3)) / 2 of the Reiman bound."""
import math
import random


def solve(x):
    n = x["n"]
    rng = random.Random(n)
    cap = (1 + math.isqrt(4 * n - 3)) // 2 + 1
    full = (1 << n) - 1
    C, R, rows = [0] * n, [0] * n, [[] for _ in range(n)]
    for r in range(n):
        B, rot = 0, rng.randrange(n)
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
    return rows
