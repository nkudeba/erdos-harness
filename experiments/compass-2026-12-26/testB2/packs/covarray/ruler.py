"""Covering arrays of strength 2: N rows of k symbols from 0..v-1 such that every two columns show all v*v ordered pairs.
No orthogonal array has more than v + 1 columns, so N >= L = v*v + 1 here; a uniformly random array is expected to
miss less than one pair once N reaches T. The mark is linear in 1/N: (1/N - 1/T) / (1/L - 1/T), 1 at L and 0 at T."""
import math
import random
from operator import add

VS = (3, 4, 5, 6, 7)


def levels(k, v):
    low = v * v + 1
    top = math.ceil(math.log(k * (k - 1) / 2 * v * v) / math.log(v * v / (v * v - 1)))
    return low, top


def instances(size, seed, k):
    """v symbols from 3 to 7 and k columns with k*v in [size, 2 size) and k >= v + 2 (below that an orthogonal array settles it)."""
    rng = random.Random(seed)
    pool = [(c, v) for v in VS for c in range(v + 2, 2 * size) if size <= c * v < 2 * size]
    out = rng.sample(pool, min(k, len(pool)))
    return [{"k": c, "v": v} for c, v in out]


def check(x, out):
    k, v = x["k"], x["v"]
    if not (isinstance(out, list) and out) or k < 2 or v < 2:
        return 0
    low, top = levels(k, v)
    if len(out) >= top:
        return 0
    syms, ints = set(range(v)), {int}
    for row in out:
        if not (isinstance(row, list) and len(row) == k and set(map(type, row)) == ints and set(row) <= syms):
            return 0
    cols = [list(c) for c in zip(*out)]
    scaled = [[v * a for a in c] for c in cols]
    need = v * v
    for i in range(k - 1):
        s = scaled[i]
        for j in range(i + 1, k):
            if len(set(map(add, s, cols[j]))) < need:
                return 0
    n = len(out)
    return max(0.0, min(1.0, (1 / n - 1 / top) / (1 / low - 1 / top)))
