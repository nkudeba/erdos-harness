"""Large sets of integers in [1, N] with no three-term arithmetic progression (Salem-Spencer sets, r_3(N)). Exact bitset check."""
import math
import random

THETA = math.log(2) / math.log(3)


def instances(size, seed, k):
    rng = random.Random(seed * 15485863 + size)
    out, seen = [], set()
    while len(out) < k:
        n = rng.randrange(size, size + size // 2)
        if n not in seen:
            seen.add(n)
            out.append({"N": n})
    return out


def check(x, out):
    n = x["N"]
    if not isinstance(out, list) or len(out) < 2:
        return 0
    up, down = bytearray(n // 8 + 1), bytearray(n // 8 + 1)
    for v in out:
        if type(v) is not int or not 1 <= v <= n or up[v >> 3] >> (v & 7) & 1:
            return 0
        up[v >> 3] |= 1 << (v & 7)
        w = n - v
        down[w >> 3] |= 1 << (w & 7)
    hi, lo = int.from_bytes(up, "little"), int.from_bytes(down, "little")   # bit v of hi: v in the set; bit n - v of lo
    for y in out:                          # y the middle term: some d >= 1 with y + d and y - d both in the set
        if (hi >> (y + 1)) & (lo >> (n - y + 1)):
            return 0
    e = math.log(len(out)) / math.log(n)
    return min(1.0, max(0.0, (e - THETA) / (0.75 - THETA)))
