"""Graceful labellings of uniformly random labelled trees. The check recomputes every edge difference from the labels."""
import heapq
import math
import random


def tree(n, rng):
    """The tree of a uniformly random Pruefer sequence, edges shuffled and each written in a random direction."""
    code = [rng.randrange(n) for _ in range(n - 2)]
    deg = [1] * n
    for c in code:
        deg[c] += 1
    leaves = [i for i in range(n) if deg[i] == 1]
    heapq.heapify(leaves)
    edges = []
    for c in code:
        u = heapq.heappop(leaves)
        edges.append([u, c])
        deg[c] -= 1
        if deg[c] == 1:
            heapq.heappush(leaves, c)
    edges.append([heapq.heappop(leaves), heapq.heappop(leaves)])
    rng.shuffle(edges)
    return [e if rng.random() < 0.5 else e[::-1] for e in edges]


def instances(size, seed, k):
    rng = random.Random(seed * 7919 + size)
    out = []
    for _ in range(k):
        n = size + rng.randrange(size // 20 + 1)
        out.append({"n": n, "edges": tree(n, rng)})
    return out


def check(x, out):
    n, edges = x["n"], x["edges"]
    if not isinstance(out, list) or len(out) != n:
        return 0
    seen = bytearray(n)
    for v in out:
        if type(v) is not int or not 0 <= v < n or seen[v]:
            return 0
        seen[v] = 1
    m = (n - 1) - len({abs(out[u] - out[v]) for u, v in edges})
    return max(0.0, 1.0 - math.log1p(m) / math.log1p(2 * n // 5))
