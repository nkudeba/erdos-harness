"""Bipartite BFS-level labelling from a centre: even levels take the low labels 0, 1, ... and odd levels the high labels n-1, n-2, ..., each side in BFS order (the classical starting labelling, graceful for stars and some caterpillars)."""


def solve(x):
    n = x["n"]
    adj = [[] for _ in range(n)]
    for u, v in x["edges"]:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(a) for a in adj]
    layer, left = [i for i in range(n) if deg[i] <= 1], n
    while left > 2:
        left -= len(layer)
        nxt = []
        for u in layer:
            for w in adj[u]:
                deg[w] -= 1
                if deg[w] == 1:
                    nxt.append(w)
        layer = nxt
    root = layer[0]
    order, seen, lvl = [root], [False] * n, [0] * n
    seen[root] = True
    for u in order:
        for w in adj[u]:
            if not seen[w]:
                seen[w] = True
                lvl[w] = lvl[u] + 1
                order.append(w)
    f, lo, hi = [0] * n, 0, n - 1
    for v in order:
        if lvl[v] % 2 == 0:
            f[v], lo = lo, lo + 1
        else:
            f[v], hi = hi, hi - 1
    return f
