"""Local search by label swaps (hill climbing on the number of distinct differences, sideways moves allowed, most moves aimed at a missing difference), started from the bipartite BFS-level labelling, for 1.2 s of CPU."""
import random
import time


def solve(x):
    t0 = time.process_time()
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
    rng = random.Random(n)
    pos = [0] * n
    for v in range(n):
        pos[f[v]] = v
    cnt = [0] * n
    for u, v in x["edges"]:
        cnt[abs(f[u] - f[v])] += 1
    miss, mpos = [], [-1] * n
    for d in range(1, n):
        if cnt[d] == 0:
            mpos[d] = len(miss)
            miss.append(d)
    it = 0
    while miss:
        it += 1
        if (it & 255) == 0 and time.process_time() - t0 > 1.2:
            break
        if rng.random() < 0.8:
            d = miss[rng.randrange(len(miss))]
            a = rng.randrange(n)
            b = adj[a][rng.randrange(len(adj[a]))]
            nl = f[b] + d if rng.random() < 0.5 else f[b] - d
            if nl < 0 or nl >= n:
                continue
            u, v = a, pos[nl]
            if u == v:
                continue
        else:
            u, v = rng.randrange(n), rng.randrange(n)
            if u == v:
                continue
        fu, fv = f[u], f[v]
        ch = [(abs(fu - f[w]), abs(fv - f[w])) for w in adj[u] if w != v]
        ch += [(abs(fv - f[w]), abs(fu - f[w])) for w in adj[v] if w != u]
        delta = 0
        for o, p in ch:
            cnt[o] -= 1
            if cnt[o] == 0:
                delta -= 1
        for o, p in ch:
            if cnt[p] == 0:
                delta += 1
            cnt[p] += 1
        if delta < 0:
            for o, p in ch:
                cnt[p] -= 1
            for o, p in ch:
                cnt[o] += 1
            continue
        f[u], f[v] = fv, fu
        pos[fv], pos[fu] = u, v
        for o, p in ch:
            for d in (o, p):
                if cnt[d] == 0:
                    if mpos[d] < 0:
                        mpos[d] = len(miss)
                        miss.append(d)
                elif mpos[d] >= 0:
                    i, last = mpos[d], miss.pop()
                    if last != d:
                        miss[i] = last
                        mpos[last] = i
                    mpos[d] = -1
    return f
