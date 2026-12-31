"""Check of the lift lemma witnesses (hand proof in ANSWER.md).  For X in {A, B, C} (on n-1 vertices)
the hypothesis f0 = X fixes f on every graph with an isolated vertex: f(H + K1) = X(H).  Witness
W = Q + 2K1 (Q on n-2 vertices: K_{n-2} for X = A; a perfect matching, or P3 + matching, for B and C).
f(W) = 0 and each of the 2(n-2) pairs joining an isolated vertex of W to Q gives a graph with
f = 1, so s(f, W) >= 2(n-2).  This script recomputes f(W) and the 2(n-2) values from the definitions."""
import sys
def degs(adj): return [bin(a).count('1') for a in adj]
def X_of(X, H):      # H: adjacency list (bitmasks) on n-1 vertices
    d = degs(H); k = len(H)
    if X == 'A': return int(max(d) == k - 1)
    if X == 'B': return int(min(d) >= 1)
    return int(min(d) >= 1 and max(d) <= k - 2)
def f_lift(X, adj):  # adj on n vertices with an isolated vertex
    n = len(adj); d = degs(adj)
    i = d.index(0)
    H = []
    keep = [v for v in range(n) if v != i]
    for v in keep:
        m = 0
        for j, w in enumerate(keep):
            if (adj[v] >> w) & 1: m |= 1 << j
        H.append(m)
    return X_of(X, H)
for n in range(6, 12):
    for X in 'ABC':
        q = n - 2
        adj = [0] * n
        def add(a, b): adj[a] |= 1 << b; adj[b] |= 1 << a
        if X == 'A':
            for a in range(q):
                for b in range(a + 1, q): add(a, b)
        else:
            for a in range(0, q - 1, 2): add(a, a + 1)
            if q % 2: add(q - 3, q - 1)
        f0 = f_lift(X, adj)
        flips = 0
        for x in (q, q + 1):
            for u in range(q):
                adj[x] ^= 1 << u; adj[u] ^= 1 << x
                flips += f_lift(X, adj) != f0
                adj[x] ^= 1 << u; adj[u] ^= 1 << x
        print(f'n={n} X={X}: f(W)={f0}, sensitive joins {flips} = 2(n-2) = {2*(n-2)}: {flips == 2*(n-2)}')
