"""Develop a partition-type starter under a sharply 3-transitive group on v symbols and add v constant rows.
v=3: S3, v=4: S4, v=5: A5, v = q+1 for a prime q >= 5: PGL(2,q) on the projective line {0..q-1, inf=q}.
usage: develop_group.py starter.json out.txt"""
import sys, json, itertools
d = json.load(open(sys.argv[1]))
v, A = d["v"], d["starter"]
k = len(A[0])
def parity(p):
    s, seen = 0, [False] * len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, L = i, 0
            while not seen[j]:
                seen[j] = True; j = p[j]; L += 1
            s += L - 1
    return s % 2
if v in (3, 4):
    G = list(itertools.permutations(range(v)))
elif v == 5:
    G = [p for p in itertools.permutations(range(5)) if parity(p) == 0]
else:
    q = v - 1
    INF = q
    G = set()
    for a, b, c, dd in itertools.product(range(q), repeat=4):
        if (a * dd - b * c) % q == 0: continue
        img = []
        for x in range(q + 1):
            if x == INF:
                img.append(INF if c == 0 else a * pow(c, -1, q) % q)
            else:
                den = (c * x + dd) % q
                img.append(INF if den == 0 else (a * x + b) * pow(den, -1, q) % q)
        G.add(tuple(img))
    G = sorted(G)
assert len(G) == v * (v - 1) * (v - 2), (len(G), v)
rows = [[g[a] for a in r] for g in G for r in A] + [[s] * k for s in range(v)]
with open(sys.argv[2], "w") as f:
    f.write(f"# CA({len(rows)};3,{k},{v}) developed from a {len(A)}x{k} starter under a sharply 3-transitive group of order {len(G)} plus {v} constant rows\n")
    for r in rows: f.write(" ".join(map(str, r)) + "\n")
print(len(rows), k)
