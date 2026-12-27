"""Re-implementation (prime q only) of CAs::RMScopies(q, m) for m >= 2 from the package's R source as quoted on
GitHub (ugroempi/CAs, R/RMScopies.R): RMS array, columns 0..m-1 copied with +1 on the B2 rows, layers of q^2 rows
(pairs (i, e), e = 2..q-1; direction dirs[s] for the s-th pair of a layer; background y.(1,0)), and a final row
(0^k0, 1^m).  With 'ext' it also appends an initial new column (copy of column m, +1 on B2) and one extra layer for
the pairs (m, e), e = 2..q-1, written after the base rows (for extls ... init NB).
usage: rmscopies_m.py q m out.txt [ext]"""
import sys, itertools
q, m, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
ext = len(sys.argv) > 4 and sys.argv[4] == "ext"
k0 = q * q + q + 1; k = k0 + m
def mulx(vec, c):
    a0, a1, a2 = vec
    return [(a2 * c[0]) % q, (a0 + a2 * c[1]) % q, (a1 + a2 * c[2]) % q]
for c in itertools.product(range(q), repeat=3):
    if c[0] == 0: continue
    cur, seen = [1, 0, 0], set()
    for i in range(q ** 3 - 1):
        seen.add(tuple(cur)); cur = mulx(cur, c)
    if len(seen) == q ** 3 - 1 and cur == [1, 0, 0]: break
P = []; cur = [1, 0, 0]
for j in range(k0): P.append(cur); cur = mulx(cur, c)
X = [x for x in itertools.product(range(q), repeat=3) if any(x)]
dot = lambda x, p: sum(a * b for a, b in zip(x, p)) % q
B1 = [[dot(x, P[j]) for j in range(k0)] for x in X]
B2 = [[dot(x, P[k0 - 1 - j]) for j in range(k0)] for x in X]
aus = [[0] * k0 + [0] * m] + [r + r[:m] for r in B1] + [r + [(a + 1) % q for a in r[:m]] for r in B2]
act = [(i, e) for e in range(2, q) for i in range(m)]
layers = [[(i, e) for i in range(m)] for e in range(2, q)] if m <= q else [act[s:s + q] for s in range(0, len(act), q)]
dirs = [(1, 0), (0, 1)] + [(1, j) for j in range(1, q)]
Y = [(y1, y2) for y2 in range(q) for y1 in range(q)]
def layer_rows(lay, K, col_of_copy):
    rows = []
    for y in Y:
        f0 = (y[0] * dirs[0][0] + y[1] * dirs[0][1]) % q
        r = [f0] * K
        for s, (i, e) in enumerate(lay, start=1):
            f = (y[0] * dirs[s][0] + y[1] * dirs[s][1]) % q
            r[i] = f; r[col_of_copy(i)] = (f + e) % q
        rows.append(r)
    return rows
extra = []
for lay in layers: extra += layer_rows(lay, k, lambda i: k0 + i)
rows = aus + extra + [[0] * k0 + [1] * m]
NB = len(rows)
if ext:
    lo, hi = 1 + len(X), 2 * len(X)
    rows = [r + [((r[m] + 1) % q if lo <= n <= hi else r[m])] for n, r in enumerate(rows)]
    rows += layer_rows([(m, e) for e in range(2, q)], k + 1, lambda i: k)
with open(out, "w") as f:
    f.write(f"# NB={NB} RMScopies re-implementation q={q} m={m}: CA({NB};3,{k},{q})" + (f" + initial column {k} and {len(rows)-NB} layer rows" if ext else "") + "\n")
    for r in rows: f.write(" ".join(map(str, r)) + "\n")
print("NB", NB, "rows", len(rows), "k", k + (1 if ext else 0))
