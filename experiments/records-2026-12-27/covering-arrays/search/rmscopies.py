"""Re-implementation, from the description of R package CAs::RMScopies (Groemping; m>0 part by Bergeron, 2026), of
RMScopies(q, m=1) for a PRIME q:  zero row, B1 = X P^T, B2 = X P_reversed^T (X = nonzero vectors of GF(q)^3, P = first
q^2+q+1 powers of a primitive element of GF(q^3) as coefficient rows), column 0 copied as a new column with +1 on the B2
rows, plus q^2 (q-2) rows (col0 = a, new = a+e, all other columns s; a, s in GF(q), e = 2..q-1).
usage: rmscopies.py q out.txt   (writes N = 2q^3-1 + q^2(q-2) rows, k = q^2+q+2 columns; header gives NB = 2q^3-1)"""
import sys, itertools
q = int(sys.argv[1]); out = sys.argv[2]
assert all(q % d for d in range(2, q)), "prime q only"
k0 = q * q + q + 1
def mulx(vec, c):  # multiply polynomial (c0 + c1 x + c2 x^2) by x modulo x^3 - c[2]x^2 - c[1]x - c[0]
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
rows = [[0] * k0 + [0]] + [r + [r[0]] for r in B1] + [r + [(r[0] + 1) % q] for r in B2]
NB = len(rows)
for a in range(q):
    for e in range(2, q):
        for s in range(q):
            rows.append([a] + [s] * (k0 - 1) + [(a + e) % q])
with open(out, "w") as f:
    f.write(f"# NB={NB} CA({len(rows)};3,{k0+1},{q}) re-implementation of RMScopies(q={q}, m=1); primitive cubic coefficients {c}\n")
    for r in rows: f.write(" ".join(map(str, r)) + "\n")
print("N", len(rows), "k", k0 + 1, "NB", NB)
