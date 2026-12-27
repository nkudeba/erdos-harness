"""Strength-3 covering arrays with 2q^3 - 1 rows and q^2+q+1 columns from two m-sequence blocks (the shape of the
Raaphorst-Moura-Stevens construction; the second block here uses a multiplier r found by search, which may differ
from theirs).  Rows: the zero row, then x = a^i (block 1: Tr(x a^j)), then x = a^i (block 2: Tr(x a^{r j})), where a is
primitive in GF(q^3) and Tr is the trace to GF(q).  Columns j = 0..q^2+q.  Block 1 covers every triple of columns whose
points <a^j> are not collinear in PG(2,q); r is chosen so that no triple is collinear in both embeddings.
usage: rms.py q out.txt"""
import sys, itertools
q = int(sys.argv[1]); out = sys.argv[2]
p = next(d for d in range(2, q + 1) if q % d == 0); e = 0; t = q
while t > 1: t //= p; e += 1
E = 3 * e; Q3 = q ** 3; n = q * q + q + 1
# GF(p^E) as integers base p (coefficient vectors), modulo a primitive polynomial of degree E
def polymulmod(a, b, mod):
    # a, b: lists of E coefficients (low first); mod: monic list of E+1 coefficients
    r = [0] * (2 * E - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y: r[i + j] = (r[i + j] + x * y) % p
    for i in range(2 * E - 2, E - 1, -1):
        c = r[i]
        if c:
            for j in range(E + 1):
                r[i - E + j] = (r[i - E + j] - c * mod[j]) % p
    return r[:E]
def find_primitive():
    for code in range(p ** E):
        mod = [(code // p ** i) % p for i in range(E)] + [1]
        if mod[0] == 0: continue
        x = [0] * E; x[1 % E] = 1 if E > 1 else 0
        cur = [1] + [0] * (E - 1); seen = set()
        ok = True
        for i in range(p ** E - 1):
            key = tuple(cur)
            if key in seen: ok = False; break
            seen.add(key)
            cur = polymulmod(cur, x, mod)
        if ok and cur == [1] + [0] * (E - 1) and len(seen) == p ** E - 1:
            return mod
mod = find_primitive()
x = [0] * E; x[1] = 1
pw = [[1] + [0] * (E - 1)]
for i in range(Q3 - 2): pw.append(polymulmod(pw[-1], x, mod))
idx = {tuple(v): i for i, v in enumerate(pw)}
def add(a, b): return [(u + w) % p for u, w in zip(a, b)]
def power_index(i): return pw[i % (Q3 - 1)]
# trace to GF(q): y + y^q + y^{q^2}; y = a^i -> exponents i, iq, iq^2
def trace(i):
    s = [0] * E
    for f in (1, q, q * q): s = add(s, power_index(i * f))
    return tuple(s)
# subfield GF(q) = {0} u {a^(k n)}: index its elements as symbols, 0 -> 0
sub = {tuple([0] * E): 0}
for kk in range(q - 1): sub[tuple(pw[(kk * n) % (Q3 - 1)])] = kk + 1
s = [sub[trace(i)] for i in range(Q3 - 1)]
# collinearity: points j1,j2,j3 (mod n) collinear iff a^j1, a^j2, a^j3 dependent over GF(q).
# Lines of the Singer representation: L_c = {j : Tr(a^(j + c)) = 0} for c in Z_n.
lines = [frozenset(j for j in range(n) if s[(j + c) % (Q3 - 1)] == 0) for c in range(n)]
assert all(len(L) == q + 1 for L in lines)
def good_multiplier(r):
    from math import gcd
    if gcd(r, n) != 1: return False
    img = [frozenset((r * j) % n for j in L) for L in lines]
    for A in img:
        for L in lines:
            if len(A & L) >= 3: return False
    return True
r = next((r for r in range(2, n) if good_multiplier(r)), None)
if r is None:
    print("no multiplier found"); sys.exit(1)
rows = [[0] * n]
for i in range(Q3 - 1): rows.append([s[(i + j) % (Q3 - 1)] for j in range(n)])
for i in range(Q3 - 1): rows.append([s[(i + r * j) % (Q3 - 1)] for j in range(n)])
with open(out, "w") as f:
    f.write(f"# CA({len(rows)};3,{n},{q}) from two m-sequence blocks over GF({q}^3), multiplier r={r}, primitive poly {mod}\n")
    for row in rows: f.write(" ".join(map(str, row)) + "\n")
print("q", q, "r", r, "N", len(rows), "k", n)
