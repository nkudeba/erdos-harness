import sys
from fractions import Fraction as Q
mine_f, theirs_f, N, P = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
mine = {}
for l in open(mine_f):
    m, c, d, k = map(int, l.split()); mine[c, d, m] = k
th = {}
for l in open(theirs_f):
    if l[0].isdigit():
        c, d, m, k = map(int, l.split()); th[c, d, m] = k
n = 1 + max(max(k[0], k[1]) for k in mine)
print("N", N, "classes", n, "entries", len(mine), "equal", mine == {k: v for k, v in th.items() if k[2] <= N and v})
X = Q(10**7, P); x = float(X)
F = [[sum(v * x**k[2] for k, v in mine.items() if k[:2] == (c, d)) for d in range(n)] for c in range(n)]
y = [1.0] * n
for _ in range(5000):
    z = [sum(F[c][d] * y[d] for d in range(n)) + y[c] for c in range(n)]; s = max(z); y = [a / s for a in z]
Y = [int(a * 10**15) for a in y]
E = [[sum(v * X**k[2] for k, v in mine.items() if k[:2] == (c, d)) for d in range(n)] for c in range(n)]
print("  mu >=", P / 1e7, "exact inequality:", any(Y) and all(sum(E[c][d] * Y[d] for d in range(n)) >= Y[c] for c in range(n)))
