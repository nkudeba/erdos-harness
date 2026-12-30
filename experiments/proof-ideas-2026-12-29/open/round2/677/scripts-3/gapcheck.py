import numpy as np
from common import sieve

N = 2_100_000
S = sieve(N)
P = np.nonzero(S)[0]
g = np.diff(P)
mask = P[:-1] <= 2010760
i = np.argmax(g[mask])
print("max gap with lower prime <= 2010760:", g[mask][i], "at", P[i], P[i + 1])
# largest gap overall below N
j = np.argmax(g)
print("max gap below", N, ":", g[j], "at", P[j])
# check Schoenfeld-type statement numerically in range [2010761, N - 200]
bad = []
for a, b in zip(P[:-1], P[1:]):
    # any x in [a, b) with x > 2010760 and x*(1+1/16597) <= b means no prime in (x, x(1+1/16597))
    if b <= 2010760:
        continue
    x = max(a, 2010761)
    if x * (1 + 1 / 16597) <= b and b < N - 200:
        bad.append((a, b))
print("violations of (x, x(1+1/16597)) for 2010760 < x < N:", bad[:5], len(bad))
