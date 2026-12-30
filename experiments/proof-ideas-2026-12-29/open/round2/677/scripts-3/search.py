"""Finite check for Theorem 2: no counterexample with a pair x0 in A, y0 in B, x0 | 2*y0.
For each k<=147, m+1 <= M(k) (from bounds.py), B=(m,m+k] prime-free, enumerate anchors and
test lcm equality for every n in [x0-k, x0-1]."""
import math, sys, json, time
import numpy as np
from common import *

kmin = int(sys.argv[1]); kmax = int(sys.argv[2])
Mb = {int(a): b for a, b in json.load(open("mbound.json")).items()}
NMAX = 400_000
S = sieve(NMAX)
P = np.nonzero(S)[0]
primes = [int(p) for p in P]
spf = np.zeros(NMAX + 1, dtype=np.int64)
for p in primes:
    if p * p > NMAX:
        break
    sl = spf[p * p::p]
    sl[sl == 0] = p
spf_l = spf.tolist()


def divisors(x):
    fs = {}
    while x > 1:
        p = spf_l[x] or x
        fs[p] = fs.get(p, 0) + 1
        x //= p
    ds = [1]
    for p, e in fs.items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return ds


t0 = time.time()
tot_windows = tot_checks = 0
for k in range(kmin, kmax + 1):
    E = math.exp(logE(k, primes))
    Mk = Mb[k] * 1.0001 + 2  # safety margin; m+1 <= Mk
    mlim = int(Mk)
    windows = 0; checks = 0
    for a, b in zip(P[:-1], P[1:]):
        a = int(a); b = int(b)
        if a > mlim:
            break
        if b - a < k + 1:
            continue
        for m in range(max(a, k), min(b - k - 1, mlim) + 1):
            windows += 1
            B = list(range(m + 1, m + k + 1))
            LB = math.lcm(*B)
            cand = set()
            for y0 in B:
                for u in divisors(y0):
                    if u < 2:
                        continue
                    for v in (1, 2):
                        if v == 2 and u % 2 == 0:
                            continue
                        if u <= v:
                            continue
                        x0 = v * y0 // u
                        nhi = min(x0 - 1, m - k)
                        nlo = max(0, x0 - k)
                        if u / v >= 3:
                            # ratio type: n+1 <= E(k-1)/(u/v-E)
                            nhi = min(nhi, int(E * (k - 1) / (u / v - E)) - 1 + 1)
                        for n in range(nlo, nhi + 1):
                            cand.add(n)
            for n in cand:
                checks += 1
                if math.lcm(*range(n + 1, n + k + 1)) == LB:
                    print("SOLUTION", n, k, m, flush=True)
    tot_windows += windows; tot_checks += checks
    print(k, "mlim", mlim, "windows", windows, "checks", checks, round(time.time() - t0, 1), flush=True)
print("done", tot_windows, tot_checks)
