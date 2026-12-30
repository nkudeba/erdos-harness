"""Finite check for the extra anchor type (u,v)=(4,3): pairs x0 in A, y0 in B with 4*x0 = 3*y0.
For k<=147, m+1 <= exp(W(k,4,3)/s_4), B prime-free; test every n in [x0-k, x0-1]."""
import math, sys, time
import numpy as np
from common import *

kmin = int(sys.argv[1]); kmax = int(sys.argv[2])
NMAX = 800_000
S = sieve(NMAX)
P = np.nonzero(S)[0]
primes = [int(p) for p in P]
t0 = time.time()
maxlim = 0
for k in range(kmin, kmax + 1):
    su = k - ceil_div(k, 4)
    Mk = math.exp(W_bound(k, 4, 3, primes) / su) * 1.0001 + 2
    mlim = int(Mk)
    maxlim = max(maxlim, mlim)
    assert mlim + k + 200 < NMAX
    windows = checks = 0
    for a, b in zip(P[:-1], P[1:]):
        a = int(a); b = int(b)
        if a > mlim:
            break
        if b - a < k + 1:
            continue
        for m in range(max(a, k), min(b - k - 1, mlim) + 1):
            windows += 1
            LB = None
            for y0 in range(m + 1, m + k + 1):
                if y0 % 4:
                    continue
                x0 = 3 * y0 // 4
                for n in range(max(0, x0 - k), min(x0 - 1, m - k) + 1):
                    checks += 1
                    if LB is None:
                        LB = math.lcm(*range(m + 1, m + k + 1))
                    if math.lcm(*range(n + 1, n + k + 1)) == LB:
                        print("SOLUTION", n, k, m, flush=True)
    print(k, "mlim", mlim, "windows", windows, "checks", checks, round(time.time() - t0, 1), flush=True)
print("done; max mlim", maxlim)
