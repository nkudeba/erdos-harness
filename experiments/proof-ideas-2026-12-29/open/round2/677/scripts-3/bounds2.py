import math, sys
from common import *

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
S = sieve(12 * KMAX + 100)
primes = [int(p) for p in np.nonzero(S)[0]]
types = [(4, 3)]
worst = {}
for k in range(2, KMAX + 1):
    E = math.exp(logE(k, primes))
    for (u, v) in types:
        su = k - ceil_div(k, u)
        b = math.exp(W_bound(k, u, v, primes) / su)
        if u / v > E:
            n1 = E * (k - 1) / (u / v - E)
            b = min(b, E * (n1 - 1 + k) - k + 1)
        key = (u, v)
        if key not in worst or b / k > worst[key][0]:
            worst[key] = (b / k, k)
for key in types:
    print(key, "max (m+1)/k bound = %.0f at k=%d" % worst[key])
