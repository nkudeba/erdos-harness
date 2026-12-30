"""Check numerically: W(k,u,v)/s_u - log k - 2.0777(u+v) <= 1.80 on a grid,
and sigma(u)*K/s_u, extra terms, used in the analytic proof."""
import math
from common import *

S = sieve(2_000_000)
primes = [int(p) for p in np.nonzero(S)[0]]
worst = (-1e9, None)
for k in list(range(2, 200)) + [250, 400, 700, 1000, 2000, 5000]:
    for u in range(2, 41):
        for v in range(1, u):
            if math.gcd(u, v) != 1:
                continue
            if (k - 1) * (u + v) > 1_990_000:
                continue
            su = k - ceil_div(k, u)
            W = W_bound(k, u, v, primes)
            val = W / su - math.log(k) - 2.0777 * (u + v)
            if val > worst[0]:
                worst = (val, (k, u, v))
print("max of W/s_u - log k - 2.0777(u+v):", worst)


def sigma(u):
    s = 0.0
    x = u
    p = 2
    while p * p <= x:
        if x % p == 0:
            s += math.log(p) / (p - 1)
            while x % p == 0:
                x //= p
        p += 1
    if x > 1:
        s += math.log(x) / (x - 1)
    return s

# term (ii): K*sigma(u)/s_u
w2 = max((k // u) * sigma(u) / (k - ceil_div(k, u)), (k, u)) if False else None
best = (0, None)
for k in range(2, 3000):
    for u in range(2, 200):
        su = k - ceil_div(k, u)
        t = (k // u) * sigma(u) / su
        if t > best[0]:
            best = (t, (k, u))
print("max K*sigma(u)/s_u:", best)
best = (0, None)
for k in range(2, 3000):
    for u in range(2, 200):
        su = k - ceil_div(k, u)
        K = k // u
        t = (k - K) / su * math.log(k) - math.log(k)
        if t > best[0]:
            best = (t, (k, u))
print("max ((k-K)/s_u - 1) log k:", best)
