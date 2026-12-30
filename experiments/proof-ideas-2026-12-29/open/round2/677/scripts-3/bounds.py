import math, sys, json
from common import *

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
S = sieve(20 * KMAX + 100)
primes = [int(p) for p in np.nonzero(S)[0]]

res = {}
worst = {}
for k in range(2, KMAX + 1):
    lE = logE(k, primes)
    E = math.exp(lE)
    row = {}
    # product-type anchors
    for (u, v) in [(2, 1), (3, 2), (5, 2)]:
        su = k - ceil_div(k, u)
        W = W_bound(k, u, v, primes)
        b = math.exp(W / su)  # bound on m+1
        if (u, v) == (2, 1):
            ss = {k // 2, (k + 1) // 2}
            b2 = max(math.exp(W2_refined(k, s, primes) / s) for s in ss)
            b = min(b, b2)
        if u / v > E:
            n1 = E * (k - 1) / (u / v - E)  # bound on n+1
            mr = E * (n1 - 1 + k) - k + 1   # bound on m+1
            b = min(b, mr)
        row[f"{u}/{v}"] = b
    # ratio type u/v >= 3
    n1 = E * (k - 1) / (3 - E)
    row["ratio"] = E * (n1 - 1 + k) - k + 1
    M = max(row.values())
    res[k] = (M, row)
    for key, val in row.items():
        if key not in worst or val / k > worst[key][0]:
            worst[key] = (val / k, k)

print("worst ratio bound/k per type:", worst)
mx = max(res[k][0] / k for k in res)
print("max over k of M(k)/k:", mx)
for k in [2, 3, 4, 5, 10, 20, 50, 100, 147, 500, 1000, KMAX]:
    if k in res:
        print(k, round(res[k][0]), {a: round(b) for a, b in res[k][1].items()})
json.dump({k: res[k][0] for k in res if k <= 200}, open("mbound.json", "w"))
