# Explicit fibre with >= 2|U|-1 solutions: Mersenne pool (hub 2) + odd gadget 3^2*5*7 <-> 3^3*13 on the "7-slot".
# U = verified Mersenne exponents (Lucas-Lehmer, see ll.py), excluding p=2 (M=3); p=3 (M=7) is the 7-slot.
import sys
P = [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423,
     9689, 9941, 11213, 19937, 21701, 23209, 44497]
def ll(p):
    M = (1 << p) - 1; s = 4
    for _ in range(p - 2):
        s = s*s - 2; s = (s & M) + (s >> p)
        if s >= M: s -= M
    return s == 0
check = '--ll' in sys.argv
if check:
    assert all(ll(p) for p in P)
M = {p: (1 << p) - 1 for p in P}
def ks_sigma(fac):
    k = 1; s = 1
    for p, e in fac.items():
        k *= p**e; s *= (p**(e+1) - 1)//(p - 1)
    return k, k*s
sols = []
for p0 in P:
    base = {2: p0 - 1}
    for p in P:
        if p != p0 and p != 3: base[M[p]] = 1
    if p0 == 3:
        f = dict(base); f[3] = 2; f[5] = 1      # 7 supplied by sigma(2^2)
        sols.append(f)
    else:
        f = dict(base); f[3] = 2; f[5] = 1; f[7] = 1; sols.append(f)
        f = dict(base); f[3] = 3; f[13] = 1; sols.append(f)
vals = set(); ks = set()
for f in sols:
    k, v = ks_sigma(f)
    vals.add(v); ks.add(k)
print('number of k:', len(ks), 'distinct values of k*sigma(k):', len(vals))
v = vals.pop()
print('n has', v.bit_length(), 'bits')
import math
L = v.bit_length()*math.log(2)
print('log f * loglog n / log n =', round(math.log(len(ks))*math.log(L)/L, 6))
