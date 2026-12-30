from itertools import product
from math import prod
def sigma_pp(p, e): return (p**(e+1)-1)//(p-1)
def f_of(fac):
    n = prod(p**e for p, e in fac.items()); ps = list(fac)
    sols = []
    for exps in product(*[range(fac[p]+1) for p in ps]):
        k = 1; s = 1
        for p, e in zip(ps, exps):
            if e: k *= p**e; s *= sigma_pp(p, e)
        if k*s == n: sols.append(k)
    return n, sorted(sols)
for fac in ({2:45,3:3,5:1,7:1,13:1,31:1,127:1,8191:1,131071:1},
            {2:64,3:3,5:1,7:1,13:1,31:1,127:1,8191:1,131071:1,524287:1}):
    n, s = f_of(fac)
    print(n, "%.3e" % n, "f =", len(s))
print(1826980530660612389572800675840 == 2**45*27*5*7*13*31*127*8191*131071)
