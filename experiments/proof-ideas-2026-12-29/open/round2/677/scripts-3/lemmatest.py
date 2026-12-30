# Sanity test of Lemma 1 on overlapping windows (m = n+d, 0<d<k) where lcm equality does occur.
import math
from functools import reduce
def lcm_range(a,b): return math.lcm(*range(a,b+1))
tested=viol=0
for k in range(3, 16):
    L1 = {}
    for n in range(0, 3000):
        LA = lcm_range(n+1, n+k)
        for d in range(1, k):
            m = n+d
            if lcm_range(m+1, m+k) != LA: continue
            A = range(n+1, n+k+1); B = range(m+1, m+k+1)
            for x0 in A:
                for y0 in B:
                    g = math.gcd(x0,y0); v = x0//g; u = y0//g
                    if u < 2: continue
                    Z = (k-1)*(u+v); LZ = lcm_range(1, Z) if Z <= 400 else None
                    if LZ is None: continue
                    for y in B:
                        if y % u: 
                            tested += 1
                            if LZ % y: viol += 1; print("VIOL", n,k,m,x0,y0,y)
print("tested", tested, "violations", viol)
