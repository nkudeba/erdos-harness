"""Zero propagation with two simple rules (classes, no blocks), from f(empty)=0, s(f)<=s:
 (a) g known 0 and w(g,h) >= s+1            => f(h)=0   (else s(f,g) >= w(g,h))
 (b) sum_{g known 0} w(h,g) >= s+1          => f(h)=0   (else s(f,h) >= that sum)
Reports how far it gets, and per edge-count level. Usage: python zprop.py n [s] [maxlevel]
With maxlevel L only classes with <= L edges are used (constraints counted only through
known zeros, so this is a valid relaxation)."""
import sys, time
from collections import deque
import numpy as np
from solve import load

def zprop(m, nb, s, L=None):
    C = len(m)
    alive = [L is None or m[g] <= L for g in range(C)]
    zero = [False] * C
    tozero = [0] * C
    order = []
    q = deque([0]); zero[0] = True
    while q:
        g = q.popleft(); order.append(g)
        for h, w in nb[g].items():
            if not alive[h] or zero[h]: continue
            # rule (a)
            if w >= s + 1:
                zero[h] = True; q.append(h); continue
        # rule (b): neighbours h of g get weight w(h,g)
        for h in nb[g]:
            if not alive[h] or zero[h]: continue
            tozero[h] += nb[h][g]
            if tozero[h] >= s + 1:
                zero[h] = True; q.append(h)
    return zero, order

if __name__ == '__main__':
    n = int(sys.argv[1]); s = int(sys.argv[2]) if len(sys.argv) > 2 else n - 2
    L = int(sys.argv[3]) if len(sys.argv) > 3 else None
    m, comp, nb = load(n)
    zero, order = zprop(m, nb, s, L)
    C = len(m)
    tot = sum(1 for g in range(C) if L is None or m[g] <= L)
    print(f'n={n} s={s} L={L}: zero-forced {sum(zero)}/{tot}')
    lev = {}
    for g in range(C):
        if L is not None and m[g] > L: continue
        a = lev.setdefault(int(m[g]), [0, 0]); a[1] += 1; a[0] += zero[g]
    print(' level: forced/total ', {k: tuple(v) for k, v in sorted(lev.items()) if k <= n + 1})
