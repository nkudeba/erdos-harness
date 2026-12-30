# Rigorous 2-core pruning for primitive odd-square collisions X=m^2, Y=m'^2 (m,m' odd), X s(X) = Y s(Y).
# Atom (q,a) = prime power q^{2a} with its exact vector  2a*e_q + v(sigma(q^{2a})).
# Allowed atoms Omega: a=1 for odd q < B1 (exact factorization via sieve: cofactor < B1^2 => prime),
# a>=2 for q with sigma(q^{2a}) < 2^64 (factorint exact there) and q < B2.
# A primitive collision uses, for each support prime q, two different exponents (x_q, y_q), x_q != y_q,
# from {0} U {a : (q,a) in Omega}.  Pruning: an atom containing a prime that occurs in no other alive atom
# can never be used.  If the core is empty there is no collision with all exponent pairs in Omega.
import sys, time, pickle
import numpy as np
from collections import defaultdict
from sympy import primerange, sqrt_mod, factorint
B1 = int(sys.argv[1]); B2 = int(sys.argv[2])
t0 = time.time()
x = np.arange(B1+1, dtype=np.int64)
rem = x*x + x + 1
FB = list(primerange(3, B1+1))
for ell in FB:
    if ell == 3: roots = [1]
    elif ell % 3 == 1:
        r = int(sqrt_mod(ell-3, ell)); inv2 = (ell+1)//2
        roots = [((-1 + r)*inv2) % ell, ((-1 - r)*inv2) % ell]
    else: continue
    while True:
        hit = False
        for r0 in roots:
            idx = np.arange(r0, B1+1, ell)
            m = (rem[idx] % ell == 0)
            if m.any():
                hit = True; rem[idx[m]] //= ell
        if not hit: break
atoms = {}
for q in primerange(3, B1):
    r = int(rem[q]); sv = q*q + q + 1
    f = {}
    if r > 1:
        assert r < B1*B1  # => r prime
        f[r] = 1; sv //= r
    # factor the B1-smooth part by trial over its (small) primes
    for p, e in factorint(sv).items():
        f[p] = f.get(p, 0) + e
    f[q] = f.get(q, 0) + 2
    atoms[(q, 1)] = f
print('a=1 atoms', len(atoms), round(time.time()-t0, 1), file=sys.stderr)
LIM = 2**64
for q in primerange(3, B2):
    a = 2
    while True:
        sv = (q**(2*a+1) - 1)//(q - 1)
        if sv >= LIM: break
        f = dict(factorint(sv)); f[q] = f.get(q, 0) + 2*a
        atoms[(q, a)] = f
        a += 1
print('total atoms', len(atoms), round(time.time()-t0, 1), file=sys.stderr)
alive = set(atoms); it = 0
while True:
    cnt = defaultdict(int)
    for k in alive:
        for l in atoms[k]: cnt[l] += 1
    dead = [k for k in alive if any(cnt[l] == 1 for l in atoms[k])]
    if not dead: break
    alive -= set(dead); it += 1
print('core size', len(alive), 'after', it, 'iterations', round(time.time()-t0, 1))
for k in sorted(alive): print(k, atoms[k])
pickle.dump({k: atoms[k] for k in alive}, open('oddcore_alive.pkl', 'wb'))
