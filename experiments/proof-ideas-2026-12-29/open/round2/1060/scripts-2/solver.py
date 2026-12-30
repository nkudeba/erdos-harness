# Exact solver: all k with k*sigma(k) = n, given the factorization of n (dict prime->exp).
# Uses: k = w*s, w powerful, s squarefree, gcd(w,s)=1; s is recovered greedily (largest prime of s*sigma(s)
# is the largest prime of s).  Primality of the primes in the factorization dict is assumed by the caller.
from functools import lru_cache
def sigma_pp(p, e):
    return (p**(e+1) - 1)//(p - 1)
def factor_over(m, primes):
    """factor m over the given prime list; return dict or None if m has other prime factors"""
    d = {}
    for p in primes:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p; e += 1
            d[p] = e
    return d if m == 1 else None
def sub(F, G):
    H = dict(F)
    for p, e in G.items():
        H[p] = H.get(p, 0) - e
        if H[p] < 0: return None
        if H[p] == 0: del H[p]
    return H
def squarefree_solve(F, forbidden):
    """find squarefree s, coprime to 'forbidden', with s*sigma(s) = prod p^F[p]; return s's prime list or None"""
    S = []
    F = dict(F)
    while F:
        if F == {2: 1, 3: 1}:
            if 2 in forbidden or 2 in S: return None
            S.append(2); break
        p = max(F)
        if p in forbidden: return None
        if p == 2:
            # s*sigma(s) = 2^e: only s=1 (e=0) or s=2 gives 6 -> impossible as pure power of 2
            return None
        # p must be in s
        G = {p: 1}
        sp = p + 1
        # factor p+1 over primes of F
        fp = factor_over(sp, sorted(F))
        if fp is None: return None
        for q, e in fp.items():
            G[q] = G.get(q, 0) + e
        F2 = sub(F, G)
        if F2 is None: return None
        S.append(p); F = F2
    if len(set(S)) != len(S): return None
    return S
def solve(F):
    """all solutions k (as dict prime->exp) of k sigma(k) = n with n = prod p^F[p]"""
    primes = sorted(F)
    sols = []
    cand = [p for p in primes if F[p] >= 2]
    def rec(i, W, R):
        # W: powerful part chosen so far (dict), R: remaining exponent dict
        if i == len(cand):
            s = squarefree_solve(R, set(W))
            if s is not None:
                k = dict(W)
                for p in s: k[p] = 1
                sols.append(k)
            return
        q = cand[i]
        rec(i+1, W, R)
        e = 2
        while R.get(q, 0) >= e:
            sg = sigma_pp(q, e)
            fs = factor_over(sg, primes)
            if fs is not None:
                G = dict(fs); G[q] = G.get(q, 0) + e
                R2 = sub(R, G)
                if R2 is not None:
                    W2 = dict(W); W2[q] = e
                    rec(i+1, W2, R2)
            e += 1
    rec(0, {}, dict(F))
    return sols
if __name__ == '__main__':
    import sys
    from sympy import factorint
    n = int(sys.argv[1])
    F = factorint(n)
    S = solve(F)
    print(len(S))
    for k in S:
        v = 1
        for p, e in k.items(): v *= p**e
        print(v, k)
