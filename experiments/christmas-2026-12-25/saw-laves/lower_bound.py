"""Lower bounds from bridges, exact arithmetic.

python lower_bound.py heights TABLE A B OUT        integer heights: harmonic (every vertex at the mean level of its neighbours), slope (A, B)
python lower_bound.py bound N COUNTS [COUNTS2]     bound from the irreducible counts of bridges.c; with COUNTS2 (bridges_rev) both files must agree
python lower_bound.py series N ALL COUNTS          test: irreducible counts from the counts of all bridges (F = 1 - 1/B) against COUNTS
python lower_bound.py brute TABLE HEIGHTS N        slow direct count of irreducible bridges, to test the counters

Theorem used (Kesten's method, for a graph with several vertex classes). Let h be a height with h(x + t) = h(x) + l(t) for translations t.
A bridge is a self-avoiding walk with h(s_0) < h(s_i) <= h(s_n), 0 < i <= n. Bridges can be joined end to start and stay self-avoiding, and
each bridge is in one way a chain of irreducible ones. With B(x) and F(x) the matrices (start class, end class) of the generating functions of
all and of irreducible bridges, B = 1 + F B. Let F_N be F cut off after x^N. If F_N(x) y >= y for some x > 0 and some y >= 0, y != 0, then
F_N(x)^k y >= y for all k, so the sum of F_N(x)^k diverges, so sum c_n x^n diverges for some start class, and mu >= 1/x."""
import sys
from fractions import Fraction as Fr
from math import lcm, gcd
if not __debug__: raise SystemExit("refused: python -O would switch off the asserts that decide here")

def table(fn):
    v = [int(a) for a in open(fn).read().split()]; n = v[0]; p = 1; G = []
    for _ in range(n):
        d = v[p]; p += 1; G.append([tuple(v[p+3*i:p+3*i+3]) for i in range(d)]); p += 3*d
    return G

def harmonic(G, A, B):
    n = len(G); M = [[Fr(0)]*(n+1) for _ in range(n)]
    for c in range(n):
        for d, x, y in G[c]: M[c][d] += 1; M[c][c] -= 1; M[c][n] -= A*x+B*y
    M[0] = [Fr(int(j == 0)) for j in range(n+1)]                       # level of class 0 is 0
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0); M[i], M[p] = M[p], M[i]; M[i] = [a/M[i][i] for a in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0: f = M[r][i]; M[r] = [a-f*b for a, b in zip(M[r], M[i])]
    h = [M[i][n] for i in range(n)]; q = lcm(*[a.denominator for a in h]); v = [A*q, B*q]+[int(a*q) for a in h]; g = gcd(*v)
    return [a//g for a in v]

def counts(fn, N):
    B, done = {}, set()
    for l in open(fn):
        a = l.split()
        if a[0] == 'done':
            assert int(a[1]) not in done and int(a[3]) >= N; done.add(int(a[1]))
        else:
            c, d, n, k = map(int, a); assert (c, d, n) not in B
            if n <= N: B[c, d, n] = k
    n = len(done); assert done == set(range(n)); return n, B

def irreducible(nc, B, N):
    R = range(nc); b = [None]+[[[B.get((c, d, n), 0) for d in R] for c in R] for n in range(1, N+1)]; F = [None]
    for n in range(1, N+1):
        M = [row[:] for row in b[n]]
        for k in range(1, n):
            for c in R:
                for e in R:
                    f = F[k][c][e]
                    if f:
                        for d in R: M[c][d] -= f*b[n-k][e][d]
        assert all(x >= 0 for row in M for x in row), 'negative number of irreducible bridges'
        F.append(M)
    return F

def bound(nc, F, N):
    R = range(nc)
    def mat(x): return [[sum(float(F[n][c][d])*x**n for n in range(1, N+1)) for d in R] for c in R]
    def perron(M, steps=400):                                                     # floating point; only proposes x and y
        y = [1.0]*nc
        for _ in range(steps):
            z = [sum(M[c][d]*y[d] for d in R)+y[c] for c in R]; r = max(z); y = [a/r for a in z]
        return r-1, y
    lo, hi = 0.0, 1.0
    for _ in range(50):
        m = (lo+hi)/2
        if perron(mat(m))[0] < 1: lo = m
        else: hi = m
    P = int(1e7/hi)-1; y = [int(1e12*a) for a in perron(mat(1e7/P), 20000)[1]]
    # exact: F_N(x) y >= y with x = 10^7/P, multiplied by P^N
    S = [[sum(F[n][c][d]*10**(7*n)*P**(N-n) for n in range(1, N+1)) for d in R] for c in R]
    assert max(y) > 0 and all(sum(S[c][d]*y[d] for d in R) >= y[c]*P**N for c in R), 'inequality fails'
    return Fr(P, 10**7)

def brute(G, h, N):
    A, B, H = h[0], h[1], h[2:]; lev = lambda v: A*v[1]+B*v[2]+H[v[0]]; out = {}
    def go(w):
        z = [lev(v) for v in w]; n = len(w)-1
        if n and z[-1] == max(z) and not any(max(z[:j+1]) == z[j] and min(z[j+1:]) > z[j] for j in range(1, n)):
            k = (w[0][0], w[-1][0], n); out[k] = out.get(k, 0)+1
        if n == N: return
        c, x, y = w[-1]
        for d, a, b in G[c]:
            v = (d, x+a, y+b)
            if v not in w and lev(v) > z[0]: go(w+[v])
    for c in range(len(G)): go([(c, 0, 0)])
    return out

if __name__ == '__main__':
    a = sys.argv
    if a[1] == 'heights':
        open(a[5], 'w', newline='\n').write(' '.join(map(str, harmonic(table(a[2]), int(a[3]), int(a[4]))))+'\n'); print(open(a[5]).read().strip())
    elif a[1] == 'bound':
        N = int(a[2]); nc, B = counts(a[3], N)
        if len(a) > 4: assert counts(a[4], N) == (nc, B), 'the two programs disagree'
        F = [None]+[[[B.get((c, d, n), 0) for d in range(nc)] for c in range(nc)] for n in range(1, N+1)]; L = bound(nc, F, N)
        print('%s N %d: mu >= %s = %.7f%s' % (a[3], N, L, L, ' ; both programs agree on all %d counts' % len(B) if len(a) > 4 else ' ; one program only'))
    elif a[1] == 'series':
        N = int(a[2]); nc, B = counts(a[3], N); F = irreducible(nc, B, N); f = counts(a[4], N)[1]
        s = {(c, d, n): F[n][c][d] for n in range(1, N+1) for c in range(nc) for d in range(nc) if F[n][c][d]}; print(a[4], 'agrees with the series:', s == f, len(s), 'counts')
    elif a[1] == 'brute':
        G = table(a[2]); h = [int(v) for v in open(a[3]).read().split()]; N = int(a[4]); f = brute(G, h, N)
        for k in sorted(f): print(*k, f[k])
