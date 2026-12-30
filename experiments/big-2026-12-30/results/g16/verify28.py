"""Independent verification of the N^(log2/log28) construction.

A_k = { 1 + x(c) + 7^k * r(c) : c in {0,1}^k },  x(c) = sum c_i 7^i,  v(c) = sum c_i 4^i,
r(c) = v(c)^2 mod P,  P = a prime with 4^k < P <= 2*4^k (we take the smallest).

Check 1 (all k given): #distinct values of x+2y+3z over A^3 equals |A|^3 - C(|A|,2)
         (equivalent to: only trivial solutions; see ANSWER.md).
Check 2 (k <= kfull): enumerate every pair of triples with equal weighted sum and test the
         brief's literal definition of 'trivial' (for every integer a, the variables equal to a
         carry the same total coefficient on both sides).  Reports any nontrivial solution.
Also checks A is inside [1, 2*28^k] and |A| = 2^k.
Usage: python verify28.py KMAX [KFULL]
"""
import sys, itertools
from collections import defaultdict
import numpy as np
from sympy import nextprime, isprime

def build(k):
    P = nextprime(4 ** k)
    assert isprime(P) and 4 ** k < P <= 2 * 4 ** k
    A = []
    for c in itertools.product((0, 1), repeat=k):
        x = sum(ci * 7 ** i for i, ci in enumerate(c))
        v = sum(ci * 4 ** i for i, ci in enumerate(c))
        A.append(1 + x + 7 ** k * ((v * v) % P))
    return A, P

def literal_trivial(L, R):
    cl, cr = defaultdict(int), defaultdict(int)
    for val, co in zip(L, (1, 2, 3)):
        cl[val] += co
    for val, co in zip(R, (1, 2, 3)):
        cr[val] += co
    return cl == cr

def check_count(A):
    a = np.array(A, dtype=np.int64)
    n = len(a)
    s = (a[:, None, None] + 2 * a[None, :, None] + 3 * a[None, None, :]).ravel()
    return np.unique(s).size == n ** 3 - n * (n - 1) // 2

def check_literal(A):
    reps = defaultdict(list)
    for t in itertools.product(A, repeat=3):
        reps[t[0] + 2 * t[1] + 3 * t[2]].append(t)
    bad = 0
    for v, L in reps.items():
        for i in range(len(L)):
            for j in range(i + 1, len(L)):
                if not literal_trivial(L[i], L[j]):
                    bad += 1
                    if bad <= 3:
                        print("  NONTRIVIAL:", L[i], L[j])
    return bad == 0

if __name__ == '__main__':
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    kfull = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    for k in range(1, kmax + 1):
        A, P = build(k)
        assert len(set(A)) == 2 ** k
        assert min(A) >= 1 and max(A) <= 2 * 28 ** k
        ok1 = check_count(A)
        ok2 = check_literal(A) if k <= kfull else None
        print(f"k={k} P={P} |A|={len(A)} maxA={max(A)} (2*28^k={2*28**k}) count-check={ok1} literal-check={ok2}")
