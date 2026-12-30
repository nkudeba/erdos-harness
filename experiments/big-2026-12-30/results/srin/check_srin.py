# Independent check of the claimed 26-monomial PTF for inner product mod 2 on 6 bits.
# Inputs z in {-1,1}^6 ordered (a1,b1,a2,b2,a3,b3); monomial(mask) = prod of z_j over bits j of mask.
# IP in +-1 form: bit x = (1 - z)/2, IP = (-1)^(x_a1 x_b1 + x_a2 x_b2 + x_a3 x_b3).
# Flipping any variable's sign, or negating p, keeps the sparsity, so try all encodings.
import itertools, json
P = {0: 11, 6: 5, 10: 13, 11: -9, 12: -5, 13: -5, 14: -5, 18: 4, 20: 5, 22: 13, 23: -10, 25: 5, 27: -6, 29: -7,
     30: -7, 37: 10, 44: -4, 46: -8, 47: 10, 48: -8, 50: -12, 51: 10, 55: 6, 56: -7, 60: 6, 63: -4}
assert len(P) == 26 and all(isinstance(c, int) and c != 0 for c in P.values())
def mono(mask, z):
    r = 1
    for j in range(6):
        if mask >> j & 1:
            r *= z[j]
    return r
def ip(z):
    x = [(1 - v) // 2 for v in z]
    return (-1) ** (x[0] * x[1] + x[2] * x[3] + x[4] * x[5])
pts = list(itertools.product([1, -1], repeat=6))
ok = []
for flips in itertools.product([1, -1], repeat=6):
    for s in (1, -1):
        good = True
        mn = None
        for z in pts:
            zz = tuple(f * v for f, v in zip(flips, z))
            val = sum(c * mono(m, zz) for m, c in P.items())
            m_ = s * val * ip(z)
            mn = m_ if mn is None else min(mn, m_)
            if m_ <= 0:
                good = False
                break
        if good:
            ok.append((flips, s, mn))
print("encodings where sign(p) = IP on all 64 points:", len(ok))
print("standard encoding (no flips, s=+1):", any(f == (1,)*6 and s == 1 for f, s, _ in ok))
if ok:
    print("min margin p*IP:", ok[0][2])
# tensor argument check at t=2: PTF for IP_12 from p(z)p(w), 676 monomials, spot-check 4096 random points
import random
random.seed(1)
f0, s0, _ = ok[0]
def pval(z):
    zz = tuple(f * v for f, v in zip(f0, z))
    return s0 * sum(c * mono(m, zz) for m, c in P.items())
bad = 0
for _ in range(4096):
    z = tuple(random.choice([1, -1]) for _ in range(6)); w = tuple(random.choice([1, -1]) for _ in range(6))
    if pval(z) * pval(w) * ip(z) * ip(w) <= 0:
        bad += 1
print("t=2 product check, random points failing:", bad)
