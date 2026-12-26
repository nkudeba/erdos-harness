"""Referee's own all-j argument (written before reading symbolic.py / pumping.py).

A number is a list of blocks (digit, a, b), least significant first, meaning the
digit repeated a*j+b times.  Lengths and positions are affine functions of j,
stored as pairs (a, b).

Lemma (proved in REFEREE.md): fix j.  Cut the positions 0..L-1 at every block
boundary of x and every block boundary of rev(x) (= L - boundary).  On each
piece both x and rev(x) are constant, so the digit-pair sum s is constant.
Adding a piece of length l >= 1 with carry-in c gives the digit (s+c)%10 once,
then l-1 copies of (s+c1)%10 with c1 = [s+c >= 10], and carry-out c1
(because the carry map c -> [s+c>=10] is constant for s != 9 and the identity
for s = 9, so c1 is a fixed point).  Hence T(x) is again a block word whose
lengths are affine in j and computable without knowing j, PROVIDED the cut
points are sorted the same way for that j.  Every place where the computation
needs an affine quantity to be >= 1 (piece length, block length) records the
constraint; the result holds for every j that satisfies all constraints.
"""
import sys
sys.set_int_max_str_digits(0)
from fractions import Fraction
if not __debug__:
    raise SystemExit("refuse to run under python -O")

CONSTRAINTS = []          # list of (a, b): need a*j + b >= 1

def need_pos(f, why):
    a, b = f
    if a == 0:
        assert b >= 1, ("constant length not positive", f, why)
    else:
        assert a > 0, ("negative slope", f, why)
        CONSTRAINTS.append((a, b, why))

def add(f, g): return (f[0] + g[0], f[1] + g[1])
def sub(f, g): return (f[0] - g[0], f[1] - g[1])

def normalize(blocks):
    out = []
    for d, a, b in blocks:
        if (a, b) == (0, 0):
            continue
        assert 0 <= d <= 9
        if out and out[-1][0] == d:
            out[-1] = (d, out[-1][1] + a, out[-1][2] + b)
        else:
            out.append((d, a, b))
    for d, a, b in out:
        need_pos((a, b), "block")
    return out

def length(blocks):
    L = (0, 0)
    for d, a, b in blocks: L = add(L, (a, b))
    return L

def digit_at_piece(blocks, bounds, lo):
    """digit of x on the piece starting at affine position lo (lo is a cut point)."""
    for k, (d, a, b) in enumerate(blocks):
        if bounds[k] <= lo < bounds[k + 1]:   # tuple order = large-j order
            return d
    raise AssertionError("position outside number")

def T_sym(blocks):
    blocks = normalize(blocks)
    assert blocks[-1][0] != 0, "leading zero"
    L = length(blocks)
    bounds = [(0, 0)]
    for d, a, b in blocks: bounds.append(add(bounds[-1], (a, b)))
    cuts = set(bounds) | {sub(L, p) for p in bounds}
    cuts = sorted(cuts)                       # lexicographic = order for large j
    assert cuts[0] == (0, 0) and cuts[-1] == L
    for p, q in zip(cuts, cuts[1:]):
        need_pos(sub(q, p), "piece")          # strictly increasing => sort is right
    # reversed word: digit of rev(x) at position i = digit of x at L-1-i.
    # On piece [p,q), rev(x) digit = x digit on piece [L-q, L-p), which starts at cut L-q.
    out = []; c = 0
    for p, q in zip(cuts, cuts[1:]):
        dx = digit_at_piece(blocks, bounds, p)
        dr = digit_at_piece(blocks, bounds, sub(L, q))
        s = dx + dr
        l = sub(q, p)
        t = s + c
        out.append(((t % 10), 0, 1)); c1 = 1 if t >= 10 else 0
        rest = sub(l, (0, 1))
        if rest != (0, 0):
            if rest[0] == 0: assert rest[1] >= 1
            else: need_pos(rest, "rest")
            out.append(((s + c1) % 10, rest[0], rest[1]))
        c = c1
    if c: out.append((1, 0, 1))
    return normalize(out)

def concrete(blocks, j):
    s = "".join(str(d) * (a * j + b) for d, a, b in blocks)
    return int(s[::-1])

def j0():
    lo = 0
    for a, b, why in CONSTRAINTS:
        need = Fraction(1 - b, a)             # a*j + b >= 1  <=>  j >= (1-b)/a
        lo = max(lo, -(-need.numerator // need.denominator))
    return lo

if __name__ == "__main__":
    # m_j = 7 4^j 701041339892 5^j 3, least significant first
    m = [(3, 0, 1), (5, 1, 0)] + [(int(ch), 0, 1) for ch in "701041339892"[::-1]] + [(4, 1, 0), (7, 0, 1)]
    m = normalize(m)
    words = [T_sym(m)]
    for i in range(27): words.append(T_sym(words[-1]))
    n = words[0]
    # trailing zeros of n: first block digit 0 with length (1,5), next digit nonzero
    assert n[0][0] == 0 and (n[0][1], n[0][2]) == (1, 5) and n[1][0] != 0, n[:2]
    assert length(n) == (2, 15), length(n)
    last = [w[0][0] for w in words]           # units digit of T^i(n), i = 0..27
    assert last[0] == 0
    assert all(d != 0 for d in last[1:27]), last
    assert last[27] == 0, last
    J0 = j0()
    print("constraints recorded:", len(CONSTRAINTS), " valid for all j >=", J0)
    print("units digits of T^1..T^27:", last[1:])
    print("max blocks in any word:", max(len(w) for w in words))
    print("lengths (a,b):", [length(w) for w in words])
    # test (not proof): symbolic words agree with exact arithmetic
    def T(x): return x + int(str(x)[::-1])
    mism = 0
    for j in list(range(J0, J0 + 200)) + [1000, 5000]:
        x = concrete(m, j)
        assert x == int("7" + "4"*j + "701041339892" + "5"*j + "3")
        for w in words:
            x = T(x)
            if x != concrete(w, j): mism += 1
    print("exact-vs-symbolic mismatches for j in [j0, j0+200) + {1000,5000}:", mism)
    if len(sys.argv) > 1:
        for i, w in enumerate(words): print(i, w)
