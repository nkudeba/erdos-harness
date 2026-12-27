#!/usr/bin/env python3
"""Independent exact checker for a feasible point of the Krasikov-Lagarias linear program LP^NT_k(lambda)
(Krasikov & Lagarias, Acta Arith. 109 (2003) 237-258, eqs. (2.8)-(2.14); written from the paper, not from klsolve.c).

Certificate file (text, optionally .gz):
  line 1: "KLCERT k P Q"            lambda = P/Q (integers, 1 < P/Q < 2)
  then 3^(k-1) lines: positive integers c_m for m = 2, 5, 8, ..., 3^k - 1 (all m = 2 mod 3, ascending).
Auxiliary variables are set to their largest allowed values c_{k-1}^r = min(c^r, c^{r+3^(k-1)}, c^{r+2*3^(k-1)}),
which is what (2.12)-(2.14) permit. The checker verifies, in exact integer arithmetic,
  (L0) every c_m >= 1,
  (L1) m = 2 mod 9:  c_m <= lambda^-2 c_{4m} + lambda^(alpha-2) c_{k-1}^{(4m-2)/3}
  (L2) m = 5 mod 9:  c_m <= lambda^-2 c_{4m}
  (L3) m = 8 mod 9:  c_m <= lambda^-2 c_{4m} + lambda^(alpha-1) c_{k-1}^{(2m-1)/3}
with alpha = log2 3, using rigorous rational LOWER bounds for lambda^(alpha-2) and lambda^(alpha-1)
(the auxiliary terms are >= 0, so lowering their coefficients only makes the check harder).
By Theorem 2.2 of the paper, feasibility gives pi_a(x) >= x^gamma for every gamma < log2(P/Q), a != 0 mod 3, x large.
Exit 0 and prints CERT-OK only if every inequality holds. Refuses `python -O` (asserts must run).
"""
import sys, gzip
from fractions import Fraction as Fr

if not __debug__:
    print("refusing to run under python -O"); sys.exit(3)

GRID = 10**60   # outward rounding grid for interval arithmetic

def down(x): return Fr((x.numerator * GRID) // x.denominator, GRID)
def up(x):   return Fr(-((-x.numerator * GRID) // x.denominator), GRID)

def atanh_bounds(t, terms=80):
    """t rational, 0 < |t| <= 1/3: sum t^(2j+1)/(2j+1); |tail| <= |t|^(2n+1)/(2n+1) * 1/(1-t^2)."""
    assert 0 < abs(t) <= Fr(1, 3)
    s = Fr(0); p = t
    for j in range(terms):
        s += p / (2*j + 1); p *= t*t
        s = down(s) if t > 0 else up(s)  # keep size bounded; widen afterwards
    tail = abs(p) / (2*terms + 1) / (1 - t*t)
    wid = Fr(terms, GRID)   # accumulated rounding (each step moved by < 1/GRID)
    return s - tail - wid, s + tail + wid

def ln_bounds(x):
    """rigorous [lo, hi] for ln x, x rational in [1/2, 2]."""
    assert Fr(1, 2) <= x <= 2
    t = (x - 1) / (x + 1)          # |t| <= 1/3
    if t == 0: return Fr(0), Fr(0)
    lo, hi = atanh_bounds(t)
    return 2*lo, 2*hi

def exp_bounds(z_lo, z_hi, terms=60):
    """rigorous bounds of exp on [z_lo, z_hi], |z| <= 1: Taylor; remainder <= 3|z|^(n+1)/(n+1)!"""
    assert -1 <= z_lo <= z_hi <= 1
    def series(z, rnd):
        s = Fr(0); p = Fr(1); f = 1
        for n in range(terms):
            s += p / f; p *= z; f *= (n + 1)
            s = rnd(s)
        rem = 3 * abs(p) / f
        return s, rem, Fr(terms, GRID)
    s, rem, w = series(z_lo, down); lo = s - rem - w
    s, rem, w = series(z_hi, up);   hi = s + rem + w
    return lo, hi

def alpha_bounds():
    ln2 = ln_bounds(Fr(2))         # t = 1/3
    ln32 = ln_bounds(Fr(3, 2))     # t = 1/5
    ln3 = (ln2[0] + ln32[0], ln2[1] + ln32[1])
    return ln3[0] / ln2[1], ln3[1] / ln2[0]

def coeff_lower_bounds(P, Q):
    lam = Fr(P, Q)
    assert 1 < lam < 2
    a_lo, a_hi = alpha_bounds()
    l_lo, l_hi = ln_bounds(lam)    # > 0
    # (alpha-2) < 0: lower bound of (alpha-2) ln lam is (a_lo-2)*l_hi ; (alpha-1) > 0: lower bound (a_lo-1)*l_lo
    z1 = down((a_lo - 2) * l_hi)
    z3 = down((a_lo - 1) * l_lo)
    w1 = down(exp_bounds(z1, z1)[0])
    w3 = down(exp_bounds(z3, z3)[0])
    return w1, w3

def coeff_upper_bounds(P, Q):
    lam = Fr(P, Q)
    assert 1 < lam < 2
    a_lo, a_hi = alpha_bounds()
    l_lo, l_hi = ln_bounds(lam)
    z1 = up((a_hi - 2) * l_lo)     # largest value of (alpha-2) ln lam
    z3 = up((a_hi - 1) * l_hi)     # largest value of (alpha-1) ln lam
    w1 = up(exp_bounds(z1, z1)[1])
    w3 = up(exp_bounds(z3, z3)[1])
    return w1, w3

def check_infeasible(k, P, Q, vals, verbose=True):
    """KLINF certificate: positive integers c with c_m > F_up(c)_m for EVERY m (strict), where F_up uses UPPER bounds of the
    coefficients. Then LP^NT_k(P/Q) has no feasible point: if d > 0 satisfied d <= F(d) <= F_up(d), let t = max d_m/c_m
    (attained at m*); F_up is monotone and 1-homogeneous, so d <= F_up(d) <= t F_up(c) and d_{m*} <= t F_up(c)_{m*} < t c_{m*}
    = d_{m*}, a contradiction. (This says nothing about other values of lambda.)"""
    assert k >= 2 and P > Q > 0
    M = 3**k; M1 = 3**(k-1)
    assert len(vals) == M1
    c = {}
    for idx, v in enumerate(vals):
        assert v >= 1
        c[3*idx + 2] = v
    w1, w3 = coeff_upper_bounds(P, Q)
    D = w1.denominator * w3.denominator
    W1 = w1.numerator * w3.denominator
    W3 = w3.numerator * w1.denominator
    P2, Q2 = P*P, Q*Q
    def aux(r):
        r %= M1
        assert r % 3 == 2
        return min(c[r], c[r + M1], c[r + 2*M1])
    for m in range(2, M, 3):
        lhs = c[m] * P2 * D
        rhs = Q2 * D * c[(4*m) % M]
        t = m % 9
        if t == 2: rhs += P2 * W1 * aux((4*m - 2)//3)
        elif t == 8: rhs += P2 * W3 * aux((2*m - 1)//3)
        if not lhs > rhs:
            if verbose: print(f"INF-FAIL at m={m}")
            return False
    if verbose: print(f"INF-OK k={k} LP infeasible at lambda={P}/{Q}={P/Q:.12f}")
    return True

def read_cert(path):
    op = gzip.open if path.endswith(".gz") else open
    with op(path, "rt") as f:
        head = f.readline().split()
        assert head[0] in ("KLCERT", "KLINF"), "bad header"
        k, P, Q = int(head[1]), int(head[2]), int(head[3])
        vals = [int(line) for line in f if line.strip()]
    return head[0], k, P, Q, vals

def check(k, P, Q, vals, verbose=True):
    assert k >= 2 and P > Q > 0
    M = 3**k; M1 = 3**(k-1)
    assert len(vals) == M1, f"expected {M1} values, got {len(vals)}"
    c = {}
    for idx, v in enumerate(vals):
        m = 3*idx + 2
        assert v >= 1, f"(L0) fails at m={m}"
        c[m] = v
    w1, w3 = coeff_lower_bounds(P, Q)
    D = w1.denominator * w3.denominator
    W1 = w1.numerator * w3.denominator     # w1 = W1/D
    W3 = w3.numerator * w1.denominator     # w3 = W3/D
    P2, Q2 = P*P, Q*Q
    def aux(r):                            # r is a class mod 3^(k-1), r = 2 mod 3
        r %= M1
        assert r % 3 == 2
        return min(c[r], c[r + M1], c[r + 2*M1])
    worst = None
    for m in range(2, M, 3):
        m4 = (4*m) % M
        assert m4 % 3 == 2
        lhs = c[m] * P2 * D
        rhs = Q2 * D * c[m4]
        t = m % 9
        if t == 2:
            assert (4*m - 2) % 3 == 0
            rhs += P2 * W1 * aux((4*m - 2)//3)
        elif t == 8:
            assert (2*m - 1) % 3 == 0
            rhs += P2 * W3 * aux((2*m - 1)//3)
        else:
            assert t == 5
        if lhs > rhs:
            if verbose: print(f"FAIL at m={m} (m mod 9 = {t})")
            return False
        slack = Fr(rhs - lhs, rhs)
        if worst is None or slack < worst: worst = slack
    if verbose:
        print(f"CERT-OK k={k} lambda={P}/{Q}={P/Q:.12f} gamma>=log2(lambda)={__import__('math').log2(P/Q):.10f} "
              f"min relative slack={float(worst):.3e} cmax/cmin={max(vals)/min(vals):.6g}")
    return True

if __name__ == "__main__":
    kind, k, P, Q, vals = read_cert(sys.argv[1])
    ok = check(k, P, Q, vals) if kind == "KLCERT" else check_infeasible(k, P, Q, vals)
    sys.exit(0 if ok else 1)
