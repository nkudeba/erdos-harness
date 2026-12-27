"""Ladder of cycle-length lower bounds against the verification bound X0 (all n <= X0 reach 1).
simple:    alpha < N/K < alpha + log2(1 + 1/(3 X0))            (Eliahou-type)
thm27:     alpha < N/K < alpha + (1/(3 ln 2)) * (3/4) / X0      (Hercher 2023, Theorem 27)
For each consecutive candidate fraction N/K (simplest fraction in (alpha, alpha+delta) as delta shrinks) print the least
X0 (in units of 2^60) that excludes it under each rule. Rigorous enclosures as in simplest_fraction.py."""
from fractions import Fraction as F
from simplest_fraction import ln2_ln3, simplest_in_open
ln2, ln3 = ln2_ln3(140)
alo, ahi = ln3[0]/ln2[1], ln3[1]/ln2[0]
from decimal import Decimal as D, getcontext
getcontext().prec = 60
A = D(3).ln()/D(2).ln()
L2 = D(2).ln()
def show(N, K):
    d = D(N) - K*A                      # N - K alpha > 0
    t = d/K                              # need delta(X0) > t to keep the fraction alive
    x_simple = 1/(3*((t*L2).exp()-1))    # log2(1+1/(3X)) = t
    x_t27 = D(1)/(4*L2*t)                # (1/(3 ln2))(3/4)/X = t
    u = D(2)**60
    return x_simple/u, x_t27/u
delta = F(1, 2**63)
seen = []
while len(seen) < 8:
    f = simplest_in_open(ahi, alo + delta)
    N, K = f.numerator, f.denominator
    xs, xt = show(N, K)
    seen.append((K, N))
    print(f"K={K:>16} N={N:>16} N+K={N+K:>17}  excluded once X0 > {float(xs):.6g}*2^60 (simple), > {float(xt):.6g}*2^60 (Thm 27)")
    # shrink delta just below this fraction's excess so the next simplest fraction appears
    delta = (F(N, K) - ahi) * F(999999, 1000000)
