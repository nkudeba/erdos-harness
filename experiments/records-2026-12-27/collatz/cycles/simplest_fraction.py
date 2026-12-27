"""Minimum period of a nontrivial Collatz cycle implied by a verification bound X (all n <= X reach 1).

For a cycle of T(n) = n/2 (n even), (3n+1)/2 (n odd) with K odd elements and period N:
    2^N = 3^K * prod_{odd n in cycle} (1 + 1/(3n)),   every n > X
so  alpha < N/K < alpha + delta,  alpha = log2 3,  delta = log2(1 + 1/(3X)).
The least possible K (and N) is the denominator (numerator) of the simplest rational in (alpha, alpha+delta).
Rigorous: alpha and delta are enclosed in rational intervals from atanh series with explicit tail bounds;
the simplest fraction is computed for the inner and the outer interval and must agree.
Pure Python integers and Fractions only.
"""
from fractions import Fraction as F
import sys

def atanh_inv_bounds(m, terms):
    """Bounds for atanh(1/m) = sum_{j>=0} 1/((2j+1) m^(2j+1)); tail after `terms` terms <= first omitted term * m^2/(m^2-1)."""
    s = F(0)
    for j in range(terms):
        s += F(1, (2*j+1) * m**(2*j+1))
    first_omitted = F(1, (2*terms+1) * m**(2*terms+1))
    return s, s + first_omitted * F(m*m, m*m-1)

def ln2_ln3(terms=120):
    # ln 2 = 2 atanh(1/3);  ln(3/2) = 2 atanh(1/5);  ln 3 = ln 2 + ln(3/2)
    a_lo, a_hi = atanh_inv_bounds(3, terms)
    b_lo, b_hi = atanh_inv_bounds(5, terms)
    ln2 = (2*a_lo, 2*a_hi)
    ln3 = (2*a_lo + 2*b_lo, 2*a_hi + 2*b_hi)
    return ln2, ln3

def ln1p_bounds(x):
    """x = 1/(3X) tiny: x - x^2/2 <= ln(1+x) <= x."""
    return x - x*x/2, x

def simplest_in_open(lo, hi):
    """Simplest fraction (least denominator, then least numerator) strictly inside (lo, hi), lo < hi, lo > 0. Stern-Brocot."""
    assert lo < hi
    # continued-fraction method
    def rec(lo, hi):
        fl = lo.numerator // lo.denominator
        if fl + 1 < hi or (fl + 1 == hi and False):
            pass
        # smallest integer > lo
        n = fl + 1
        if n < hi:
            return F(n)
        # both in (fl, fl+1]: subtract fl, invert
        a = lo - fl
        b = hi - fl
        if a == 0:
            # lo integer: interval (fl, hi) with hi <= fl+1 -> simplest is fl + 1/ceil-ish
            # 1/(hi-fl) < 1/t  ;  need t with fl + 1/t < hi  -> t > 1/(hi-fl)
            t = (1 / b)
            tt = t.numerator // t.denominator + 1
            return fl + F(1, tt)
        r = rec(1 / b, 1 / a)
        return fl + 1 / r
    return rec(lo, hi)

def main():
    terms = 140
    ln2, ln3 = ln2_ln3(terms)
    alpha_lo = ln3[0] / ln2[1]
    alpha_hi = ln3[1] / ln2[0]
    assert alpha_hi - alpha_lo < F(1, 10**100), float(alpha_hi - alpha_lo)
    for e in [int(a) for a in (sys.argv[1:] or ["40", "60", "68", "71", "75"])]:
        X = 2**e
        x = F(1, 3*X)
        l_lo, l_hi = ln1p_bounds(x)
        d_lo = l_lo / ln2[1]
        d_hi = l_hi / ln2[0]
        inner = simplest_in_open(alpha_hi, alpha_lo + d_lo)
        outer = simplest_in_open(alpha_lo, alpha_hi + d_hi)
        ok = inner == outer
        N, K = inner.numerator, inner.denominator
        print(f"X=2^{e}: simplest N/K in (alpha, alpha+delta): K={K} N={N}  standard-map length N+K={N+K}  agree={ok}")
        if not ok:
            print("   outer:", outer.denominator, outer.numerator)

if __name__ == "__main__":
    main()
