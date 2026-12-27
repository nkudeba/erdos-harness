"""Constants for brute.c: A = floor(frac(log2 3) 2^128) and an enclosure of delta 2^128, delta = log2(1+1/(3X)).
Computed twice: exact Fraction series (simplest_fraction.py) and Python's correctly rounded decimal ln; they must agree."""
import sys
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from simplest_fraction import ln2_ln3, ln1p_bounds
e = int(sys.argv[1]); X = 2**e
T = 2**128
ln2, ln3 = ln2_ln3(140)
alo, ahi = ln3[0]/ln2[1], ln3[1]/ln2[0]
A1, A2 = ((alo-1)*T).__floor__(), ((ahi-1)*T).__floor__()
assert A1 == A2
getcontext().prec = 80
Ad = int(((D(3).ln()/D(2).ln()) - 1) * D(T))
assert Ad == A1, (Ad, A1)
x = F(1, 3*X); l_lo, l_hi = ln1p_bounds(x)
DLO = ((l_lo/ln2[1])*T).__floor__(); DHI = ((l_hi/ln2[0])*T).__ceil__()
assert DLO <= DHI
h = lambda v: (f"{v>>64:x}", f"{v & (2**64-1):x}")
print(*h(A1), *h(DLO), *h(DHI))
