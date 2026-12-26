"""Referee's own exact check (written before reading symbolic.py / pumping.py).
For j in range(J): m_j = 7 4^j 701041339892 5^j 3, n_j = T(m_j).
Checks: n_j has exactly j+5 trailing zeros, 2j+15 digits, >= 2k+2 digits,
T^i(n_j) % 10 != 0 for i=1..26 and T^27(n_j) % 10 == 0."""
import sys
sys.set_int_max_str_digits(0)
if not __debug__:
    raise SystemExit("refuse to run under python -O")
def T(x): return x + int(str(x)[::-1])
def tz(x):
    c = 0
    while x % 10 == 0: x //= 10; c += 1
    return c
J = int(sys.argv[1]) if len(sys.argv) > 1 else 400
assert J >= 1
bad = []
first_zero = {}
for j in range(J):
    m = int("7" + "4"*j + "701041339892" + "5"*j + "3")
    assert len(str(m)) == 2*j + 14
    n = T(m); k = tz(n); L = len(str(n))
    ok = (k == j + 5) and (L == 2*j + 15) and (L >= 2*k + 2)
    x = n; fz = None
    for i in range(1, 28):
        x = T(x)
        if x % 10 == 0:
            fz = i; break
    first_zero[j] = fz
    if not ok or fz != 27: bad.append((j, k, L, fz))
print("checked j = 0 ..", J-1, "; failures:", bad[:10], "count", len(bad))
print("first trailing zero step for j=0..9:", [first_zero[j] for j in range(min(10,J))])
