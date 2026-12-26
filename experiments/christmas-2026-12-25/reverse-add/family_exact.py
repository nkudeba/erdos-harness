"""Exact check of the family m_j = 7 4^j 701041339892 5^j 3 for j = 0..J (evidence only; symbolic.py is the proof).
Prints, per j: k = trailing zeros of n = T(m_j), digits of n, first i >= 1 with T^i(n) ending in 0."""
import sys
def T(x): return x + int(str(x)[::-1])
def tz(x):
    c = 0
    while x % 10 == 0: x //= 10; c += 1
    return c
J = int(sys.argv[1]) if len(sys.argv) > 1 else 200
bad = 0
for j in range(J + 1):
    m = int("7" + "4" * j + "701041339892" + "5" * j + "3")
    n = T(m); x = n; first = None
    for i in range(1, 60):
        x = T(x)
        if x % 10 == 0: first = i; break
    ok = tz(n) == j + 5 and len(str(n)) >= 2 * (j + 5) + 2 and first == 27
    bad += not ok
    if j <= 10 or j % 50 == 0 or not ok:
        print("j=%d k=%d digits=%d first_zero_step=%s %s" % (j, tz(n), len(str(n)), first, "ok" if ok else "FAIL"))
print("j = 0..%d: %d failures" % (J, bad))
