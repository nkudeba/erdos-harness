#!/usr/bin/env python3
"""check16.py file r : second, separately written checker for arcs in PG(2,16) (shares no code with check_arc.py).
GF(16) = GF(2)[a]/(a^4+a+1), element = 4-bit integer (bit i = coefficient of a^i), multiplied through exp/log tables.
Lines are obtained from pairs of arc points (cross product), not by enumerating the plane: for every line spanned by
two arc points we collect the arc points on it; the largest such set is the maximum number of arc points on a line."""
import sys, itertools
if not __debug__: raise SystemExit("refused: python -O would switch off the asserts that decide here")
EXP, LOG = [0] * 30, [None] * 16
v = 1
for i in range(15):
    EXP[i] = EXP[i + 15] = v
    LOG[v] = i
    v <<= 1
    if v & 0x10:
        v ^= 0x13
assert sorted(EXP[:15]) == list(range(1, 16))
def mul(a, b):
    return 0 if a == 0 or b == 0 else EXP[LOG[a] + LOG[b]]
def inv(a):
    return EXP[(15 - LOG[a]) % 15]
def scale(p):
    lead = next(c for c in p if c)
    k = inv(lead)
    return tuple(mul(k, c) for c in p)
def cross(p, s):
    return (mul(p[1], s[2]) ^ mul(p[2], s[1]), mul(p[2], s[0]) ^ mul(p[0], s[2]), mul(p[0], s[1]) ^ mul(p[1], s[0]))
fn, r = sys.argv[1], int(sys.argv[2])
raw = []
for line in open(fn):
    line = line.split("#")[0].split()
    if len(line) == 3:
        raw.append(tuple(int(x) for x in line))
assert all(0 <= c < 16 for p in raw for c in p) and all(any(p) for p in raw)
pts = [scale(p) for p in raw]
n = len(pts); distinct = len(set(pts)) == n
on = {}
for i, j in itertools.combinations(range(n), 2):
    L = scale(cross(pts[i], pts[j]))
    s = on.setdefault(L, set()); s.add(i); s.add(j)
mx = max(len(s) for s in on.values()) if on else min(n, 1)
# incidence identity on the spanned lines: sum over lines of C(k,2) must equal C(n,2)
ident = sum(len(s) * (len(s) - 1) // 2 for s in on.values()) == n * (n - 1) // 2
ok = distinct and ident and mx <= r
print("%s: n=%d distinct=%s spanned_lines=%d max_on_line=%d pair_identity=%s -> %s (n,%d)-arc in PG(2,16)"
      % (fn, n, distinct, len(on), mx, ident, "PASS" if ok else "FAIL", r))
sys.exit(0 if ok else 1)
