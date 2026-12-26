#!/usr/bin/env python3
"""Independent checker for (n,r)-arcs in PG(2,q), q in {16, 19} (any prime q works too).

Shares no code with the search.  Field arithmetic written here from scratch:
  prime q: integers mod q;
  q = 16: 4-bit polynomials over GF(2), product reduced mod x^4 + x + 1 (bit i = coefficient of x^i).
usage: check_arc.py q r file [file ...]
File: lines 'x y z' (comments with #).  Prints n, max points on a line, and PASS/FAIL for 'at most r on every line'.
"""
import sys
if not __debug__: raise SystemExit("refused: python -O would switch off the asserts that decide here")

def make_field(q):
    if q == 16:
        def mul(a, b):
            prod = 0
            for i in range(4):
                if (b >> i) & 1:
                    prod ^= a << i
            for deg in (6, 5, 4):          # reduce degrees 6..4 using x^4 = x + 1
                if (prod >> deg) & 1:
                    prod ^= (1 << deg) | (0b11 << (deg - 4))
            return prod
        def add(a, b):
            return a ^ b
    else:
        for d in range(2, q):
            if q % d == 0:
                raise SystemExit("q must be prime or 16")
        def mul(a, b):
            return (a * b) % q
        def add(a, b):
            return (a + b) % q
    return add, mul

def main():
    q = int(sys.argv[1]); r = int(sys.argv[2])
    add, mul = make_field(q)
    # brute-force inverses (no tables shared with anything)
    inv = {}
    for a in range(1, q):
        for b in range(1, q):
            if mul(a, b) == 1:
                inv[a] = b
    assert len(inv) == q - 1, "not a field"
    def normalize(v):
        for c in v:
            if c != 0:
                ic = inv[c]
                return tuple(mul(ic, x) for x in v)
        return None
    allv = set()
    for a in range(q):
        for b in range(q):
            for c in range(q):
                n = normalize((a, b, c))
                if n is not None:
                    allv.add(n)
    lines = sorted(allv)
    assert len(lines) == q * q + q + 1
    ok_all = True
    for fn in sys.argv[3:]:
        pts = []
        with open(fn) as f:
            for ln in f:
                ln = ln.split('#')[0].strip()
                if not ln:
                    continue
                x, y, z = (int(t) for t in ln.split())
                assert 0 <= x < q and 0 <= y < q and 0 <= z < q, "coordinate out of range"
                v = normalize((x, y, z))
                assert v is not None, "zero vector"
                pts.append(v)
        distinct = len(set(pts)) == len(pts)
        hist = {}
        mx = 0
        for L in lines:
            c = 0
            for p in pts:
                if add(add(mul(L[0], p[0]), mul(L[1], p[1])), mul(L[2], p[2])) == 0:
                    c += 1
            hist[c] = hist.get(c, 0) + 1
            mx = max(mx, c)
        ok = distinct and mx <= r
        ok_all &= ok
        print("%s: q=%d n=%d distinct=%s lines=%d max_on_line=%d hist=%s -> %s (n,%d)-arc"
              % (fn, q, len(pts), distinct, len(lines), mx, dict(sorted(hist.items())),
                 "PASS" if ok else "FAIL", r))
    sys.exit(0 if ok_all else 1)

main()
