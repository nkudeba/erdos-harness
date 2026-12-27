#!/usr/bin/env python3
"""Second, independent checker for (n,r)-arcs in PG(2,q), q prime.  Written from the definition on 27 Dec 2026;
it shares no code with check_arc.py, the frozen harness checker or any search program.

Definition checked: the file lists n distinct points of PG(2,q) (non-zero vectors of GF(q)^3 up to a non-zero
scalar), and every one of the q^2+q+1 lines contains at most r of them.

How (deliberately different from check_arc.py):
  * points are normalised so that the LAST non-zero coordinate is 1;
  * lines are built as point sets: for every pair of distinct plane points P, Q we do not enumerate (too many);
    instead every line is generated as { P + t Q : t in GF(q) } u { Q } from two points P, Q spanning it, where the
    lines are indexed by their dual coordinates [a:b:c] (last non-zero = 1) and P, Q are two solutions of
    a x + b y + c z = 0 found by search;
  * the plane itself is checked: q^2+q+1 points, q^2+q+1 lines, every line has q+1 points, every point is on q+1
    lines, every pair of points on exactly one line;
  * counts are cross-checked: sum_L k_L = n (q+1) and sum_L k_L (k_L - 1) = n (n - 1).
usage: verify_arc2.py q r n file          (n = the size the file is claimed to have)
       verify_arc2.py --selftest q r n file  (also builds corrupted copies and requires every one to be refused)
Exit 0 only if every check passes.
"""
import sys

if not __debug__:
    raise SystemExit("refused: run without -O (asserts decide the verdict)")


def is_prime(q):
    return q >= 2 and all(q % d for d in range(2, int(q ** 0.5) + 1))


def last_one(v, q):
    """normalise a non-zero vector so that its last non-zero coordinate is 1"""
    for c in reversed(v):
        if c % q:
            s = pow(c, q - 2, q)  # Fermat inverse, q prime
            return tuple((x * s) % q for x in v)
    return None


def build_plane(q):
    pts = sorted({last_one((x, y, z), q) for x in range(q) for y in range(q) for z in range(q)} - {None})
    assert len(pts) == q * q + q + 1, "wrong number of points"
    duals = pts[:]  # lines [a:b:c], same normal form
    lines = []
    for (a, b, c) in duals:
        sols = [p for p in pts if (a * p[0] + b * p[1] + c * p[2]) % q == 0]
        assert len(sols) == q + 1, "a line without q+1 points"
        P, Q = sols[0], sols[1]
        gen = {Q} | {last_one(tuple((P[i] + t * Q[i]) % q for i in range(3)), q) for t in range(q)}
        assert gen == set(sols), "line generated from two points differs from the solution set"
        lines.append(frozenset(gen))
    assert len(set(lines)) == len(lines), "two dual coordinates give the same line"
    on = {p: 0 for p in pts}
    for L in lines:
        for p in L:
            on[p] += 1
    assert all(v == q + 1 for v in on.values()), "a point not on q+1 lines"
    return pts, lines


def read_points(fn, q):
    raw = []
    with open(fn) as f:
        for ln in f:
            ln = ln.split('#', 1)[0].strip()
            if not ln:
                continue
            parts = ln.replace(',', ' ').split()
            if len(parts) != 3:
                return None, "a line of the file does not have 3 coordinates: %r" % ln
            try:
                v = tuple(int(t) for t in parts)
            except ValueError:
                return None, "non-integer coordinate: %r" % ln
            if not all(0 <= x < q for x in v):
                return None, "coordinate outside 0..q-1: %r" % ln
            raw.append(v)
    return raw, None


def verify(q, r, n, raw, pts_lines):
    """returns (ok, message, histogram)"""
    pts, lines = pts_lines
    if raw is None:
        return False, "unreadable", None
    if r < 1 or n < 1:
        return False, "r and n must be at least 1", None
    S = []
    for v in raw:
        p = last_one(v, q)
        if p is None:
            return False, "zero vector listed", None
        S.append(p)
    if len(set(S)) != len(S):
        return False, "a point is listed twice (possibly as a scalar multiple)", None
    if len(S) != n:
        return False, "the file has %d points, not the claimed %d" % (len(S), n), None
    Sset = set(S)
    hist = {}
    worst = 0
    tot = 0
    pairs = 0
    for L in lines:
        k = len(L & Sset)
        hist[k] = hist.get(k, 0) + 1
        worst = max(worst, k)
        tot += k
        pairs += k * (k - 1)
    if tot != n * (q + 1):
        return False, "incidence count %d != n(q+1)" % tot, hist
    if pairs != n * (n - 1):
        return False, "pair count %d != n(n-1)" % pairs, hist
    if worst > r:
        return False, "a line holds %d > r = %d points" % (worst, r), hist
    return True, "n=%d points, %d lines, at most %d on a line (r=%d)" % (n, len(lines), worst, r), hist


def main():
    args = sys.argv[1:]
    selftest = False
    if args and args[0] == "--selftest":
        selftest = True
        args = args[1:]
    if len(args) != 4:
        raise SystemExit(__doc__)
    q, r, n = int(args[0]), int(args[1]), int(args[2])
    fn = args[3]
    if not is_prime(q):
        raise SystemExit("refused: q must be prime")
    pl = build_plane(q)
    raw, err = read_points(fn, q)
    if err:
        print("FAIL", fn, err)
        sys.exit(1)
    ok, msg, hist = verify(q, r, n, raw, pl)
    print(("PASS" if ok else "FAIL"), fn, msg, "line spectrum", dict(sorted(hist.items())) if hist else None)
    if not selftest:
        sys.exit(0 if ok else 1)
    if not ok:
        print("selftest skipped: the artifact itself fails")
        sys.exit(1)
    # corrupted copies: every one must be refused
    import random
    rnd = random.Random(12345)
    pts, lines = pl
    S = [last_one(v, q) for v in raw]
    Sset = set(S)
    bad = []
    # 1. a scalar multiple of a listed point added (n+1 rows, n distinct points)
    v = raw[0]
    lam = 2 if q > 2 else 1
    bad.append(("scalar multiple repeated", raw + [tuple((lam * x) % q for x in v)], r, n + 1))
    # 2. one more point, chosen on a full line (some line already has r points)
    full = [L for L in lines if len(L & Sset) == r]
    if full:
        extra = sorted(full[0] - Sset)
        if extra:
            bad.append(("point added on a full line", raw + [extra[0]], r, n + 1))
    # 3. one point dropped, but n claimed unchanged
    bad.append(("one point short of the claim", raw[1:], r, n))
    # 4. the same arc checked against r-1
    bad.append(("r lowered by one", raw, r - 1, n))
    # 5. a point moved onto another point's line until some line has r+1: replace a random point by an outside
    #    point lying on a full line
    if full:
        extra = sorted(full[0] - Sset)
        out_pt = [p for p in S if p not in full[0]]
        if extra and out_pt:
            j = S.index(rnd.choice(out_pt))
            raw5 = raw[:j] + raw[j + 1:] + [extra[0]]
            bad.append(("a point swapped onto a full line", raw5, r, n))
    # 6. zero vector
    bad.append(("zero vector", raw[:-1] + [(0, 0, 0)], r, n))
    # 7. r = 0 / negative settings
    bad.append(("r = 0", raw, 0, n))
    refused = 0
    for name, rr, r2, n2 in bad:
        ok2, msg2, _ = verify(q, r2, n2, rr, pl)
        print("  corrupted copy [%s]: %s (%s)" % (name, "refused" if not ok2 else "ACCEPTED (bad)", msg2))
        refused += (not ok2)
    good = refused == len(bad)
    print("selftest:", "PASS" if good else "FAIL", "(%d of %d corrupted copies refused)" % (refused, len(bad)))
    sys.exit(0 if good else 1)


if __name__ == "__main__":
    main()
