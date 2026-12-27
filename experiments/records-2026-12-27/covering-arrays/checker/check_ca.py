#!/usr/bin/env python3
"""Independent covering-array checker, written from the definition only.

A CA(N; t, k, v) is an N x k array over {0, ..., v-1} such that every choice of t columns shows each of the v^t
t-tuples of symbols in at least one row.

usage: check_ca.py FILE t v [N_claimed k_claimed]
FILE: one row per line, k integers separated by whitespace; blank lines and lines starting with '#' are ignored.
Prints 'VALID CA(N;t,k,v)' and exits 0 only if every t-subset of columns is fully covered.  No assert statements are
used, so 'python -O' does not switch any test off; the script refuses to run under -O anyway."""
import sys
from itertools import combinations, product


def fail(msg):
    print("INVALID:", msg)
    sys.exit(1)


def main():
    if not __debug__:
        fail("refusing to run under python -O")
    if len(sys.argv) not in (4, 6):
        fail("usage: check_ca.py FILE t v [N k]")
    path = sys.argv[1]
    try:
        t, v = int(sys.argv[2]), int(sys.argv[3])
    except ValueError:
        fail("t and v must be integers")
    if t < 1 or v < 2:
        fail(f"need t >= 1 and v >= 2, got t={t} v={v}")
    rows = []
    with open(path) as fh:
        for line in fh:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.replace(",", " ").split()
            row = []
            for p in parts:
                if not p.lstrip("-").isdigit():
                    fail(f"non-integer entry {p!r}")
                row.append(int(p))
            rows.append(row)
    if len(rows) < 1:
        fail("no rows")
    k = len(rows[0])
    if k < t:
        fail(f"k={k} < t={t}")
    for n, row in enumerate(rows):
        if len(row) != k:
            fail(f"row {n} has {len(row)} entries, expected {k}")
        for a in row:
            if a < 0 or a >= v:
                fail(f"row {n} has symbol {a} outside 0..{v-1}")
    N = len(rows)
    if len(sys.argv) == 6:
        if int(sys.argv[4]) != N or int(sys.argv[5]) != k:
            fail(f"claimed N={sys.argv[4]} k={sys.argv[5]} but file has N={N} k={k}")
    if N < v ** t:
        fail(f"N={N} < v^t={v**t}: cannot cover")
    cols = list(zip(*rows))
    need = v ** t
    nsets = 0
    for S in combinations(range(k), t):
        seen = set()
        for r in range(N):
            seen.add(tuple(cols[c][r] for c in S))
        if len(seen) != need:
            missing = [tup for tup in product(range(v), repeat=t) if tup not in seen]
            fail(f"columns {S} miss {len(missing)} tuples, e.g. {missing[0]}")
        nsets += 1
    print(f"VALID CA({N};{t},{k},{v}): all {nsets} column {t}-sets show all {need} tuples")


main()
