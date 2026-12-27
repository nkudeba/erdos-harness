#!/usr/bin/env python3
"""Independent checker for a (v,k,t) covering design, written from the definition.

A (v,k,t) covering design is a family of k-element subsets (blocks) of {1,...,v} such that every
t-element subset of {1,...,v} is contained in at least one block.

Usage: python3 check_cover.py v k t FILE [B]
  FILE: one block per line, points written as integers 1..v separated by spaces or commas.
        Blank lines and lines starting with '#' are ignored. Any other content is an error.
  B   : optional claimed number of blocks; the file must contain exactly B blocks.
Exit 0 and print 'VALID' only if every check passes; otherwise print 'INVALID: reason', exit 1.

This program shares no code with the search programs.
"""
import sys
from itertools import combinations
from math import comb


def fail(msg):
    print("INVALID:", msg)
    sys.exit(1)


def main():
    if sys.flags.optimize:
        fail("refusing to run under python -O")
    if len(sys.argv) not in (5, 6):
        fail("usage: check_cover.py v k t FILE [B]")
    try:
        v, k, t = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    except ValueError:
        fail("v, k, t must be integers")
    if not (1 <= t <= k <= v):
        fail(f"need 1 <= t <= k <= v, got v={v} k={k} t={t}")
    claimed = None
    if len(sys.argv) == 6:
        claimed = int(sys.argv[5])
        if claimed < 1:
            fail("claimed block count must be at least 1")

    blocks = []
    with open(sys.argv[4]) as f:
        for lineno, line in enumerate(f, 1):
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            toks = s.replace(",", " ").split()
            pts = []
            for tok in toks:
                if not tok.isdigit():
                    fail(f"line {lineno}: token {tok!r} is not a positive integer")
                pts.append(int(tok))
            if len(pts) != k:
                fail(f"line {lineno}: block has {len(pts)} entries, expected {k}")
            if len(set(pts)) != k:
                fail(f"line {lineno}: block has repeated points")
            for p in pts:
                if p < 1 or p > v:
                    fail(f"line {lineno}: point {p} outside 1..{v}")
            blocks.append(tuple(sorted(pts)))
    if not blocks:
        fail("no blocks")
    if claimed is not None and len(blocks) != claimed:
        fail(f"file has {len(blocks)} blocks, claimed {claimed}")

    # Method 1: collect every t-subset of every block; the union must be all C(v,t) t-subsets.
    covered = set()
    for blk in blocks:
        covered.update(combinations(blk, t))
    total = comb(v, t)
    if len(covered) != total:
        fail(f"{total - len(covered)} of {total} t-subsets are not covered (method 1)")

    # Method 2: walk through every t-subset of {1..v} and look it up.
    n = 0
    for ts in combinations(range(1, v + 1), t):
        n += 1
        if ts not in covered:
            fail(f"t-subset {ts} not covered (method 2)")
    if n != total:
        fail("internal count mismatch")

    # Method 3 (when affordable): for every t-subset, scan the blocks as bitmasks for a superset.
    masks = [sum(1 << (p - 1) for p in blk) for blk in blocks]
    if total * len(masks) <= 4 * 10**7:
        for ts in combinations(range(1, v + 1), t):
            tm = sum(1 << (p - 1) for p in ts)
            for m in masks:
                if m & tm == tm:
                    break
            else:
                fail(f"t-subset {ts} not covered (method 3)")
        m3 = "yes"
    else:
        m3 = "skipped (too large)"

    print(f"VALID: ({v},{k},{t}) covering design with {len(blocks)} blocks; "
          f"{total} t-subsets all covered; method 3 {m3}; "
          f"distinct blocks {len(set(blocks))}")
    sys.exit(0)


if __name__ == "__main__":
    main()
