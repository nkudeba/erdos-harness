#!/usr/bin/env python3
"""invhash.py probfile...: print 'hash file' with an invariant of the orbit problem (conjugate groups give equal hashes)."""
import sys, hashlib
for fn in sys.argv[1:]:
    with open(fn) as f:
        hdr = f.readline().split(); f.readline()
        tok = f.read().split()
    i = 0
    m = int(tok[i]); i += 1
    osz = [int(x) for x in tok[i:i + m]]; i += m
    i += sum(osz)
    k = int(tok[i]); i += 1
    lsz = [int(x) for x in tok[i:i + k]]; i += k
    A = [[int(x) for x in tok[i + L * m:i + (L + 1) * m]] for L in range(k)]
    inv = (hdr[2], tuple(sorted(osz)), tuple(sorted((lsz[L], tuple(sorted((osz[j], A[L][j]) for j in range(m) if A[L][j]))) for L in range(k))))
    print(hashlib.md5(repr(inv).encode()).hexdigest()[:16], fn)
