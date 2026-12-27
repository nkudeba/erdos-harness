#!/usr/bin/env python3
"""Turn klsolve's double vector (file: lambda as double, then 3^(k-1) doubles) into an integer certificate for klcheck.py.
usage: makecert.py k vec.bin P Q out.cert.gz [scale_bits]"""
import sys, gzip
from array import array
k, path, P, Q, out = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
bits = int(sys.argv[6]) if len(sys.argv) > 6 else 50
a = array('d')
with open(path, 'rb') as f:
    a.frombytes(f.read())
lam = a[0]; v = a[1:]
assert len(v) == 3**(k-1)
mn = min(v); s = (2**bits) / mn
with gzip.open(out, 'wt', compresslevel=6) as f:
    f.write(f"{'KLINF' if out.endswith('.inf.gz') else 'KLCERT'} {k} {P} {Q}\n")
    for x in v:
        f.write(f"{int(round(x*s))}\n")
print(f"wrote {out}: k={k} vector computed at lambda={lam:.12f}, certificate lambda={P}/{Q}")
