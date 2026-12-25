#!/usr/bin/env python3
"""to_coords.py pts.txt in.idx out.txt [comment]: point indices -> coordinates (search side)."""
import sys
pts = [l.split() for l in open(sys.argv[1]) if l.strip()]
idx = [int(l) for l in open(sys.argv[2]) if l.strip()]
with open(sys.argv[3], "w") as f:
    f.write("# %s\n# n=%d, from %s\n" % (sys.argv[4] if len(sys.argv) > 4 else "", len(idx), sys.argv[2]))
    for i in sorted(idx):
        f.write(" ".join(pts[i]) + "\n")
