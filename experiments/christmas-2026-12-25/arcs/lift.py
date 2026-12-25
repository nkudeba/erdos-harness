#!/usr/bin/env python3
"""lift.py probfile outdir : write orbit problems for the proper cyclic subgroups of the group in probfile.

The group is rebuilt from the generator matrices stored in the problem file, so every written subgroup H is an
actual subgroup of that G: a G-invariant solution is a union of H-orbits, and can seed a search over H-orbits.
"""
import sys, os
sys.argv = [sys.argv[0], sys.argv[1], sys.argv[2]]
pf, outdir = sys.argv[1], sys.argv[2]
hdr = open(pf).readline().split()
q = int(hdr[0])
gens_line = open(pf).readlines()[1]
# reuse the geometry/group code of groups.py without running its enumeration
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "groups.py")).read()
cut = src.index("# ---------------- elements: rational canonical forms")
g = {"__name__": "lift"}
sys.argv = ["groups.py", str(q), outdir, "120", "1"]
exec(compile(src[:cut], "groups.py", "exec"), g)
os.makedirs(outdir, exist_ok=True)
gens = []
for part in gens_line[len("# gens "):].strip().split(" | "):
    t = part.split()
    M = tuple(tuple(int(x) for x in t[3 * i:3 * i + 3]) for i in range(3))
    e = int(t[9][1:])
    gens.append(g["perm_of"](M, e))
G = g["closure"](gens, 10000)
print("group order", len(G))
seen = set(); k = 0
IDP = g["IDP"]
for x in G:
    if x == IDP: continue
    H = g["closure"]([x], 10000)
    key = frozenset(H)
    if key in seen or len(H) == len(G): continue
    seen.add(key)
    porb = g["orbits_of"]([x], g["N"], lambda p: p)
    lorb = g["orbits_of"]([x], g["N"], g["line_perm"])
    where = [0] * g["N"]
    for j, o in enumerate(porb):
        for p in o: where[p] = j
    A = []
    for lo in lorb:
        row = [0] * len(porb)
        for p in g["pts_on"][lo[0]]: row[where[p]] += 1
        A.append(row)
    fn = os.path.join(outdir, "h%03d.txt" % k)
    with open(fn, "w") as f:
        f.write("%d %d %d sub%d_of_%s\n" % (q, g["N"], len(H), len(H), os.path.basename(pf)))
        f.write("# gens (subgroup of %s)\n" % pf)
        f.write("%d\n" % len(porb))
        f.write(" ".join(str(len(o)) for o in porb) + "\n")
        for o in porb: f.write(" ".join(map(str, o)) + "\n")
        f.write("%d\n" % len(lorb))
        f.write(" ".join(str(len(o)) for o in lorb) + "\n")
        for row in A: f.write(" ".join(map(str, row)) + "\n")
    print(fn, "order", len(H), "orbits", len(porb))
    k += 1
