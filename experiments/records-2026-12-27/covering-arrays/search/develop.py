"""Develop a partition-type starter (m x k over v symbols) under the full symmetric group S_v (sharply 3-transitive for
v = 3, 4) and add the v constant rows.  usage: develop.py starter.json out.txt"""
import sys, json, itertools
d = json.load(open(sys.argv[1]))
v, A = d["v"], d["starter"]
k = len(A[0])
rows = []
for perm in itertools.permutations(range(v)):
    for r in A:
        rows.append([perm[a] for a in r])
for s in range(v):
    rows.append([s] * k)
with open(sys.argv[2], "w") as f:
    f.write(f"# CA({len(rows)};3,{k},{v}) developed from a {len(A)}x{k} starter under S_{v} plus {v} constant rows\n")
    for r in rows:
        f.write(" ".join(map(str, r)) + "\n")
print(len(rows), k)
