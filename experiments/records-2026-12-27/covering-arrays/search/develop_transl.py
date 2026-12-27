"""Develop a translation starter by the group's v translations.  usage: develop_transl.py starter.json out.txt"""
import sys, json
d = json.load(open(sys.argv[1]))
v, A, g = d["v"], d["starter"], d.get("group", "Z")
add = (lambda a, b: a ^ b) if g == "klein" else (lambda a, b: (a + b) % v)
rows = [[add(a, h) for a in r] for h in range(v) for r in A]
k = len(A[0])
with open(sys.argv[2], "w") as f:
    f.write(f"# CA({len(rows)};3,{k},{v}) developed from a {len(A)}x{k} starter by the translations of {g}\n")
    for r in rows:
        f.write(" ".join(map(str, r)) + "\n")
print(len(rows), k)
