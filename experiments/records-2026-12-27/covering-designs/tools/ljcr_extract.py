#!/usr/bin/env python3
"""Read LJCR coverdata.json from stdin, write a bounds table without submitter names.

Columns: v k t size low_bd method_of_latest date_of_latest n_improvements date_of_first
"""
import json, re, sys

d = json.load(sys.stdin)
out = open(sys.argv[1], "w")
n = 0
for name, e in d.items():
    v, k, t = map(int, re.findall(r"\d+", name))
    imps = e["imps"]
    meth = imps[0][1] if imps else ""
    date = imps[0][3][:10] if imps else ""
    first = imps[-1][3][:10] if imps else ""
    row = [v, k, t, e["size"], e["low_bd"], meth.replace("\t", " "), date, len(imps), first]
    out.write("\t".join(map(str, row)) + "\n")
    n += 1
print(n)
