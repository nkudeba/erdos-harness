#!/usr/bin/env python3
"""Parse an LJCR table.html page (read from stdin) into v k t size optimal(0/1)."""
import re, sys, html

s = sys.stdin.read()
out = open(sys.argv[1], "w")
n = 0
for m in re.finditer(r'<a href="show_cover\.php\?v=(\d+)&(?:amp;)?k=(\d+)&(?:amp;)?t=(\d+)"[^>]*>(.*?)</a>', s, re.S):
    v, k, t = map(int, m.group(1, 2, 3))
    inner = m.group(4)
    bold = 1 if re.search(r"<b>|<strong>", inner, re.I) else 0
    txt = html.unescape(re.sub(r"<[^>]*>", "", inner)).strip().replace(",", "")
    if not txt.isdigit():
        continue
    out.write(f"{v}\t{k}\t{t}\t{txt}\t{bold}\n")
    n += 1
print(n)
