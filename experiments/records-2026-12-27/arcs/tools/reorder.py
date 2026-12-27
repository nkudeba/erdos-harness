import sys, re
rows = []
for l in open(sys.argv[1]):
    p = l.split()
    if len(p) < 8: continue
    r = int(p[1]); t = int(p[3]); m = re.search(r"_n(\d+)_", p[2]); n = int(m.group(1)) if m else 0
    pr = 0 if 9 <= r <= 18 else (1 if r >= 19 else 2)
    rows.append((pr, t - 1 - n, l.rstrip()))
rows.sort(key=lambda x: (x[0], x[1]))
for x in rows: print(x[2])
