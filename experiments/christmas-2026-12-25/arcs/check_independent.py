import re, sys, json, itertools, collections
q = int(sys.argv[2]); s = open(sys.argv[1], encoding="utf-8").read()
s = "\n".join(l for l in s.splitlines() if not l.lstrip().startswith("#"))
pts = [tuple(map(int, t)) for t in re.findall(r"(\d+)[ ,]+(\d+)[ ,]+(\d+)", s)]
def norm(p):
    p = [x % q for x in p]; k = next(x for x in p if x); i = pow(k, -1, q); return tuple(x * i % q for x in p)
P = {norm(p) for p in pts}
print("rows read", len(pts), "distinct projective points", len(P), "coordinates in range", all(0 <= x < q for p in pts for x in p))
lines = {norm(v) for v in itertools.product(range(q), repeat=3) if any(v)}
sec = collections.Counter(sum((a*x + b*y + c*z) % q == 0 for x, y, z in P) for a, b, c in lines)
print("lines", len(lines), "largest secant", max(sec), "secant distribution", dict(sorted(sec.items())))
print("sum check", sum(k*v for k, v in sec.items()) == len(P)*(q+1), sum(k*(k-1)*v for k, v in sec.items()) == len(P)*(len(P)-1))
# second way: count through pairs, line by line as spans of two points
best = 0; L = list(P)
for i in range(0, len(L), 7):
    c = collections.Counter()
    for j in range(len(L)):
        if i != j:
            (a, b, d), (e, f, g) = L[i], L[j]; c[norm((b*g - d*f, d*e - a*g, a*f - b*e))] += 1
    best = max(best, max(c.values()) + 1)
print("largest line through sampled points, counted from pairs:", best)
