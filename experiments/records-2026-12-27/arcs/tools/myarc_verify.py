# My own arc check, from the definition: n distinct points of PG(2,q), q prime, such that no line contains more than r of them.
# A point is a nonzero triple over GF(q) up to scalars; point (x,y,z) lies on line [a,b,c] iff ax+by+cz == 0 (mod q).
import sys
q, r, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
assert q > 1 and all(q % d for d in range(2, q)), "q must be prime here"
def norm(v):
    v = [x % q for x in v]
    i = next(i for i, x in enumerate(v) if x)        # raises on the zero triple
    inv = pow(v[i], -1, q)
    return tuple(x * inv % q for x in v)
pts = [norm(list(map(int, l.split()))) for l in open(path) if l.strip() and not l.startswith("#")]
assert len(set(pts)) == len(pts), "a point is repeated (up to scalars)"
lines = {norm([a, b, c]) for a in range(q) for b in range(q) for c in range(q) if (a, b, c) != (0, 0, 0)}
assert len(lines) == q * q + q + 1
worst = max(sum(1 for (x, y, z) in pts if (a * x + b * y + c * z) % q == 0) for (a, b, c) in lines)
ok = worst <= r
print(f"PG(2,{q}): {len(pts)} points, most on one line {worst}: {'an' if ok else 'NOT an'} ({len(pts)},{r})-arc")
sys.exit(0 if ok else 1)
