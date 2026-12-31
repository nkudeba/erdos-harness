# Independent check of a claimed 77-monomial PTF for IP on 8 bits. Reads a JSON whose monomials are given either as
# {mask: coeff} or as a list of [mask, coeff]; bit 2i = a_{i+1}, bit 2i+1 = b_{i+1}; standard encoding as check_srin.py.
import itertools, json, sys
raw = json.load(open(sys.argv[1]))
if isinstance(raw, dict) and "coeffs" in raw: raw = raw["coeffs"]
if isinstance(raw, dict): P = {int(k): v for k, v in raw.items()}
else: P = {int(m): c for m, c in raw}
P = {m: c for m, c in P.items() if c != 0}
assert all(isinstance(c, int) for c in P.values()), "non-integer coefficient"
print("monomials:", len(P), "max |c|:", max(abs(c) for c in P.values()))
def ip(z):
    x = [(1 - v) // 2 for v in z]
    return (-1) ** sum(x[2*i] * x[2*i+1] for i in range(4))
mn = None
for z in itertools.product([1, -1], repeat=8):
    val = 0
    for m, c in P.items():
        t = c
        for j in range(8):
            if m >> j & 1: t *= z[j]
        val += t
    v = val * ip(z)
    mn = v if mn is None else min(mn, v)
print("min p*IP over all 256 points:", mn, "->", "VALID PTF" if mn > 0 else "NOT A PTF")
