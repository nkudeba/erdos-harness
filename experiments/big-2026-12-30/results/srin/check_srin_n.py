# Independent check of a claimed integer PTF for IP on 2n bits (exact integer arithmetic).
# Usage: python check_srin_n.py file.json n. Tries two pairings: interleaved (bit 2i = a_i, 2i+1 = b_i) and blocked (bits 0..n-1 = a, n..2n-1 = b).
import json, sys
import numpy as np
raw = json.load(open(sys.argv[1])); n = int(sys.argv[2]); N = 2 * n
if isinstance(raw, dict) and "coeffs" in raw: raw = raw["coeffs"]
P = {int(k): v for k, v in raw.items()} if isinstance(raw, dict) else {int(m): c for m, c in raw}
P = {m: c for m, c in P.items() if c != 0}
assert all(isinstance(c, int) for c in P.values()), "non-integer coefficient"
assert all(0 <= m < 2 ** N for m in P), "mask out of range"
print("monomials:", len(P), "max |c|:", max(abs(c) for c in P.values()))
pts = np.arange(2 ** N, dtype=np.int64)
bits = (pts[:, None] >> np.arange(N)) & 1             # x_j in {0,1}; z_j = (-1)^x_j
val = np.zeros(2 ** N, dtype=object)
for m, c in P.items():
    par = np.bitwise_count(pts & m) & 1 if hasattr(np, "bitwise_count") else np.array([bin(int(p) & m).count("1") & 1 for p in pts])
    val = val + np.where(par == 1, -c, c).astype(object)
for name, pairs in (("interleaved", [(2*i, 2*i+1) for i in range(n)]), ("blocked", [(i, n+i) for i in range(n)])):
    ipv = sum(bits[:, a] * bits[:, b] for a, b in pairs) & 1
    s = np.where(ipv == 1, -1, 1).astype(object)
    mn = min(val * s)
    print(name, "min p*IP over all", 2 ** N, "points:", mn, "->", "VALID PTF" if mn > 0 else "NOT A PTF")
