"""Compare run_2_41.jsonl with OEIS A388302 (n=2..79, copied from the entry on 2026-12-27) and re-check every witness
from the definition: distinct, sorted, product == n!, spread == f."""
import json, math, sys
A = [1,1,2,2,2,2,4,6,7,6,9,9,9,12,14,12,15,16,17,18,19,19,20,21,22,24,24,24,27,27,29,30,30,32,34,33,34,34,37,37,38,38,
     39,41,41,41,44,45,46,46,48,48,50,50,52,53,53,53,56,56,56,58,62,62,64,64,64,64,66,66,68,68,68,70,71,72,73,72]
ok = True
for line in open(sys.argv[1] if len(sys.argv) > 1 else "run_2_41.jsonl"):
    r = json.loads(line); n, W = r["n"], r["witness"]
    good = (len(set(W)) == len(W) >= 2 and W == sorted(W) and math.prod(W) == math.factorial(n)
            and W[-1] - W[0] == r["f"] and r["f"] == A[n - 2])
    ok &= good
    if not good: print("MISMATCH", n, r["f"], A[n - 2])
print("all match OEIS and witnesses verify" if ok else "FAIL")
