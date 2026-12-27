#!/usr/bin/env python3
"""The checker must refuse damaged and forged certificates. usage: test_klcheck.py cert_k4.feas.gz cert_k4.inf.gz"""
import sys, gzip, random, subprocess, os, tempfile
from klcheck import read_cert, check, check_infeasible
feas, inf = sys.argv[1], sys.argv[2]
kind, k, P, Q, v = read_cert(feas)
assert kind == "KLCERT" and check(k, P, Q, v, verbose=False), "genuine certificate must pass"
kind2, k2, P2, Q2, v2 = read_cert(inf)
assert kind2 == "KLINF" and check_infeasible(k2, P2, Q2, v2, verbose=False), "genuine infeasibility certificate must pass"
rng = random.Random(1)
results = []
def expect_fail(name, ok):
    results.append((name, not ok)); print(("REFUSED " if not ok else "ACCEPTED(!) ") + name)
# 1. one entry raised by 1 part in 10^6 (LHS of its own inequality grows)
for trial in range(5):
    w = list(v); i = rng.randrange(len(w)); w[i] = w[i] + max(1, w[i] // 10**6)
    expect_fail(f"entry {3*i+2} raised by 1e-6", check(k, P, Q, w, verbose=False))
# 2. lambda raised to the infeasible value
expect_fail("lambda raised to the KLINF value", check(k, P2, Q2, v, verbose=False))
# 3. a zero entry
w = list(v); w[0] = 0
try: ok = check(k, P, Q, w, verbose=False)
except AssertionError: ok = False
expect_fail("zero entry", ok)
# 4. truncated vector
try: ok = check(k, P, Q, v[:-1], verbose=False)
except AssertionError: ok = False
expect_fail("missing last entry", ok)
# 5. forged: constant vector
expect_fail("constant vector", check(k, P, Q, [10**12]*len(v), verbose=False))
# 6. forged: feasible vector reused as infeasibility certificate at the feasible lambda
expect_fail("feasible vector as KLINF at feasible lambda", check_infeasible(k, P, Q, v, verbose=False))
# 7. vector for k used with k+1 header (length mismatch)
try: ok = check(k+1, P, Q, v, verbose=False)
except AssertionError: ok = False
expect_fail("wrong k", ok)
# 8. python -O must be refused
r = subprocess.run([sys.executable, "-O", os.path.join(os.path.dirname(os.path.abspath(__file__)), "klcheck.py"), feas],
                   capture_output=True, text=True)
expect_fail("python -O run", r.returncode == 0)
print(f"{sum(1 for _, f in results if f)}/{len(results)} corrupted or forged certificates refused")
sys.exit(0 if all(f for _, f in results) else 1)
