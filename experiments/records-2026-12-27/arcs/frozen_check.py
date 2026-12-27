#!/usr/bin/env python3
"""frozen_check.py q r n file : run the harness's frozen arc checker (problems/arcs/checkers/arc.py, hash-pinned)
on a point list in found/ format, after checking the checker's sha256 against the value the problem files record."""
import sys, json, hashlib, importlib.util, os
if not __debug__:
    raise SystemExit("refused: run without -O")
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
CHK = os.path.join(ROOT, "problems", "arcs", "checkers", "arc.py")
PIN = json.load(open(os.path.join(ROOT, "problems", "arcs", "pg2-17-14.json")))["verifier"]["checker"]["sha256"]
h = hashlib.sha256(open(CHK, "rb").read()).hexdigest()
assert h == PIN, "frozen checker hash mismatch: %s != %s" % (h, PIN)
spec = importlib.util.spec_from_file_location("arc_frozen", CHK)
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
q, r, n, fn = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
doc = []
for ln in open(fn):
    ln = ln.split("#", 1)[0].strip()
    if ln:
        doc.append([int(t) for t in ln.split()])
res = mod.check(doc, {"q": q, "r": r, "n": n})
print("frozen checker (sha256 %s...):" % h[:12], "PASS" if res[0] else "FAIL", res[1])
if len(sys.argv) > 5:  # also write the artifact as JSON for domain.py
    json.dump(doc, open(sys.argv[5], "w"))
sys.exit(0 if res[0] else 1)
