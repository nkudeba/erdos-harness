#!/usr/bin/env python3
"""mkspec.py q r table n found.txt [source_ref source_url] : build a domain.py problem spec for one arcs cell inside spec/ of this folder
(checker copied byte for byte from problems/arcs/checkers/arc.py, conic self-test artifacts for q, the found arc as JSON).
The main session may copy spec/ into problems/arcs/ after review; this script writes nothing outside this folder."""
import sys, os, json, hashlib, shutil
q, r, table, n, found = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
SREF = sys.argv[6] if len(sys.argv) > 6 else "M. Braun, New lower bounds on the size of (n,r)-arcs in PG(2,q), J. Combin. Des. 27 (2019), arXiv:1808.02702, Table 3"
SURL = sys.argv[7] if len(sys.argv) > 7 else "https://arxiv.org/abs/1808.02702"
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
D = os.path.join(HERE, "spec")
os.makedirs(os.path.join(D, "checkers"), exist_ok=True); os.makedirs(os.path.join(D, "artifacts"), exist_ok=True)
os.makedirs(os.path.join(D, "found"), exist_ok=True)
shutil.copyfile(os.path.join(ROOT, "problems", "arcs", "checkers", "arc.py"), os.path.join(D, "checkers", "arc.py"))
def sha(p): return hashlib.sha256(open(os.path.join(D, p), "rb").read()).hexdigest()
def dump(p, obj):
    with open(os.path.join(D, p), "w") as f: json.dump(obj, f, indent=0)
conic = [[1, t, t * t % q] for t in range(q)] + [[0, 0, 1]]          # y^2 = xz
dump("artifacts/conic-%d.json" % q, conic)
dump("artifacts/conic-%d-one-point-more.json" % q, conic + [[1, 0, 1]])   # (1,0,1) is not on the conic
dump("artifacts/conic-%d-one-point-short.json" % q, conic[:-1])
dump("artifacts/conic-%d-multiple.json" % q, conic[:-1] + [[2, 2, 2]])    # 2*(1,1,1) repeats a conic point
pts = [[int(t) for t in l.split("#", 1)[0].split()] for l in open(found) if l.split("#", 1)[0].strip()]
art = "found/pg2-%d-%d-%d.json" % (q, r, len(pts))
dump(art, pts)
spec = {
    "schema_version": 2, "namespace": "arcs", "id": "pg2-%d-%d" % (q, r), "field": "math",
    "source": {"ref": SREF, "url": SURL},
    "statement": "Is there a set of more than %d points in the projective plane over the field with %d elements with at most %d points on every line? (The published tables have %d as the best known size.)" % (table, q, r, table),
    "open": True,
    "success": "at least %d points that the frozen checker accepts" % n,
    "known_best": {"value": table, "direction": "max", "source": "lower bound in the source above", "as_of": "2026-12-27"},
    "verifier": {
        "kind": "certificate",
        "checker": {"path": "checkers/arc.py", "sha256": sha("checkers/arc.py")},
        "params": {"q": q, "r": r, "n": n},
        "selftest": {
            "artifact": {"path": "artifacts/conic-%d.json" % q, "sha256": sha("artifacts/conic-%d.json" % q)},
            "params": {"q": q, "r": 2, "n": q + 1},
            "bad": [{"path": p, "sha256": sha(p)} for p in ("artifacts/conic-%d-one-point-more.json" % q, "artifacts/conic-%d-one-point-short.json" % q, "artifacts/conic-%d-multiple.json" % q)],
        },
        "seconds": 60,
    },
    "literature": {"openalex_fields": [26], "sites": ["arxiv.org"]},
    "notes": "On 2026-12-27 a set of %d points was found here (experiments/records-2026-12-27/arcs). Not reviewed or published; a new run should aim at %d." % (len(pts), len(pts) + 1),
}
with open(os.path.join(D, "pg2-%d-%d.json" % (q, r)), "w") as f: json.dump(spec, f, indent=1)
print("wrote", os.path.join(D, "pg2-%d-%d.json" % (q, r)), "and", art)
