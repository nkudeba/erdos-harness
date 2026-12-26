import json, sys
S = sys.argv[1]
W = {"settles all": 4, "warmer": 3, "fades": 2, "same wall": 1, "cold": 0}
qs = ["q2", "q3", "q4", "q5"]; arms = {}
for q in qs:
    lab = {k["file"].split(".")[0]: k["label"] for k in json.load(open(f"{S}/packs-key/{q}/cand/cand.json"))}
    rows = {json.loads(l)["file"].split(".")[0]: json.loads(l) for l in open(f"{S}/tA/{q}.jsonl")}
    sc = {"compass": {f: W[r["train"]["word"]] * 10 + (r["train"]["gain"] or 0) for f, r in rows.items()}}
    for n in "m1 m2 p1 p2".split():
        sc[n] = json.load(open(f"{S}/judge/{n}-answer.json"))[q]
    P = [f for f in lab if lab[f] == "partial"]; D = [f for f in lab if lab[f] == "dead"]
    for a, s in sc.items():
        t = arms.setdefault(a, [0, 0]); t[0] += sum(1 if s[p] > s[d] else .5 if s[p] == s[d] else 0 for p in P for d in D); t[1] += len(P) * len(D)
for a, (r, n) in arms.items(): print(f"{a}: partial above dead {r}/{n} = {r/n:.2f}")
