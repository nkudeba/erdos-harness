import json, sys
d = json.load(open(sys.argv[1]))
tab = {}
for k, v in d.items():
    r1 = max((r for r in v if r["round"] == 1), key=lambda r: r["train_cov"])["held_gain"]
    for r in v:
        if r["round"] == 1 or r["held_gain"] is None: continue
        w = "warmer" if r["word"] == "warmer" else "other"
        up = "beats r1 held by >=0.02" if r["held_gain"] >= r1 + 0.02 else "does not"
        tab.setdefault((w, up), []).append(f"{k}:{r['id']}")
for key, ids in sorted(tab.items()):
    print(key, len(ids), " ".join(ids) if key[1].startswith("beats") else "")
