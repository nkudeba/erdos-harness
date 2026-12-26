# scoreA.py: compass ordering vs labels; pairs (advance, dead) right; true first. Optional judge answers judge/<name>-answer.json
import json, sys, glob, os
P = os.path.dirname(os.path.abspath(__file__))
W = {"settles all": 4, "warmer": 3, "fades": 2, "same wall": 1, "cold": 0, None: -1}
def lab(q): return {k["file"].split(".")[0]: k["label"] for k in json.load(open(f"{P}/packs-key/{q}/cand/cand.json", encoding="utf-8"))}
def pairs(score, labels):
    adv = [f for f, l in labels.items() if l in ("true", "partial")]; dead = [f for f, l in labels.items() if l == "dead"]
    s = sum(1 if score[a] > score[d] else 0.5 if score[a] == score[d] else 0 for a in adv for d in dead)
    tru = [f for f, l in labels.items() if l == "true"][0]
    first = score[tru] > max(v for f, v in score.items() if f != tru)
    tie = score[tru] == max(score.values())
    return s, len(adv) * len(dead), first, tie
qs = sorted(os.path.basename(f)[:-6] for f in glob.glob(f"{P}/tA/q*.jsonl"))
tot = {}
for q in qs:
    labels = lab(q)
    rows = {json.loads(l)["file"].split(".")[0]: json.loads(l) for l in open(f"{P}/tA/{q}.jsonl", encoding="utf-8")}
    comp = {f: W[r["train"]["word"]] * 10 + (r["train"]["gain"] or 0) for f, r in rows.items()}
    line = [f"{q}"]
    for f in sorted(rows):
        r = rows[f]; line.append(f"{f}:{labels[f][:4]}:{r['train']['word']}/{r['held']['word']}:{(r['train']['gain'] or 0):.2f}")
    print(" ".join(line))
    arms = {"compass": comp}
    for j in sorted(glob.glob(f"{P}/judge/*-answer.json")):
        name = os.path.basename(j).split("-")[0]
        try:
            ans = json.load(open(j, encoding="utf-8"))
            arms[name] = {f: float(ans[q][f] if f in ans[q] else ans[q][f"{q}/{f}"]) for f in rows}
        except Exception as e:
            print("  bad", name, q, e)
    for a, sc in arms.items():
        s, n, first, tie = pairs(sc, labels)
        t = tot.setdefault(a, [0, 0, 0, 0]); t[0] += s; t[1] += n; t[2] += first; t[3] += tie
for a, (s, n, f, tie) in tot.items():
    print(f"{a}: pairs {s}/{n} = {s / n:.2f}; true strictly first {f}/{len(qs)}; true tied or first {tie}/{len(qs)}")
