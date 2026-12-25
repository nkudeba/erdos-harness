#!/usr/bin/env python3
"""Do the judges rate a paper's main theorem above a side result of the same paper? The authors' own ranking is the key.

    python fresh_pairs.py deal  <pairs dir> <packets dir>   # R<judge>-<part>.md, P<judge>.md, deal.json (stays with the key)
    python fresh_pairs.py score <pairs dir> <verdicts dir>  # R*.json: [{"item","significance","named"}], P*.json: [{"pair","better","named"}]

The papers are younger than the judges' knowledge. A rating judge never sees both results of a pair, or it would only
have to compare. Rule fixed beforehand (LOG.md): the 0-3 scale is usable if the main theorem wins in 75% of the pairs, ties
counting half."""
import json
import random
import sys
from pathlib import Path

from anchors import rows


def pairs_of(d):
    out = {}
    for r in rows(d / "key.jsonl"):
        out.setdefault(int(r["pair"]), {})[r["class"]] = r["item"]
    return dict(sorted(out.items()))


def deal(d, out):
    text, pairs = {r["item"]: r["text"] for r in rows(d / "items.jsonl")}, pairs_of(d)
    rng, plan = random.Random(261225), {"R": {}, "P": {}}
    out.mkdir(parents=True, exist_ok=True)
    for judge in (1, 2):
        flip = [k % 2 for k in range(len(pairs))]             # each part holds one result of every pair, half of them main
        rng.shuffle(flip)
        for part in (0, 1):
            ids = [p["main" if f == part else "side"] for p, f in zip(pairs.values(), flip)]
            rng.shuffle(ids)
            plan["R"][f"R{judge}-{part + 1}"] = ids
            (out / f"R{judge}-{part + 1}.md").write_text("\n\n".join(f"===== RESULT {i} =====\n{text[i]}" for i in ids) + "\n", encoding="utf-8")
    first = {n: rng.random() < .5 for n in pairs}
    for judge in (1, 2):                                      # the second judge reads each pair in the other order
        ids = list(pairs)
        rng.shuffle(ids)
        body = []
        for k, n in enumerate(ids, 1):
            a, b = ("main", "side") if first[n] == (judge == 1) else ("side", "main")
            plan["P"][f"{judge}-{k:02d}"] = [n, a, b]
            body.append(f"===== PAIR {judge}-{k:02d} =====\nFIRST: {text[pairs[n][a]]}\n\nSECOND: {text[pairs[n][b]]}")
        (out / f"P{judge}.md").write_text("\n\n".join(body) + "\n", encoding="utf-8")
    (d / "deal.json").write_text(json.dumps(plan, indent=1), encoding="utf-8")


def score(d, v):
    pairs, plan = pairs_of(d), json.loads((d / "deal.json").read_text(encoding="utf-8"))
    rate, named, missing = {}, set(), []
    for name, ids in plan["R"].items():
        got = {r["item"]: r for r in json.loads((v / f"{name}.json").read_text(encoding="utf-8"))}
        for i in ids:
            if i in got:
                rate.setdefault(i, []).append(int(got[i]["significance"]))
                named |= {i} if got[i].get("named") else set()
            else:
                missing.append([name, i])
    better = {n: [] for n in pairs}
    for j in (1, 2):
        for r in json.loads((v / f"P{j}.json").read_text(encoding="utf-8")):
            n, a, b = plan["P"][r["pair"]]
            better[n].append((a if r["better"] == "first" else b) == "main")
            named |= {pairs[n][a if x == "first" else b] for x in r.get("named") or []}
    mean = {i: sum(x) / len(x) for i, x in rate.items()}
    win = {n: (mean[p["main"]] > mean[p["side"]]) + .5 * (mean[p["main"]] == mean[p["side"]]) for n, p in pairs.items()}
    pw = {n: sum(x) / len(x) for n, x in better.items()}
    clean = [n for n, p in pairs.items() if not {p["main"], p["side"]} & named]
    share = lambda w, keep: round(sum(w[n] for n in keep) / len(keep), 3) if keep else None
    every = lambda c: [x for p in pairs.values() for x in rate[p[c]]]
    return {"pairs": len(pairs), "main rated higher, ties half": share(win, pairs), "ties": sum(x == .5 for x in win.values()),
            "main preferred pairwise": share(pw, pairs), "pairwise judges agree": round(sum(x in (0, 1) for x in pw.values()) / len(pw), 3),
            "results named by a judge": len(named), "same, unnamed pairs only": [len(clean), share(win, clean), share(pw, clean)],
            "ratings": {c: {s: every(c).count(s) for s in range(4)} for c in ("main", "side")}, "missing": missing,
            "by pair": {n: [mean[p["main"]], mean[p["side"]], pw[n]] for n, p in pairs.items()}}


if __name__ == "__main__":
    a, b = Path(sys.argv[2]), Path(sys.argv[3])
    deal(a, b) if sys.argv[1] == "deal" else print(json.dumps(score(a, b), indent=1))
