#!/usr/bin/env python3
"""Is the judges' 0-3 significance scale usable? 36 published results and exercises with a hidden class.

    python anchors.py deal  <anchors dir> <packets dir>   # rating packets R<judge>-<part>.md, pair packets P<judge>.md, deal.json (stays with the key)
    python anchors.py score <anchors dir> <verdicts dir>  # R*.json: [{"item","significance","named"}], P*.json: [{"pair","better","named"}]

Rating judges use the engine's scale; pair judges say which of two an expert would rather have proved (Bradley-Terry fit).
An item that any judge can name is also scored without: recognition is not judgement."""
import json
import math
import random
import sys
from pathlib import Path


def rows(p):
    return [json.loads(x) for x in p.read_text(encoding="utf-8").splitlines() if x.strip()]


def auc(a, b):
    """The chance that a random member of a beats a random member of b, ties counting half."""
    return sum((x > y) + 0.5 * (x == y) for x in a for y in b) / (len(a) * len(b)) if a and b else float("nan")


def bradley_terry(items, wins, prior=0.1):
    """Maximum posterior log strengths; a small symmetric prior keeps unbeaten items finite."""
    s = {i: 0.0 for i in items}
    for _ in range(4000):
        g = {i: -prior * s[i] for i in items}
        for w, l in wins:
            p = 1 / (1 + math.exp(s[w] - s[l]))
            g[w] += p
            g[l] -= p
        for i in items:
            s[i] += 0.1 * g[i]
    return s


def deal(d, out):
    items, key = {r["item"]: r["text"] for r in rows(d / "items.jsonl")}, {r["item"]: r for r in rows(d / "key.jsonl")}
    rng, plan = random.Random(1225), {"R": {}, "P": {}}
    out.mkdir(parents=True, exist_ok=True)
    for judge in (1, 2):                                      # each part gets 4 items of each class
        parts = [[], [], []]
        for c in ("solid", "minor", "exercise"):
            ids = sorted(i for i in items if key[i]["class"] == c)
            rng.shuffle(ids)
            for n, i in enumerate(ids):
                parts[n % 3].append(i)
        for n, ids in enumerate(parts, 1):
            rng.shuffle(ids)
            plan["R"][f"R{judge}-{n}"] = ids
            (out / f"R{judge}-{n}.md").write_text("\n\n".join(f"===== RESULT {i} =====\n{items[i]}" for i in ids) + "\n", encoding="utf-8")
    ids = sorted(items)                                       # 108 pairs: six random perfect matchings, 36 pairs a judge
    pairs, seen = [], set()
    while len(pairs) < 108:
        rng.shuffle(ids)
        m = [tuple(ids[k:k + 2]) for k in range(0, 36, 2)]
        if not any(frozenset(p) in seen for p in m):
            seen |= {frozenset(p) for p in m}
            pairs += m
    for j in range(3):
        mine = pairs[j * 36:(j + 1) * 36]
        plan["P"].update({f"{j + 1}-{n:02d}": p for n, p in enumerate(mine, 1)})
        (out / f"P{j + 1}.md").write_text("\n\n".join(f"===== PAIR {j + 1}-{n:02d} =====\nFIRST: {items[a]}\n\nSECOND: {items[b]}"
                                                       for n, (a, b) in enumerate(mine, 1)) + "\n", encoding="utf-8")
    (d / "deal.json").write_text(json.dumps(plan, indent=1), encoding="utf-8")


def score(d, v):
    key, plan = {r["item"]: r["class"] for r in rows(d / "key.jsonl")}, json.loads((d / "deal.json").read_text(encoding="utf-8"))
    rate, named, wins, missing = {i: [] for i in key}, set(), [], []
    for name, ids in plan["R"].items():
        got = {r["item"]: r for r in json.loads((v / f"{name}.json").read_text(encoding="utf-8"))}
        for i in ids:
            if i not in got:
                missing.append((name, i))
                continue
            rate[i].append(int(got[i]["significance"]))
            named |= {i} if got[i].get("named") else set()
    for j in (1, 2, 3):
        for r in json.loads((v / f"P{j}.json").read_text(encoding="utf-8")):
            a, b = plan["P"][r["pair"]]
            wins.append((a, b) if r["better"] == "first" else (b, a))
            named |= {{"first": a, "second": b}[x] for x in (r.get("named") or []) if x in ("first", "second")}
    bt, mean = bradley_terry(list(key), wins), {i: sum(x) / len(x) for i, x in rate.items() if x}

    def table(keep):
        of = lambda s, c: [s[i] for i in s if key[i] == c and i in keep]
        return {n: {f"{a} over {b}": round(auc(of(s, a), of(s, b)), 3) for a, b in (("solid", "minor"), ("minor", "exercise"), ("solid", "exercise"))}
                for n, s in (("0-3 rating", mean), ("pairwise", bt))} | {"n": {c: len(of(mean, c)) for c in ("solid", "minor", "exercise")}}
    one = lambda c: [x for i, xs in rate.items() if key[i] == c for x in xs]
    return {"all": table(set(key)), "not named by any judge": table(set(key) - named), "named": len(named), "missing": missing,
            "ratings": {c: {s: one(c).count(s) for s in range(4)} for c in ("solid", "minor", "exercise")},
            "solid rated 2 or more": round(sum(x >= 2 for x in one("solid")) / len(one("solid")), 3),
            "minor rated 2 or more": round(sum(x >= 2 for x in one("minor")) / len(one("minor")), 3),
            "judges agree on 0-3": round(sum(len(set(x)) == 1 for x in rate.values()) / len(rate), 3),
            "means": {i: [key[i], round(mean[i], 2), round(bt[i], 2)] for i in sorted(mean, key=lambda i: -bt[i])}}


if __name__ == "__main__":
    a, b = Path(sys.argv[2]), Path(sys.argv[3])
    deal(a, b) if sys.argv[1] == "deal" else print(json.dumps(score(a, b), indent=1))
