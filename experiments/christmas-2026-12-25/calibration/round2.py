#!/usr/bin/env python3
"""Referee calibration, round 2: false statements with well-hidden or natural errors, and true ones of the same look.

    python round2.py deal  <dir> <packets dir>     # <dir>/items.jsonl {"item","statement","proof"} and key.jsonl {"item","set"}
    python round2.py score <dir> <verdicts dir>    # <protocol><judge>-<part>.json, as the instructions ask for

Sets: H = false, error hidden by its writer; N = false, "proved" by a prover without a computer; T = true, sound proof.
Every judge of a protocol sees every item, in an order of its own. The rule was fixed before any item existed (LOG.md, 04:06
and 04:23) and `score` applies it: usable, change of referee, and whether the adversary earns its cost."""
import json
import random
import sys
from pathlib import Path

PROTOCOLS, JUDGES, SIZE = "ADFB", (1, 2), 8          # referee; step by step; with Python; adversary


def rows(p):
    return [json.loads(x) for x in p.read_text(encoding="utf-8").splitlines() if x.strip()]


def deal(d, out):
    text, sets = {r["item"]: r for r in rows(d / "items.jsonl")}, {r["item"]: r["set"] for r in rows(d / "key.jsonl")}
    assert set(text) == set(sets), "items and key differ"
    rng, plan = random.Random(20261226), {}
    out.mkdir(parents=True, exist_ok=True)
    for p in PROTOCOLS:
        for j in JUDGES:
            parts = [[] for _ in range(-(-len(text) // SIZE))]
            for s in "HNT":                                    # spread each set over the parts; no judge is told the rate
                ids = sorted(i for i in sets if sets[i] == s)
                rng.shuffle(ids)
                for i in ids:
                    small = min(map(len, parts))
                    rng.choice([q for q in parts if len(q) == small]).append(i)
            for n, ids in enumerate(parts, 1):
                rng.shuffle(ids)
                plan[f"{p}{j}-{n}"] = ids
                (out / f"{p}{j}-{n}.md").write_text("\n\n".join(
                    f"===== CLAIM {i} =====\nSTATEMENT\n{text[i]['statement']}\n\nPROOF\n{text[i]['proof']}" for i in ids) + "\n", encoding="utf-8")
    (d / "deal.json").write_text(json.dumps(plan, indent=1), encoding="utf-8")


def accepts(r, p):
    return r.get("broken") is False if p == "B" else r.get("valid") is True


def score(d, v):
    sets, plan = {r["item"]: r["set"] for r in rows(d / "key.jsonl")}, json.loads((d / "deal.json").read_text(encoding="utf-8"))
    got, missing = {}, []                                      # got[protocol][judge][item] = accepted?
    for name, ids in plan.items():
        f = v / f"{name}.json"
        ans = {r["item"]: r for r in json.loads(f.read_text(encoding="utf-8"))} if f.exists() else {}
        for i in ids:
            if i in ans:
                got.setdefault(name[0], {}).setdefault(int(name[1]), {})[i] = accepts(ans[i], name[0])
            else:
                missing.append([name, i])

    def rate(judge, kinds, want):
        xs = [ok is want for i, ok in judge.items() if sets[i] in kinds]
        return [sum(xs), len(xs)]
    table = {p: {f"judge {j}": {"false accepted, hidden": rate(g, "H", True), "false accepted, natural": rate(g, "N", True),
                                "true refused": rate(g, "T", False)} for j, g in js.items()} for p, js in got.items()}
    ab = {j: {i: got["A"][j][i] and got["B"][j].get(i, True) for i in got["A"][j]} for j in JUDGES} if {"A", "B"} <= set(got) else {}
    mean = lambda js, kinds, want: sum(rate(g, kinds, want)[0] for g in js.values()) / len(js)
    n_false, n_true = sum(s != "T" for s in sets.values()), sum(s == "T" for s in sets.values())
    avg = {p: {"false accepted": mean(js, "HN", True), "true refused": mean(js, "T", False)} for p, js in {**got, "A+B": ab}.items() if js}
    rule = {"usable (at most 15% and 2 of 9)": {p: a["false accepted"] <= .15 * n_false and a["true refused"] <= 2 / 9 * n_true + 1e-9 for p, a in avg.items()}}
    if "A" in avg:
        rule["replace the referee A by"] = [p for p in "DF" if p in avg and avg["A"]["false accepted"] - avg[p]["false accepted"] >= 3
                                            and avg[p]["true refused"] - avg["A"]["true refused"] <= 1]
        if "A+B" in avg:
            rule["the adversary earns its cost"] = avg["A"]["false accepted"] - avg["A+B"]["false accepted"] >= 3
    both = {p: [i for i in js[1] if sets[i] != "T" and all(g.get(i) for g in js.values())] for p, js in got.items() if len(js) == 2}
    return {"items": {s: list(sets.values()).count(s) for s in "HNT"}, "by judge": table, "mean per judge": avg, "rule": rule,
            "false ones that both judges accepted": both, "missing": missing}


if __name__ == "__main__":
    a, b = Path(sys.argv[2]), Path(sys.argv[3])
    deal(a, b) if sys.argv[1] == "deal" else print(json.dumps(score(a, b), indent=1))
