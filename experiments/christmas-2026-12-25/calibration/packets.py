#!/usr/bin/env python3
"""Referee calibration: deal items to judges, and score the verdicts against the key.

    python packets.py deal  <calib dir> [--drop 3,17]     # writes packets/<judge>-<part>.md and deal.json
    python packets.py score <calib dir> [--drop 3,17]     # reads verdicts/<judge>-<part>.json
    python packets.py reasons <calib dir> [--drop 3,17]   # writes reasons.jsonl: each rejection of a flawed item beside its planted flaw

Each protocol has two judges. Judge 1 sees 12 bases sound and 12 flawed, judge 2 the opposite versions, so a protocol sees every
item once and no judge sees both versions of a base. The packets carry no sign of the key."""
import argparse
import json
import random
from math import comb
from pathlib import Path

PROTOCOLS = "ADFB"          # referee; step-by-step referee; referee with a Python sandbox; adversary
PARTS = 3


def rows(p: Path) -> list[dict]:
    return [json.loads(x) for x in p.read_text(encoding="utf-8").splitlines() if x.strip()]


def deal(d: Path, drop: set[int]) -> None:
    items, key = {r["item"]: r for r in rows(d / "items.jsonl")}, rows(d / "key.jsonl")
    by = {(int(k["base"]), k["version"]): k["item"] for k in key}
    bases = sorted({b for b, _ in by} - drop)
    rng, out = random.Random(20261225), {}
    (d / "packets").mkdir(exist_ok=True)
    (d / "verdicts").mkdir(exist_ok=True)
    for proto in PROTOCOLS:
        first = set(rng.sample(bases, len(bases) // 2))
        for judge in (1, 2):
            mine = [by[b, "sound" if (b in first) == (judge == 1) else "flawed"] for b in bases]
            rng.shuffle(mine)
            for part in range(PARTS):
                name, ids = f"{proto}{judge}-{part + 1}", mine[part::PARTS]
                out[name] = ids
                (d / "packets" / f"{name}.md").write_text("\n\n".join(
                    f"===== CLAIM {i} =====\n\nSTATEMENT:\n{items[i]['statement']}\n\nPROOF:\n{items[i]['proof']}" for i in ids) + "\n",
                    encoding="utf-8", newline="\n")
    (d / "deal.json").write_text(json.dumps(out, indent=1), encoding="utf-8")
    print(f"{len(bases)} bases, {len(out)} packets")


def interval(k: int, n: int, conf: float = 0.95) -> tuple[float, float]:
    """Clopper-Pearson by bisection."""
    if not n:
        return 0.0, 1.0
    tail = lambda p, lo, hi: sum(comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(lo, hi + 1))

    def solve(f):
        a, b = 0.0, 1.0
        for _ in range(60):
            m = (a + b) / 2
            a, b = (m, b) if f(m) else (a, m)
        return a
    a = (1 - conf) / 2
    return (0.0 if k == 0 else solve(lambda p: tail(p, k, n) < a)), (1.0 if k == n else solve(lambda p: tail(p, 0, k) > a))


def load(d: Path, drop: set[int]) -> tuple[dict, dict]:
    """The key, and {protocol: {item: verdict or None}} without the dropped bases."""
    key, dealt = {r["item"]: r for r in rows(d / "key.jsonl")}, json.loads((d / "deal.json").read_text(encoding="utf-8"))
    acc: dict = {p: {} for p in PROTOCOLS}
    for name, ids in dealt.items():
        f = d / "verdicts" / f"{name}.json"
        got = {str(v["item"]): v for v in json.loads(f.read_text(encoding="utf-8"))} if f.exists() else {}
        for i in ids:
            if int(key[i]["base"]) not in drop:
                acc[name[0]][i] = got.get(i)
    return key, acc


def reasons(d: Path, drop: set[int]) -> int:
    """Rejections of flawed items, for a grader who says whether the stated reason is the planted flaw (a lucky reject is not a catch)."""
    key, acc = load(d, drop)
    out = [{"id": f"{p}:{i}", "planted": key[i]["flaw"], "stated": next((v[k] for k in ("first_error", "how") if v.get(k)), "")}
           for p, a in acc.items() for i, v in a.items()
           if v and key[i]["version"] == "flawed" and (v.get("broken") is True if p == "B" else v.get("valid") is False)]
    (d / "reasons.jsonl").write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in out), encoding="utf-8")
    return len(out)


def score(d: Path, drop: set[int] = frozenset()) -> dict:
    key, acc = load(d, drop)
    out: dict = {}
    for p, a in acc.items():
        ok = lambda v: None if v is None else (v.get("valid") is True if p != "B" else v.get("broken") is False)
        bad = {i: ok(v) for i, v in a.items() if key[i]["version"] == "flawed"}
        good = {i: ok(v) for i, v in a.items() if key[i]["version"] == "sound"}
        fa, fr = [i for i, x in bad.items() if x is True], [i for i, x in good.items() if x is False]
        n, m = sum(x is not None for x in bad.values()), sum(x is not None for x in good.values())
        out[p] = {"flawed": n, "false_accepts": fa, "fa_rate": [round(x, 3) for x in ((len(fa) / n) if n else 0, *interval(len(fa), n))],
                  "sound": m, "false_rejects": fr, "fr_rate": [round(x, 3) for x in ((len(fr) / m) if m else 0, *interval(len(fr), m))],
                  "missing": [i for i, v in a.items() if v is None]}
        seen = [(float(v["p_correct"]), key[i]["version"] == "sound") for i, v in a.items() if v and isinstance(v.get("p_correct"), (int, float))]
        if seen:
            out[p]["brier"] = round(sum((x - y) ** 2 for x, y in seen) / len(seen), 3)
    base = lambda i: key[i]["base"]
    for p in PROTOCOLS[1:]:
        miss = lambda q: {base(i) for i in out[q]["false_accepts"]}
        out[f"A and {p} both pass"] = {"flawed bases missed by both": sorted(miss("A") & miss(p)),
                                       "sound bases refused by either": sorted({base(i) for q in ("A", p) for i in out[q]["false_rejects"]})}
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["deal", "score", "reasons"])
    ap.add_argument("dir", type=Path)
    ap.add_argument("--drop", default="")
    a = ap.parse_args()
    dropped = {int(x) for x in a.drop.split(",") if x}
    if a.cmd == "deal":
        deal(a.dir, dropped)
    elif a.cmd == "reasons":
        print(reasons(a.dir, dropped), "rejections of flawed items")
    else:
        print(json.dumps(score(a.dir, dropped), indent=1))
