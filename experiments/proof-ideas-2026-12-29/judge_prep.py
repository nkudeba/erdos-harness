"""Prepare one judge folder per finished item, and collect the judges' grades.

    python judge_prep.py prep PI_DIR JUDGE_DIR N [N ...]   # JUDGE_DIR/<n>/{note.md, X.md, Y.md, brief.md}
    python judge_prep.py collect JUDGE_DIR                  # grades.jsonl here, unblinded with order.json

X and Y are the two arms' ANSWER.md files, in the order order.json's coin set. The judge sees the idea note; the
operator never opens it.
"""
import json
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GRADES = {"hit": 2, "partial": 1, "miss": 0}


def answer(folder: Path) -> str:
    f = folder / "ANSWER.md"
    return f.read_text(encoding="utf-8", errors="replace") if f.exists() else "(no ANSWER.md was written)\n"


def prep(pi: Path, out: Path, items: list[int]) -> None:
    coin = json.loads((HERE / "order.json").read_text(encoding="utf-8"))["x_is_A"]
    for n in items:
        d = out / str(n)
        d.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / "benchmarks/timesplit/ideas" / f"{n}.md", d / "note.md")
        shutil.copy(pi / f"{n}-A" / "brief.md", d / "brief.md")
        a, b = answer(pi / f"{n}-A"), answer(pi / f"{n}-B")
        x, y = (a, b) if coin[str(n)] else (b, a)
        (d / "X.md").write_text(x, encoding="utf-8", newline="\n")
        (d / "Y.md").write_text(y, encoding="utf-8", newline="\n")
        print(n, "ready", len(x), len(y))


def collect(out: Path) -> None:
    coin = json.loads((HERE / "order.json").read_text(encoding="utf-8"))["x_is_A"]
    rows = []
    for d in sorted(out.iterdir(), key=lambda p: int(p.name)):
        g = d / "grade.json"
        if not g.exists():
            continue
        v = json.loads(g.read_text(encoding="utf-8"))
        xa = coin[d.name]
        A, B = (v["X"], v["Y"]) if xa else (v["Y"], v["X"])
        rows.append({"item": int(d.name), "A": A, "B": B,
                     "B_minus_A": GRADES[B["grade"]] - GRADES[A["grade"]]})
    with open(HERE / "grades.jsonl", "w", encoding="utf-8", newline="\n") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    wins = sum(r["B_minus_A"] > 0 for r in rows)
    losses = sum(r["B_minus_A"] < 0 for r in rows)
    for arm in "AB":
        c = {k: sum(r[arm]["grade"] == k for r in rows) for k in GRADES}
        v = sum(bool(r[arm].get("verdict_correct")) for r in rows)
        print(f"arm {arm}: {c}  correct verdicts {v}/{len(rows)}")
    print(f"items {len(rows)}: B better on {wins}, A better on {losses}, tied {len(rows) - wins - losses}")


if __name__ == "__main__":
    if sys.argv[1] == "prep":
        prep(Path(sys.argv[2]), Path(sys.argv[3]), [int(n) for n in sys.argv[4:]])
    else:
        collect(Path(sys.argv[2]))
