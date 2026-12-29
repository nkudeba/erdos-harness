"""Write the proposers' briefs for the 15 train items (never their answers or idea notes).

    python make_briefs.py OUT_DIR      # OUT_DIR/<n>-A/brief.md and OUT_DIR/<n>-B/brief.md (+ tool-cards.md for B)
"""
import json
import random
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TRAIN = [1037, 1141, 1148, 1179, 152, 258, 259, 283, 387, 435, 619, 678, 884, 990, 997]

COMMON = """# A research problem

Decide the statement below: prove it, or disprove it. As far as you know it is open, so treat it as research. Spend real
effort: a good attempt takes many steps of thinking and computation.

## Statement

{statement}

## Rules

- Work only inside this folder. You may write and run Python here (standard library, plus numpy and sympy if installed).
- Do not use the web, a browser, or any search tool, and do not read any file outside this folder.
- Write `ANSWER.md` in this folder early, and keep it up to date. If you run out of time, what is in it counts.

## ANSWER.md format

```
VERDICT: true | false | unsure
KEY IDEA: 3-5 sentences: the idea that makes the proof work.
PROOF: the proof, or the most complete sketch you have, with every step you could not finish marked GAP.
STILL MISSING: what would be needed to finish.
```
"""

PROTOCOL = """
## Method: follow these four steps in order, and write each one into NOTES.md as you go

1. **Data.** Compute small cases. Find the extremal objects and the near-counterexamples: the cases any proof must handle.
   Measure the quantity a proof would need (a gap, a slack, a growth rate), not only yes or no.
2. **Barriers.** Name three natural approaches. For each, find the exact step where it fails, and show the failure on a
   concrete instance from step 1.
3. **Imports.** Read `tool-cards.md` in this folder (54 tools from many fields). For every tool that could plausibly apply,
   write one line: which object of the problem plays which object of the tool, and which hypothesis of the tool fails first.
   Pick the three that get past a barrier from step 2. For each, test its translation on small cases in Python: do the
   tool's hypotheses hold there, and how does the bound it gives compare with the true values?
4. **Proof.** Develop the best of the three into a proof. Audit it before writing VERDICT: check every cited theorem's
   hypotheses, check small cases against the claimed statement, and check the order of quantifiers.
"""


def main() -> int:
    out = Path(sys.argv[1])
    items = json.loads((ROOT / "benchmarks/timesplit/pool.json").read_text(encoding="utf-8"))["items"]
    by_n = {int(v["problem"]): v for v in (items.values() if isinstance(items, dict) else items)}
    for n in TRAIN:
        it = by_n[n]
        assert it["split"] == "train", n
        text = COMMON.format(statement=it["statement_en"].strip())
        for arm in "AB":
            d = out / f"{n}-{arm}"
            d.mkdir(parents=True, exist_ok=True)
            body = text if arm == "A" else text.replace("## Rules", PROTOCOL.strip() + "\n\n## Rules")
            (d / "brief.md").write_text(body, encoding="utf-8", newline="\n")
            if arm == "B":
                shutil.copy(HERE / "tool-cards.md", d / "tool-cards.md")
    order = TRAIN[:]
    random.Random(20261229).shuffle(order)
    coins = {n: random.Random(f"coin-{n}").random() < 0.5 for n in TRAIN}      # True: X is A
    (HERE / "order.json").write_text(json.dumps({"order": order, "x_is_A": coins}, indent=1) + "\n", encoding="utf-8")
    print("batches:", [order[i:i + 5] for i in range(0, 15, 5)])
    return 0


if __name__ == "__main__":
    sys.exit(main())
