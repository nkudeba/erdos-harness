"""Write direct-attempt briefs for the big-problems run.

Usage: python mkbriefs.py targets.json OUTROOT

targets.json is a list of objects:
  {"id": "green-12", "title": "...", "statement": "...", "frontier": "...",
   "attempts": [{"lens": "name", "task": "what this attempt should aim at"}, ...]}

Each attempt gets OUTROOT/<id>-<k>/brief.md. The frontier is the public state of the problem, quoted from the sources the
triage read (statements of the known results, with their key lemmas), not a summary: rounds 2-4 showed that attempts
handed a summary re-prove the public results.
"""
import json
import sys
from pathlib import Path

RULES = """## Rules

- Work only inside this folder. You may write and run Python here (standard library, plus numpy, scipy, sympy, networkx
  and mpmath if installed). Compute early: small cases, the extremal examples, the quantity a proof would need.
- Do not use the web, a browser, or any search tool, and do not read any file outside this folder.
- Resources (the operator's machine was overloaded on 2026-12-30): do not start WSL or any Linux tool; run Python on
  Windows only; keep each computation under 10 minutes wall time and 2 GB of memory; one heavy computation at a time;
  use fixed seeds and save results to files, so an interruption loses nothing.
- Write `ANSWER.md` in this folder early, and keep it up to date. If you run out of time, what is in it counts.
- A false claim is worse than none: audit every step before you call it proved. Check each lemma on small cases by
  computer before you rely on it.
- Re-proving a known result listed above does not count. A barrier (a proof that some approach fails) is worth reporting
  but is not the goal.

## ANSWER.md format

```
VERDICT: true | false | partial | unsure
RESULT: the strongest statement you proved, stated precisely, and how it compares with what is known.
KEY IDEA: 3-5 sentences: the idea that makes the proof work.
PROOF: the complete proof, with every step you could not finish marked GAP.
COMPUTATION: what you computed, and what it showed (scripts are in this folder).
STILL MISSING: what would be needed to finish.
```
"""


def brief(t, a):
    return f"""# {t['title']}

## The problem

{t['statement'].strip()}

## What is known (the public frontier, December 2026)

{t['frontier'].strip()}

## Your task: {a['lens']}

{a['task'].strip()}

Decide the problem if you can, and prove your answer. If you cannot settle it, prove the strongest statement you can that
goes beyond everything listed above, and say exactly how it goes beyond.

{RULES}"""


def main():
    targets = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    root = Path(sys.argv[2])
    for t in targets:
        for k, a in enumerate(t["attempts"], 1):
            d = root / f"{t['id']}-{k}"
            d.mkdir(parents=True, exist_ok=True)
            (d / "brief.md").write_bytes(brief(t, a).encode("utf-8"))
            print(d, len(brief(t, a)))


if __name__ == "__main__":
    main()
