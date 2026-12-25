#!/usr/bin/env python3
"""A law counts only if it predicts data it was not fitted to, and beats the dull explanations.

Why. A model shown a table will always find a formula for it. The engine measured #152's n^2 growth and dropped it, because
nothing said whether such a fit means anything (experiments/christmas-2026-12-25/judges/r1-ideas.md, mechanism 6). Here:

- the data is split first: a fitting range the proposer sees, and a held-out range beyond it that no brief or reply mentions;
- the score at a point is the number of BITS by which the law's error is smaller than that of the best null model (constant,
  power law, power law with a logarithm, polynomial, exponential, linear recurrence), fitted on the same range. The null is
  chosen per range with hindsight, in its own favour;
- a law is reported only if, on the held-out range, it saves at least `MIN_BITS` a point on average and wins at `MIN_WINS` of
  the points. Otherwise the answer is "no law beyond the null", which is a result too.

The search itself is `evolve.py`: this module writes the task, and the laws are programs `law(x)`.

    python laws.py init    <dir>        # <dir>/data.json: {"title", "what", "noise": 0, "points": [[x, y], ...], "fit": 0.6}
    python evolve.py brief <dir> ...    # propose and submit as for any evolve task
    python laws.py verdict <dir>

A reported law is EMPIRICAL. It is a target for a proof or an experiment, never a premise."""
from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

MIN_BITS, MIN_WINS, CAP = 2.0, 0.8, 20.0

SCORE = '''"""Bits saved against the best null model at each point (written by laws.py; frozen)."""
import math
Y = {y}
NULL = {null}
FLOOR = {floor}


def score(x, out):
    y, z, f = Y[repr(float(x))], float(out), FLOOR[repr(float(x))]
    if not math.isfinite(z):
        raise ValueError("not a finite number")
    return max(-{cap}, min({cap}, math.log2((abs(NULL[repr(float(x))] - y) + f) / (abs(z - y) + f))))
'''


def _solve(a: list[list[float]], b: list[float]) -> list[float] | None:
    """Least squares by normal equations with a small ridge."""
    n = len(a[0])
    m = [[sum(r[i] * r[j] for r in a) for j in range(n)] + [sum(r[i] * v for r, v in zip(a, b))] for i in range(n)]
    for i in range(n):
        m[i][i] *= 1 + 1e-12
    for i in range(n):
        p = max(range(i, n), key=lambda k: abs(m[k][i]))
        if abs(m[p][i]) < 1e-300:
            return None
        m[i], m[p] = m[p], m[i]
        for k in range(n):
            if k != i:
                f = m[k][i] / m[i][i]
                m[k] = [u - f * v for u, v in zip(m[k], m[i])]
    return [m[i][n] / m[i][i] for i in range(n)]


def nulls(fit: list[tuple[float, float]], xs: list[float]) -> dict[str, dict[float, float]]:
    """Every null model that can be fitted, as its predictions at `xs`. Each sees the fitting points only."""
    out: dict = {"constant": {x: sum(y for _, y in fit) / len(fit) for x in xs}}

    def linear(name: str, basis, link=lambda y: y, inverse=lambda v: v) -> None:
        try:
            w = _solve([basis(x) for x, _ in fit], [link(y) for _, y in fit])
            if w:
                out[name] = {x: inverse(sum(c * v for c, v in zip(w, basis(x)))) for x in xs}
        except (ValueError, OverflowError, ZeroDivisionError):
            pass
    for d in (1, 2, 3):
        if len(fit) > d + 1:
            linear(f"polynomial {d}", lambda x, d=d: [x ** k for k in range(d + 1)])
    sign = 1 if all(y > 0 for _, y in fit) else -1 if all(y < 0 for _, y in fit) else 0
    if sign:
        log, exp = (lambda y: math.log(sign * y)), (lambda v: sign * math.exp(v))
        linear("exponential", lambda x: [1.0, x], log, exp)
        if min(xs) > 0:
            linear("power", lambda x: [1.0, math.log(x)], log, exp)
        if min(xs) > 1 and len(fit) > 4:
            linear("power with log", lambda x: [1.0, math.log(x), math.log(math.log(x) + 1e-9)], log, exp)
    # A linear recurrence of order 2, only on equally spaced points that continue the fitting range.
    ord_x, step = sorted(xs), None
    gaps = {round(b - a, 9) for a, b in zip(ord_x, ord_x[1:])}
    if len(gaps) == 1 and len(fit) >= 7:
        ys = [y for _, y in sorted(fit)]
        w = _solve([[ys[i - 1], ys[i - 2], 1.0] for i in range(2, len(ys))], ys[2:])
        if w:
            run, pred = list(ys), {x: y for x, y in fit}
            pred.update({x: w[0] * ys[i - 1] + w[1] * ys[i - 2] + w[2] for i, x in enumerate(sorted(x for x, _ in fit)) if i >= 2})
            for x in ord_x[len(ys):]:
                run.append(w[0] * run[-1] + w[1] * run[-2] + w[2])
                pred[x] = run[-1]
            out["recurrence"] = pred
    return {k: v for k, v in out.items() if all(math.isfinite(p) for p in v.values())}


def init(d: Path) -> str:
    import evolve as E
    spec = json.loads((d / "data.json").read_text(encoding="utf-8"))
    pts = sorted((float(x), float(y)) for x, y in spec["points"])
    if len({x for x, _ in pts}) < len(pts):
        raise SystemExit("an input appears twice: average repeated measurements first")
    k = max(4, round(len(pts) * float(spec.get("fit", 0.6))))
    fit, held = pts[:k], pts[k:]
    if len(held) < 4:
        raise SystemExit(f"{len(held)} held-out points; at least 4 are needed")
    y, noise = dict(pts), float(spec.get("noise") or 0.0)
    # The floor keeps a lucky exact hit from outweighing everything: the noise, or a part in 10^9 for exact data.
    floor = {x: max(noise, 1e-9 * abs(v), 1e-12) for x, v in pts}
    table = nulls(fit, [x for x, _ in pts])
    loss = lambda m, xs: sum(math.log2(abs(table[m][x] - y[x]) + floor[x]) for x in xs)
    best = {part: min(table, key=lambda m: loss(m, xs)) for part, xs in (("fit", [x for x, _ in fit]), ("held", [x for x, _ in held]))}
    null = {x: table[best["fit" if i < k else "held"]][x] for i, (x, _) in enumerate(pts)}
    r = lambda t: {repr(a): b for a, b in t.items()}
    (d / "score.py").write_text(SCORE.format(y=r(y), null=r(null), floor=r(floor), cap=CAP), encoding="utf-8", newline="\n")
    rows = "\n".join(f"  {a:.12g}  {b:.12g}" for a, b in fit)
    task = {"title": spec["title"], "entry": "law", "output": "the predicted value, one number",
            "statement": f"""{spec['what']}

Find the LAW behind these measurements{f' (noise about {noise:g})' if noise else ' (exact values)'}:

  x  y
{rows}

`law(x)` must predict y. It is scored by the bits of error it saves against the best of the usual fits (power, exponential,
polynomial, recurrence) on this table, and then on inputs beyond it. A formula with many fitted constants will lose there.
Ask what mechanism would produce the numbers; constants should be ones the mechanism explains. If you believe there is nothing beyond a
smooth fit, say so in the mechanism line and submit that fit.""",
            "train": [x for x, _ in fit], "held": [x for x, _ in held], "seconds": 5, "islands": 2, "max_chars": 2500}
    (d / "task.json").write_text(json.dumps(task, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    (d / "nulls.json").write_text(json.dumps({"best": best, "tried": sorted(table)}, indent=1), encoding="utf-8")
    return E.init(d)


def judge(scores: dict | None) -> tuple[bool, float, float]:
    """(a law is reported, mean bits, share of held-out points won)."""
    v = list((scores or {}).values())
    if not v or any(x is None for x in v):
        return False, 0.0, 0.0
    mean, wins = sum(v) / len(v), sum(x > 0 for x in v) / len(v)
    return mean >= MIN_BITS and wins >= MIN_WINS, round(mean, 2), round(wins, 2)


def verdict(d: Path) -> dict:
    """The programs best on the fitting range, judged on the held-out range. With several arms each gets its own verdict."""
    import evolve as E
    got, best = E.reveal(d), json.loads((d / "nulls.json").read_text(encoding="utf-8"))["best"]
    out = {"submissions": got["submissions"], "earlier_reveals": got["earlier_reveals"], "null on the held-out range": best["held"], "arms": {}}
    for arm, a in got["arms"].items():
        law, bits, wins = judge(a["held_scores"])
        out["arms"][arm] = {"law": law, "bits": bits, "wins": wins, "winner": a["winner"], "mechanism": a["mechanism"], "why": a["held_why"],
                            "reads": "EMPIRICAL law: predicts beyond its data" if law else "no law beyond the null"}
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Laws that must predict held-out data")
    ap.add_argument("cmd", choices=["init", "verdict"])
    ap.add_argument("dir", type=Path)
    a = ap.parse_args(argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    print(init(a.dir) if a.cmd == "init" else json.dumps(verdict(a.dir), indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
