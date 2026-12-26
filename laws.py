#!/usr/bin/env python3
"""A law counts only if it predicts data it was not fitted to, and beats the dull explanations.

Why. A model shown a table will always find a formula for it. The engine measured #152's n^2 growth and dropped it, because
nothing said whether such a fit means anything (experiments/christmas-2026-12-25/judges/r1-ideas.md, mechanism 6). Here:

- the data is split three ways, in the order of x: a table the proposer sees, a next part that only scores what is submitted
  (it chooses the winner), and a last part that gives the verdict. The proposer is told neither the inputs nor the number of
  points of the last two. The winner must not be chosen on the table: whoever memorises it wins there, and one such
  submission hid a true law in 99% of trials (judges/r2-modules.md);
- the score at a point is the number of BITS by which the law's error is smaller than that of the best null model, fitted on
  the table: 2 bits = an error 4 times smaller. The nulls are the constant, the last value, a line, polynomials to degree 6,
  a + b log x, a + b x^c, power laws with and without a logarithm, exponential, linear recurrence, and a line plus one cycle;
  power and exponential are fitted in logs and on y; for integer data each null is also tried rounded. The best is chosen for
  each part with hindsight, in the null's own favour;
- a LAW is reported only if, on the last part, it saves at least `MIN_BITS` a point on average and wins at `MIN_WINS` of the
  points that are not ties. Otherwise the answer is "no law beyond the null", which is a result too;
- the bar measures the size of an effect, not the evidence for it: a null has to be off by about 6 times the noise to lose 2
  bits. So when `noise` is given there is a second outcome, "beats the nulls, small effect": the law fits the last part to
  within the noise, and the likelihood ratio against every null is above 2^`MIN_EVIDENCE`. It is a reason to measure more.

What a report does not mean. The null list is short: a smooth curve outside it is reported as a law when a better smooth fit is
submitted. With 16 generic fits in one arm that was 6 to 7% of random smooth curves without noise, and at most 4% of noisy ones
and random walks (200 trials each). `noise` is taken as the standard deviation of independent Gaussian errors, the same at every
point; a random walk breaks that, and gave a false second outcome in up to 4%. Each arm is one more chance, and so is each
verdict after the first.
What "no law" does not mean. A true law that a usual fit imitates is missed: data that has levelled off (the last value), a small
effect, small integers that a rounded smooth fit hits (some partition counts), or fewer than 4 points that are not ties.

The search itself is `evolve.py`: this module writes the task, and the laws are programs `law(x)`.

    python laws.py init    <dir>        # <dir>/data.json: {"title", "what", "noise": 0, "points": [[x, y], ...], "fit": 0.6,
                                        # "arms": ["evolve"]}; `fit` is the share of the points in the table
    python evolve.py brief <dir> ...    # propose and submit as for any evolve task
    python laws.py verdict <dir>

A reported law is EMPIRICAL. It is a target for a proof or an experiment, never a premise."""
from __future__ import annotations

import argparse
import json
import math
import sys
from operator import mul
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

MIN_BITS, MIN_WINS, CAP = 2.0, 0.8, 20.0
TIE = 0.05                # bits; on integer data a law and a rounded null often both hit
MIN_POINTS = 4            # points that must decide a verdict
MIN_EVIDENCE = 20.0       # bits: a likelihood ratio of a million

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
    n, cols = len(a[0]), [*zip(*a), b]
    m = [[sum(map(mul, cols[i], c)) for c in cols] for i in range(n)]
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
    ys = [y for _, y in sorted(fit)]
    out: dict = {"constant": {x: sum(ys) / len(ys) for x in xs}, "last value": {x: ys[-1] for x in xs}}

    def unit(f):
        """f moved and scaled to [-1, 1] over the fitting points. On raw years 1, x, x^2, x^3 look alike to the solver, and
        the cubic null lost to the same cubic."""
        v = [f(x) for x, _ in fit]
        mid, half = (max(v) + min(v)) / 2, (max(v) - min(v)) / 2 or 1.0
        return lambda x: (f(x) - mid) / half

    def solve(basis, link=lambda y: y) -> tuple:
        """(squared error on the fitting points, the fitted curve), or (inf, None)."""
        try:
            rows, v = [basis(x) for x, _ in fit], [link(y) for _, y in fit]
            w = _solve(rows, v)
        except (ValueError, OverflowError, ZeroDivisionError):
            w = None
        if w is None:
            return math.inf, None
        return sum((sum(map(mul, w, r)) - b) ** 2 for r, b in zip(rows, v)), lambda x: sum(map(mul, w, basis(x)))

    def linear(name: str, basis, link=lambda y: y, inverse=lambda v: v) -> None:
        f = solve(basis, link)[1]
        try:
            if f:
                out[name] = {x: inverse(f(x)) for x in xs}
        except (ValueError, OverflowError, ZeroDivisionError):
            pass

    def searched(name: str, family, grid: list[float]) -> None:
        """The member of a family of bases that fits best: the best on a grid, then ever smaller steps around it."""
        loss = lambda c: (solve(family(c))[0], c)
        best, step = min(map(loss, grid)), grid[1] - grid[0]
        while step > 1e-10:
            step /= 2
            best = min(best, loss(best[1] - step), loss(best[1] + step))
        linear(name, family(best[1]))
    u, k = unit(lambda x: x), len(fit)
    for d in range(1, 7):
        if k > d + 1:
            linear(f"polynomial {d}", lambda x, d=d: [u(x) ** i for i in range(d + 1)])
    sign = 1 if min(ys) > 0 else -1 if max(ys) < 0 else 0
    log, exp = (lambda y: math.log(sign * y)), (lambda v: sign * math.exp(v))
    if sign:
        linear("exponential", lambda x: [1.0, u(x)], log, exp)
    # Fits in logs weigh small y most. Least squares on y itself is another fit of the same curve, and often a better one.
    rates = [i / 10 for i in range(-60, 61)]
    if k > 4:
        searched("exponential, on y", lambda c: lambda x: [math.exp(c * u(x))], rates)
    if min(xs) > 0:
        ln = unit(math.log)
        linear("log", lambda x: [1.0, ln(x)])
        if sign:
            linear("power", lambda x: [1.0, ln(x)], log, exp)
            if min(xs) > 1 and k > 4:
                lnln = unit(lambda x: math.log(math.log(x)))
                linear("power with log", lambda x: [1.0, ln(x), lnln(x)], log, exp)
        if k > 4:
            searched("power, on y", lambda c: lambda x: [math.exp(c * ln(x))], rates)

            def offset_power(c):
                p = unit(lambda x: math.expm1(c * math.log(x)) / c if c else math.log(x))       # x^c, without its jump at c = 0
                return lambda x: [1.0, p(x)]
            searched("power with offset", offset_power, [i / 10 for i in range(-20, 31)])
    if k > 7:
        # From a quarter of a cycle over the table to one cycle in two points, at most 60 (a scan of 600 fits).
        searched("line and one cycle", lambda c: lambda x: [1.0, u(x), math.sin(math.pi * c * u(x)), math.cos(math.pi * c * u(x))],
                 [i / 10 for i in range(3, min(5 * k, 600) + 1)])
    # A linear recurrence of order 2, only on equally spaced points that continue the fitting range.
    ord_x, step = sorted(xs), None
    gaps = {round(b - a, 9) for a, b in zip(ord_x, ord_x[1:])}
    if len(gaps) == 1 and k >= 7:
        w = _solve([[ys[i - 1], ys[i - 2], 1.0] for i in range(2, len(ys))], ys[2:])
        if w:
            run, pred = list(ys), {x: y for x, y in fit}
            pred.update({x: w[0] * ys[i - 1] + w[1] * ys[i - 2] + w[2] for i, x in enumerate(sorted(x for x, _ in fit)) if i >= 2})
            for x in ord_x[len(ys):]:
                run.append(w[0] * run[-1] + w[1] * run[-2] + w[2])
                pred[x] = run[-1]
            out["recurrence"] = pred
    out = {name: v for name, v in out.items() if all(math.isfinite(p) for p in v.values())}
    if all(y == round(y) for y in ys):                      # else rounding a null beats it: 20 bits for each exact hit
        out.update({f"{name}, rounded": {x: float(round(p)) for x, p in v.items()} for name, v in list(out.items())})
    return out


def init(d: Path) -> str:
    import evolve as E
    if (E.hidden(d) / "frozen.json").exists():
        raise SystemExit(f"already frozen: {E.hidden(d)}")
    spec = json.loads((d / "data.json").read_text(encoding="utf-8"))
    pts = sorted((float(x), float(y)) for x, y in spec["points"])
    if len({x for x, _ in pts}) < len(pts):
        raise SystemExit("an input appears twice: average repeated measurements first")
    k = max(4, round(len(pts) * float(spec.get("fit", 0.6))))
    m = k + (len(pts) - k) // 2                             # pts[:k] the table, pts[k:m] chooses, pts[m:] gives the verdict
    if len(pts) - m < MIN_POINTS:
        raise SystemExit(f"{len(pts)} points leave {len(pts) - m} held out after a table of {k} and as many to choose the winner; "
                         f"at least {MIN_POINTS} are needed")
    y, noise = dict(pts), float(spec.get("noise") or 0.0)
    # The floor keeps a lucky exact hit from outweighing everything: the noise, or a part in 10^9 for exact data.
    floor = {x: max(noise, 1e-9 * abs(v), 1e-12) for x, v in pts}
    xs = [x for x, _ in pts]
    table = nulls(pts[:k], xs)
    loss = lambda name, part: sum(math.log2(abs(table[name][x] - y[x]) + floor[x]) for x in part)
    best = {part: min(table, key=lambda name: loss(name, v)) for part, v in (("train", xs[k:m]), ("held", xs[m:]))}
    null = {x: table[best["train" if i < m else "held"]][x] for i, x in enumerate(xs)}
    r = lambda t: {repr(a): b for a, b in t.items()}
    (d / "score.py").write_text(SCORE.format(y=r(y), null=r(null), floor=r(floor), cap=CAP), encoding="utf-8", newline="\n")
    rows = "\n".join(f"  {a:.12g}  {b:.12g}" for a, b in pts[:k])
    task = {"title": spec["title"], "entry": "law", "output": "the predicted value, one number",
            "statement": f"""{spec['what']}

Find the LAW behind these measurements{f' (noise about {noise:g})' if noise else ' (exact values)'}:

  x  y
{rows}

`law(x)` must predict y at inputs beyond this table. It is scored by the bits of error it saves (2 bits = an error 4 times
smaller) against the best of the usual fits to the table: power, exponential, logarithm, polynomial, recurrence, a line plus one
cycle, the last value. A formula with many fitted constants will lose there.
Ask what mechanism would produce the numbers; constants should be ones the mechanism explains. If you believe there is nothing beyond a
smooth fit, say so in the mechanism line and submit that fit.""",
            "train": xs[k:m], "held": xs[m:], "hide_train": True, "arms": spec.get("arms") or ["evolve"],
            "seconds": 5, "islands": 2, "max_chars": 2500}
    (d / "task.json").write_text(json.dumps(task, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    # For the second outcome: the smallest chi-square any null reaches, and what turns a score back into the law's own error.
    chi2 = min(sum(((v[x] - y[x]) / floor[x]) ** 2 for x in xs[m:]) for v in table.values())
    (d / "nulls.json").write_text(json.dumps({"best": best, "tried": sorted(table), "noise": noise, "chi2": chi2,
                                              "error": {repr(x): abs(null[x] - y[x]) / floor[x] for x in xs[m:]}}, indent=1), encoding="utf-8")
    return E.init(d, ("score.py", "data.json", "nulls.json"))


def judge(scores: dict | None) -> tuple[bool, float, float]:
    """(a law is reported, mean bits, share of the held-out points won among those that are not ties)."""
    v = list((scores or {}).values())
    if not v or any(x is None for x in v):
        return False, 0.0, 0.0
    decided = [x for x in v if abs(x) > TIE]
    mean, wins = sum(v) / len(v), sum(x > 0 for x in decided) / max(1, len(decided))
    return mean >= MIN_BITS and wins >= MIN_WINS and len(decided) >= MIN_POINTS, round(mean, 2), round(wins, 2)


def evidence(nul: dict, scores: dict | None) -> dict | None:
    """With a given noise: the bits of Gaussian evidence for the law over the null nearest to the held-out data, the law's own
    chi-square there, and whether both pass. A score is log2((null error + noise) / (law error + noise)), so it gives the law's
    error back."""
    if not nul.get("noise") or not scores or None in scores.values():
        return None
    chi2, n = sum(((nul["error"][x] + 1) / 2 ** b - 1) ** 2 for x, b in scores.items()), len(scores)
    bits = (nul["chi2"] - chi2) / 2 / math.log(2)
    return {"bits": round(bits, 1), "chi2": round(chi2, 1), "points": n, "null_chi2": round(nul["chi2"], 1),
            "passes": bits >= MIN_EVIDENCE and chi2 <= n + 3 * math.sqrt(2 * n)}          # its mean and 3 standard deviations


def verdict(d: Path) -> dict:
    """Each arm's best program on the choosing part, judged on the last part. `law` is None when there is nothing to judge."""
    import evolve as E
    got, nul = E.reveal(d), json.loads((E.hidden(d) / "nulls.json").read_text(encoding="utf-8"))
    out = {"submissions": got["submissions"], "earlier_reveals": got["earlier_reveals"], "held_out_data": got["held_out_data"],
           "null on the held-out range": nul["best"]["held"], "arms": {}}
    for arm, a in got["arms"].items():
        law, bits, wins = judge(a["held_scores"])
        ev = evidence(nul, a["held_scores"])
        if not a["held_scores"]:
            law, reads = None, f"not scored: {a['held_why']}"
        elif law:
            reads = "EMPIRICAL law: predicts beyond its data"
        elif ev and ev["passes"]:
            reads = f"beats the nulls, small effect: {ev['bits']:g} bits of evidence, but under the bar for a law"
        else:
            reads = "no law beyond the null"
        if got["earlier_reveals"]:
            reads += f". The held-out data were already used ({got['earlier_reveals']} earlier reveal(s))"
        out["arms"][arm] = {"law": law, "bits": bits, "wins": wins, "evidence": ev, "winner": a["winner"], "mechanism": a["mechanism"],
                            "why": a["held_why"], "reads": reads}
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
