#!/usr/bin/env python3
"""Evolve PROGRAMS that must work at sizes they were never tuned on.

Why. By 2026-12-25 the research engine had written 1,389 claims and 5 were rated significance 2 or more. No idea had ever
been selected by anything but an LLM's opinion (experiments/christmas-2026-12-25/judges/r1-ideas.md). FunSearch-style
search gives a machine score, but evolving one object gives one record. Here the individual is a RULE, `build(n)`, scored
on training sizes and then on larger held-out sizes nobody proposing programs ever sees. A rule that holds up on them is
evidence for a theorem about a family, and it is the thing to prove next. It serves anything with a checker: a
construction, a dual certificate, an inductive invariant, a countermodel, a law that must predict data.

What keeps the score honest:
- `init` moves what a proposer must not see to a second directory, `<dir>-held`: the held-out sizes, `score.py`, and every
  record of scores. No brief, board or submit reply names it, a held-out size, or how many there are.
- The task and the scorer are frozen by hash. A changed one refuses to run.
- The candidate runs in its own process, in a sandbox that hides every file but its own, and only prints JSON. The scorer
  runs in another process and reads that text. On Windows the sandbox cannot hide files, so nothing is scored there: use WSL.
- `reveal` prints the held-out scores once, at the end, for the program that is best on TRAINING sizes. Picking the winner by
  held-out score would make them training sizes. A second reveal says that the held-out data were already used.
- Every submission is counted, rejected ones too, so "best of N" is reported with its N. The arms (separate searches to
  compare) are named in the task. Each sees only its own programs and the seeds.

What it does not do: `<dir>-held` is out of reach of a PROGRAM, not of a proposer with a shell who goes looking. Give a
proposer the brief's text, not this file. Training scores are shown, so training sizes wear out as N grows. k arms are k
chances of a lucky winner, and nothing here corrects for that.

The proposer is any agent. It asks `brief` for its two parents, writes one program, and calls `submit`:

    python evolve.py init   <dir>                     # after writing task.json, score.py and seeds/*.py there
    python evolve.py brief  <dir> --island 0
    python evolve.py submit <dir> --island 0 --file cand.py --mechanism "one line: the bet"
    python evolve.py board  <dir>
    python evolve.py reveal <dir>

task.json: {"title", "statement", "entry": "build", "output": "<what build(n) returns>", "train": [..], "held": [..],
"seconds": 20, "islands": 4, "max_chars": 6000, "target": <optional score that would matter>, "arms": ["evolve"],
"hide_train": false}. With `hide_train` the training sizes are moved away too, and a reply gives the total score only.
score.py defines `score(n, out)` -> a finite number (higher is better) or None when `out` is invalid, and may define
`aggregate({n: score})` (default: the mean; any invalid size makes the program invalid)."""
from __future__ import annotations

import argparse
import ast
import contextlib
import hashlib
import json
import os
import random
import secrets
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

MAX_OUTPUT = 40_000_000
NOT_ON_WINDOWS = """evolve does not score programs on Windows: the sandbox here does not stop a program from reading the held-out
answers. Run the same command in WSL (wsl -- python3 evolve.py ...). The brief promises numpy, sympy and networkx, so install
them for the Python there first."""

# The clock and the writer are bound before the candidate runs, so `time.time = lambda: 0` in a candidate changes neither.
RUNNER = '''import json, time
def _run(code, entry, sizes, mark, dumps=json.dumps, clock=time.perf_counter, show=print):
    ns = {{"__name__": "__main__"}}
    exec(compile(code, "candidate", "exec"), ns)
    for n in sizes:
        t = clock()
        try:
            out = dumps(ns[entry](n), default=list)
            line = '{{"n": %s, "s": %.3f, "out": %s}}' % (dumps(n), clock() - t, out)
        except Exception as e:
            line = dumps({{"n": n, "error": (type(e).__name__ + ": " + str(e))[:300]}})
        show(mark + line, flush=True)
_run({code!r}, {entry!r}, {sizes!r}, {mark!r})
'''

SCORER = '''import json, math, sys
ns = {"__name__": "score"}
exec(compile(open(sys.argv[1], encoding="utf-8").read(), "score.py", "exec"), ns)
rows = json.load(open(sys.argv[2], encoding="utf-8"))
out = {}
for r in rows:
    try:
        v = ns["score"](r["n"], r["out"])
        out[str(r["n"])] = float(v) if v is not None and math.isfinite(v) else None
    except Exception as e:
        out[str(r["n"])] = None
        print("scorer rejected n=%s: %s: %s" % (r["n"], type(e).__name__, str(e)[:200]), file=sys.stderr)
agg = None
if len(out) and None not in out.values():
    agg = float(ns["aggregate"]({int(k): v for k, v in out.items()})) if "aggregate" in ns else sum(out.values()) / len(out)
    agg = agg if math.isfinite(agg) else None
print("SCORES:" + json.dumps({"scores": out, "aggregate": agg}))
'''


def _sha(text: str) -> str:
    return hashlib.sha256(text.replace("\r\n", "\n").encode("utf-8")).hexdigest()[:16]


def _read(p: Path) -> str:
    return p.read_text(encoding="utf-8")


def _rows(p: Path) -> list[dict]:
    return [json.loads(x) for x in _read(p).splitlines() if x.strip()] if p.exists() else []


def _append(p: Path, row: dict) -> None:
    with p.open("ab", buffering=0) as f:                    # one write, so that a reader does not meet half a row
        f.write((json.dumps(row, ensure_ascii=False) + "\n").encode("utf-8"))


def _beside(d: Path) -> Path:
    d = d.resolve()
    return d.with_name(d.name + "-held")


def hidden(d: Path) -> Path:
    """The second directory. Tasks frozen before it existed (2026-12-25) keep everything in `d`."""
    return _beside(d) if _beside(d).exists() else d


@contextlib.contextmanager
def _locked(d: Path):
    """Islands submit at the same time, and an id is taken from the archive's length. The kernel frees a killed run's lock."""
    import fcntl                                            # not on Windows, where nothing is scored
    with (hidden(d) / "archive.lock").open("w") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        yield


def check_platform() -> None:
    """Refuse where a program could read the answers, before anything is written."""
    import jail
    if sys.platform == "win32":
        raise SystemExit(NOT_ON_WINDOWS)
    if jail.jail_status()["contained"] == "no":
        raise SystemExit(f"evolve cannot score programs here, because nothing contains them: {jail.jail_status()['error']}")


def load_task(d: Path) -> dict:
    t = json.loads(_read(d / "task.json"))
    if (hidden(d) / "sizes.json").exists():
        t.update(json.loads(_read(hidden(d) / "sizes.json")))
    for k in ("title", "statement", "train", "held"):
        if not t.get(k):
            raise SystemExit(f"task.json has no `{k}`")
    if set(t["train"]) & set(t["held"]):
        raise SystemExit("a size is both training and held-out")
    return {"entry": "build", "output": "", "seconds": 20, "islands": 4, "max_chars": 6000, "target": None, "arms": ["evolve"],
            "hide_train": False, **t}


def check_arm(task: dict, arm: str) -> None:
    if arm not in task["arms"]:
        raise SystemExit(f"no arm `{arm}` in task.json (it has {', '.join(task['arms'])}): arms are fixed before the search, "
                         "because each one is another chance of a lucky winner")


def check_frozen(d: Path) -> None:
    lock = hidden(d) / "frozen.json"
    if not lock.exists():
        raise SystemExit("not initialised: run `evolve.py init` first")
    for name, want in json.loads(_read(lock)).items():
        if _sha(_read((d if name == "task.json" else hidden(d)) / name)) != want:
            raise SystemExit(f"{name} changed after it was frozen; start a new task directory instead")


def program_key(code: str) -> str:
    """The program up to comments, docstrings and spacing."""
    tree = ast.parse(code)
    for node in ast.walk(tree):
        body = getattr(node, "body", None)
        if (isinstance(node, (ast.Module, ast.FunctionDef, ast.ClassDef)) and body and isinstance(body[0], ast.Expr)
                and isinstance(body[0].value, ast.Constant) and isinstance(body[0].value.value, str) and len(body) > 1):
            node.body = body[1:]
    return _sha(ast.dump(tree))


def static_reject(code: str, task: dict) -> str | None:
    import harness as H
    if len(code) > task["max_chars"]:
        return f"{len(code)} characters; the limit is {task['max_chars']}. A rule is short, a table is not."
    try:
        tree = ast.parse(code)
    except (SyntaxError, ValueError, RecursionError, MemoryError) as e:
        return f"syntax error: {type(e).__name__}: {e}"
    if not any(isinstance(n, ast.FunctionDef) and n.name == task["entry"] for n in tree.body):
        return f"no top-level function `{task['entry']}(n)`"
    bad = H.unsafe_python(code, allowed=H.EXPLORE_MODULES, extra=H.EXPLORE_FORBIDDEN) or H.unsafe_imports(code)
    return f"not allowed in the sandbox: {bad}" if bad else None


def table_warning(code: str) -> str | None:
    """Long literal data is a lookup table, not a rule. Held-out sizes expose it, but say so at once."""
    big = max((len(n.elts) if hasattr(n, "elts") else len(n.keys) for n in ast.walk(ast.parse(code))
               if isinstance(n, (ast.List, ast.Tuple, ast.Set, ast.Dict))), default=0)
    return f"a literal with {big} entries looks like a table; it will not survive the held-out sizes" if big > 40 else None


def run_candidate(code: str, task: dict, sizes: list) -> tuple[list[dict], str]:
    """Rows {"n", "s", "out"} or {"n", "error"} for the sizes reached, and the reason the run ended early, if it did."""
    check_platform()
    import harness as H
    mark = f"@@{secrets.token_hex(8)}:"
    with tempfile.TemporaryDirectory(prefix="evolve-") as td:
        f = Path(td) / "cand.py"
        f.write_text(RUNNER.format(code=code, entry=task["entry"], sizes=list(sizes), mark=mark), encoding="utf-8")
        note = ""
        try:
            p = subprocess.run(H.sandbox_argv(f), capture_output=True, timeout=float(task["seconds"]) * len(sizes) + 10, cwd=td,
                               stdin=subprocess.DEVNULL)
            text, err = p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")
            if p.returncode:
                note = (err.strip().splitlines() or [f"exit {p.returncode}"])[-1][:300]
        except subprocess.TimeoutExpired as e:
            text, note = (e.stdout or b"").decode("utf-8", "replace"), f"over {task['seconds']} s a size"
    if len(text) > MAX_OUTPUT:
        return [], "output too large"
    # The first row for each size counts: a program cannot print a second answer over it. A row of the wrong shape is forged.
    first: dict = {}
    for line in text.splitlines():
        if line.startswith(mark):
            try:
                r = json.loads(line[len(mark):])
            except (ValueError, RecursionError):
                continue
            if isinstance(r, dict) and r.get("n") in sizes and isinstance(r.get("s", 0), (int, float)):
                first.setdefault(r["n"], r)
    return [first[n] for n in sizes if n in first], note


def score_rows(d: Path, rows: list[dict]) -> tuple[dict, str]:
    """What the scorer says of the rows, and its messages. RuntimeError when the scorer itself fails."""
    with tempfile.TemporaryDirectory(prefix="evolve-score-") as td:
        data, runner = Path(td) / "rows.json", Path(td) / "run_score.py"
        data.write_text(json.dumps(rows), encoding="utf-8")
        runner.write_text(SCORER, encoding="utf-8")
        try:
            p = subprocess.run([sys.executable, "-I", str(runner), str((hidden(d) / "score.py").resolve()), str(data)],
                               capture_output=True, timeout=1800)
        except subprocess.TimeoutExpired:
            raise RuntimeError("over 1800 s")
    err = p.stderr.decode("utf-8", "replace").strip()
    line = next((x for x in p.stdout.decode("utf-8", "replace").splitlines() if x.startswith("SCORES:")), None)
    if line is None:
        raise RuntimeError(err[-600:])
    return json.loads(line[len("SCORES:"):]), err


def measure(d: Path, code: str, task: dict, part: str) -> dict:
    """One program on the "train" or the "held" sizes: {"scores", "aggregate"}, with `why` when it has no valid score. `error`
    is set when the SCORER failed, which says nothing about the program."""
    sizes, hide = task[part], part == "train" and task["hide_train"]
    at = lambda ns: "inputs you are not shown" if hide else f"n = {ns[:6]}"
    none = lambda why, **more: {"scores": {}, "aggregate": None, "why": why, **more}
    rows, note = run_candidate(code, task, sizes)
    good = {r["n"]: r for r in rows if "out" in r}
    miss = [n for n in sizes if n not in good]
    if miss:
        err = next((str(r["error"]) for r in rows if r["n"] == miss[0] and "error" in r), note)
        err = err.split(":")[0] if hide else err            # an exception's text can name the input
        return none(f"no output at {at(miss)}" + (f"; {err}" if err else ""))
    slow = [n for n, r in good.items() if not r.get("s", 0) <= task["seconds"]]
    if slow and part == "train":                            # the held-out sizes are larger: only the total limit holds there
        return none(f"over {task['seconds']} s at {at(slow)}")
    try:
        got, err = score_rows(d, list(good.values()))
    except RuntimeError as e:
        return none("the scorer failed; tell whoever set the task", error=str(e))
    bad = [n for n in sizes if got["scores"].get(str(n)) is None]
    if bad:
        return {**got, "aggregate": None, "why": f"invalid output at {at(bad)}" + (
            "" if hide else ": " + (err.splitlines() or ["the scorer returned None"])[0][:200])}
    return got if got["aggregate"] is not None else {**got, "why": "the total score is not a finite number"}


def score_held(d: Path, task: dict, r: dict) -> dict:
    """Score an archived program on the held-out sizes and file it. When the scorer fails, no row is filed: the program is then
    "not scored", and `reveal` tries again."""
    got = measure(d, _read(d / "programs" / f"{r['id']}.py"), task, "held")
    if "error" not in got:
        with _locked(d):
            _append(hidden(d) / "held.jsonl", {"id": r["id"], **got})
    return got


def archive(d: Path) -> list[dict]:
    return _rows(hidden(d) / "archive.jsonl")


def _best(rows: list[dict]) -> list[dict]:
    return sorted((r for r in rows if r.get("aggregate") is not None), key=lambda r: -r["aggregate"])


def submit(d: Path, code: str, island: int, mechanism: str = "", parents: list | None = None, arm: str = "evolve") -> dict:
    """Score one program on the training sizes, and on the held-out ones into a separate file. The reply never carries a
    held-out number, nor whether there was one."""
    check_platform()
    check_frozen(d)
    task = load_task(d)
    if (arm, island) != ("seed", -1):
        check_arm(task, arm)
    rec = {"id": None, "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "island": island, "arm": arm,
           "mechanism": " ".join(mechanism.split())[:400], "parents": parents or [], "chars": len(code), "scores": {}, "aggregate": None}

    def twin() -> str | None:
        # Within the arm only: another arm that finds the same program has found it too. A scorer's failure is no verdict.
        t = next((r for r in archive(d) if r["arm"] == arm and r.get("key") == rec["key"] and "error" not in r), None)
        return f"the same program as {t['id']}" if t else None
    why = static_reject(code, task)
    if why is None:
        try:
            rec["key"], warn = program_key(code), table_warning(code)
            why = twin()
        except (RecursionError, MemoryError) as e:
            why = f"too deeply nested: {type(e).__name__}"
    if why is None:
        rec.update(measure(d, code, task, "train"))
        why = rec.get("why")
        if warn:
            rec["warning"] = warn
    with _locked(d):
        if why is None:
            why = twin()                                    # the same program may have arrived while this one ran
            if why:
                rec.update({"scores": {}, "aggregate": None})
            same = next((r for r in archive(d) if r["arm"] in (arm, "seed") and r.get("aggregate") is not None
                         and r["scores"] == rec["scores"]), None)
            if same:
                rec["behaves_like"] = same["id"]
        if why:
            rec["why"] = why
        rec["id"] = f"p{len(archive(d)) + 1}"
        (d / "programs").mkdir(exist_ok=True)
        (d / "programs" / f"{rec['id']}.py").write_text(code, encoding="utf-8", newline="\n")
        _append(hidden(d) / "archive.jsonl", rec)
    if rec["aggregate"] is not None:
        score_held(d, task, rec)
    top = _best([r for r in archive(d) if r["arm"] in (arm, "seed")])
    secret = ("key", "error", "scores") if task["hide_train"] else ("key", "error")
    return {**{k: v for k, v in rec.items() if k not in secret}, "rank": next((i for i, r in enumerate(top, 1) if r["id"] == rec["id"]), None),
            "of": len(top), "best": top[0]["aggregate"] if top else None}


def island_rows(d: Path, island: int, arm: str = "evolve") -> list[dict]:
    """An island's own programs in one arm, plus the seeds, plus what migrated to it."""
    moved = {m["id"] for m in _rows(hidden(d) / "migrations.jsonl") if m["to"] == island}
    return [r for r in archive(d) if r["arm"] == "seed" or (r["arm"] == arm and (r["island"] == island or r["id"] in moved))]


def pick_parents(rows: list[dict], rng: random.Random, k: int = 2) -> list[dict]:
    """The island's best program, and another drawn by rank, never two that behave the same."""
    top: list[dict] = []
    for r in _best(rows):
        if all(r["scores"] != t["scores"] for t in top):
            top.append(r)
    if not top:
        return []
    rest = top[1:12]
    out = [top[0]]
    while rest and len(out) < k:
        w = [0.7 ** i for i in range(len(rest))]
        c = rng.choices(rest, w)[0]
        rest.remove(c)
        out.append(c)
    return out


def _table(r: dict) -> str:
    return "  ".join(f"{n}: {v:.4g}" for n, v in r["scores"].items())


def brief(d: Path, island: int, arm: str = "evolve", rng: random.Random | None = None) -> str:
    check_frozen(d)
    task = load_task(d)
    check_arm(task, arm)
    hide = task["hide_train"]
    where = ("at some values of n you are not shown (higher is better), then at others further out" if hide else
             f"at n = {task['train']} (higher is better), then at some LARGER sizes you are not shown")
    head = f"""TASK: {task['title']}

{task['statement']}

Write ONE Python file defining `{task['entry']}(n)`, which returns {task['output'] or 'the object for size n'}.
It is scored {where}.
Only a rule that works for every n is worth anything, so: no table of answers, no special case for a listed size, at most
{task['max_chars']} characters and {task['seconds']} s a size. Allowed imports: the standard maths modules, numpy, sympy, networkx. No files, no network."""
    if arm == "oneshot":
        return head + "\n\nState in one line the mechanism you are betting on, then write the program."
    rows = island_rows(d, island, arm)
    ps = pick_parents(rows, rng or random.Random())
    parts = [head]
    for r in ps:
        scores = "" if hide else f"scores by n: {_table(r)}\n"
        parts.append(f"--- PROGRAM {r['id']}  training score {r['aggregate']:.6g}\n{scores}"
                     f"its bet: {r.get('mechanism') or 'not stated'}\n```python\n{_read(d / 'programs' / (r['id'] + '.py')).strip()}\n```")
    if ps and not hide:
        s = ps[0]["scores"]
        worst = min(s, key=lambda n: s[n])
        parts.append(f"{ps[0]['id']} does worst at n = {worst}.")
    fails = [r for r in rows if r.get("why") or (ps and r.get("aggregate") is not None and r["aggregate"] < ps[0]["aggregate"])][-8:]
    if fails:
        parts.append("BETS ALREADY TRIED HERE (do not repeat one unchanged):\n" + "\n".join(
            f"- {r['id']}: {r.get('mechanism') or '?'} -> {r['why'][:160] if r.get('why') else format(r['aggregate'], '.5g')}" for r in fails))
    parts.append("Write one program that keeps what works and removes the failure, or takes a different mechanism altogether.\n"
                 "First state in one line the mechanism you are betting on and why it should hold for ALL n, not only these.")
    return "\n\n".join(parts)


def migrate(d: Path, arm: str = "evolve") -> dict | None:
    """The weakest island receives the best program of the strongest one, within an arm."""
    task = load_task(d)
    check_arm(task, arm)
    best = {i: (_best(island_rows(d, i, arm)) or [None])[0] for i in range(task["islands"])}
    live = {i: r for i, r in best.items() if r}
    if len(live) < 2:
        return None
    hi, lo = max(live, key=lambda i: live[i]["aggregate"]), min(live, key=lambda i: live[i]["aggregate"])
    if hi == lo or live[hi]["aggregate"] <= live[lo]["aggregate"]:
        return None
    m = {"id": live[hi]["id"], "from": hi, "to": lo, "at": len(archive(d))}
    _append(hidden(d) / "migrations.jsonl", m)
    return m


def board(d: Path, arm: str | None = None) -> str:
    """The best programs so far: of one arm and the seeds, or of all arms (for whoever runs the search)."""
    rows = [r for r in archive(d) if arm is None or r["arm"] in (arm, "seed")]
    top = _best(rows)
    out = [f"{len(rows)} submissions, {len(top)} valid, {len({r['island'] for r in rows if r['island'] >= 0})} islands active"]
    out += [f"{r['id']:>5} i{r['island']} {r['arm']:<8} {r['aggregate']:.6g}  {r.get('mechanism', '')[:110]}" for r in top[:15]]
    return "\n".join(out)


def reveal(d: Path) -> dict:
    """The held-out scores of the program each arm would have been judged on: its best on TRAINING sizes. A valid program whose
    held-out run never finished (its submit was killed) is scored first, so a lost row is not read as a failure."""
    check_frozen(d)
    task, rows, held = load_task(d), archive(d), {r["id"]: r for r in _rows(hidden(d) / "held.jsonl")}
    for r in rows:
        if r["aggregate"] is not None and r["id"] not in held:
            held[r["id"]] = score_held(d, task, r)
    out = {"submissions": len(rows), "arms": {}}
    for arm in sorted({r["arm"] for r in rows}):
        mine = _best([r for r in rows if r["arm"] == arm])
        if mine:
            w = mine[0]
            h = held[w["id"]]
            out["arms"][arm] = {"n": sum(r["arm"] == arm for r in rows), "valid": len(mine), "winner": w["id"], "train": w["aggregate"],
                                "held": h["aggregate"], "held_scores": h["scores"], "mechanism": w.get("mechanism"),
                                "held_why": f"not scored, the scorer failed: {h['error']}" if "error" in h else h.get("why")}
    done = hidden(d) / "reveals.jsonl"
    _append(done, {"at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "after": len(rows)})
    out["earlier_reveals"] = len(_rows(done)) - 1
    out["held_out_data"] = f"already used: {out['earlier_reveals']} earlier reveal(s)" if out["earlier_reveals"] else "not seen before"
    return out


def init(d: Path, secret: tuple = ("score.py",)) -> str:
    """Move the held-out sizes and the files named in `secret` to the second directory, freeze the task, and score the seeds."""
    if (hidden(d) / "frozen.json").exists():
        raise SystemExit(f"already frozen: {hidden(d)}")
    task, seeds, h = load_task(d), sorted((d / "seeds").glob("*.py")), _beside(d)
    if seeds:
        check_platform()
    for name in secret:
        if not (d / name).exists():
            raise SystemExit(f"{d} has no {name}")
    sizes = {k: task[k] for k in (("train", "held") if task["hide_train"] else ("held",))}
    public = {k: v for k, v in json.loads(_read(d / "task.json")).items() if k not in sizes}
    h.mkdir(exist_ok=True)
    (h / "sizes.json").write_text(json.dumps(sizes), encoding="utf-8")
    (d / "task.json").write_text(json.dumps(public, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    for name in secret:
        (d / name).replace(h / name)
    (h / "frozen.json").write_text(json.dumps({"task.json": _sha(_read(d / "task.json")), "sizes.json": _sha(_read(h / "sizes.json")),
                                               "score.py": _sha(_read(h / "score.py"))}, indent=1), encoding="utf-8")
    lines = [f"frozen. Proposers get the brief's text; {h} is not for them"]
    for f in seeds:
        r = submit(d, _read(f), -1, mechanism=f"seed: {f.stem}", arm="seed")
        lines.append(f"seed {f.stem}: {r['aggregate'] if r['aggregate'] is not None else r.get('why')}")
    return "\n".join(lines)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Evolve programs scored on held-out sizes")
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("init", "brief", "submit", "board", "migrate", "reveal"):
        p = sub.add_parser(name)
        p.add_argument("dir", type=Path)
        if name in ("brief", "submit"):
            p.add_argument("--island", type=int, default=0)
        if name in ("brief", "submit", "migrate", "board"):
            p.add_argument("--arm", default=None if name == "board" else "evolve")
        if name == "submit":
            p.add_argument("--file", type=Path, required=True)
            p.add_argument("--mechanism", default="")
            p.add_argument("--parents", default="")
    a = ap.parse_args(argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    if a.cmd == "init":
        print(init(a.dir))
    elif a.cmd == "brief":
        print(brief(a.dir, a.island, a.arm))
    elif a.cmd == "submit":
        r = submit(a.dir, _read(a.file), a.island, a.mechanism, [x for x in a.parents.split(",") if x], a.arm)
        print(json.dumps(r, ensure_ascii=False))
    elif a.cmd == "board":
        print(board(a.dir, a.arm))
    elif a.cmd == "migrate":
        print(json.dumps(migrate(a.dir, a.arm)))
    else:
        print(json.dumps(reveal(a.dir), indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
