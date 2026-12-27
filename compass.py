#!/usr/bin/env python3
"""Is this idea getting warmer, and is it new? A machine's answer, not a judge's.

Why. Lean and the referees say "wrong". Nothing said "closer". Every choice between ideas was an LLM's opinion, and of 1,389
claims the engine wrote, 5 were rated significant (experiments/christmas-2026-12-25/judges/r1-ideas.md). Here an idea must
come with a RECIPE, a short program that turns one hard instance of the problem into a certificate. A frozen RULER checks
the certificate. Then two questions have numbers:

- warmer: what share of the instances that no known method settles does the recipe settle, and does that hold as they grow?
- new: does it settle instances that nothing before it settled? The same idea in other words gains nothing.

The ruler (`ruler.py`, written once and frozen):
    instances(size, seed, k) -> a list of k JSON instances of that size, the hard ones
    check(x, out)            -> 0..1; 1 when `out` settles instance x. Exact, and 0 for anything malformed.
    decoys(size, seed, k)    -> optional: inputs like the instances for which NO certificate exists
`known`: the methods in the literature as recipes, weakest first, each `solve(x) -> certificate or None`.

No recipe is left empty-handed. A `solve` that yields keeps the last certificate it handed in before its time ran out, and an idea
built on others falls back on their answers where it has none (`with_parents`). A fallback adds nothing to what the idea itself
settled.

The ruler is tested before it is trusted (`gate`). It must refuse garbage, corrupted certificates and decoys, and rank the
known methods in the order the literature does. A ruler that cannot rank what is known says nothing about what is not.

What a reading is not. It is measured on finitely many instances: a recipe that settles all of them is a conjecture with
evidence, and the proof is still to do. A line can cover almost everything and never close (4/n = 1/x + 1/y + 1/z has been
like that since 1948), so `leftover` says what is left at each size. Many statements have no instances to measure on; then
there is no ruler, and the engine works as it did before.

Held-out instances are larger, drawn after the ruler is frozen, and kept in `<dir>-held`. Proposers see readings on the
training instances only.

    python compass.py gate <dir>          # <dir> holds task.json, ruler.py and known/NN-name.py
    python compass.py brief <dir>
    python compass.py submit <dir> --file idea.py --mechanism "one line"
    python compass.py stress <dir>        # fresh instances, to break what looks finished
    python compass.py board <dir>
    python compass.py reveal <dir>        # the held-out readings, at the end
"""
from __future__ import annotations

import argparse
import contextlib
import importlib.util
import json
import math
import os
import random
import re
import secrets
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import evolve                                                                               # noqa: E402

DEFAULTS = {"seconds": 2.0, "k": 24, "max_chars": 6000, "output": ""}
EPS = 1e-9
STEP = 0.01              # a gain on one instance smaller than this (on the ruler's 0..1 scale) is not counted: it could be farmed
MIN_NEW = 3              # a ruler must leave at least this much unsettled. An idea's own cut-off is `need`, which follows the sample
ROOM = 0.95              # the best known method must leave at least 1 - ROOM of the held-out instances
MALFORMED = [None, "", "x", {}, True, [None], {"a": 1}, float("nan"), [float("nan")] * 3, float("inf"), [float("inf")] * 2]
PLAIN = [0, 1, -1, [], [0], [1, 1, 1], 0.5, [0.5, 0.5], 1e308, 10 ** 30]

RUNNER = '''import json, signal, sys, time
def _run(code, entry, args, seconds, mark):
    out, dumps, clock, timer, prof = sys.stdout, json.dumps, time.process_time, signal.setitimer, signal.ITIMER_PROF
    class Late(BaseException):
        pass
    def late(*_):
        raise Late()
    class Sink:
        def write(self, s):
            return len(s)
        def flush(self):
            pass
    def emit(line):
        out.write("\\n" + mark + line + "\\n")
        out.flush()
    signal.signal(signal.SIGPROF, late)
    sys.stdout = sys.stderr = Sink()
    ns = {{"__name__": "__main__"}}
    t = clock()
    try:
        timer(prof, 2 * seconds)
        exec(compile(code, "candidate", "exec"), ns)
        timer(prof, 0)
        if clock() - t > 2 * seconds:
            raise Late()
    except BaseException as e:
        timer(prof, 0)
        why = "too slow" if isinstance(e, Late) else "while loading, " + type(e).__name__
        for i in range(len(args)):
            emit(dumps({{"i": i, "error": why}}))
        return
    # a `solve` that yields hands in one answer after another; the last one in time counts, whatever happens after it
    steps = entry == "solve" and getattr(getattr(ns.get(entry), "__code__", None), "co_flags", 0) & 32
    for i, a in enumerate(args):
        t, body, text = clock(), None, None
        try:
            timer(prof, seconds)
            job, more = ns[entry](*a), True
            while more:
                v, more = job, False
                if steps:
                    try:
                        v, more = next(job), True
                    except StopIteration as e:
                        v = e.value
                new = None if steps and v is None else dumps(v, default=list, allow_nan=False)
                if clock() - t > seconds * 1.05 + 0.02:
                    raise Late()
                body = new or body
            timer(prof, 0)
        except Late:
            timer(prof, 0)
            text = "too slow"
        except BaseException as e:
            timer(prof, 0)
            try:
                text = type(e).__name__ + ": " + str(e)[:200]
            except BaseException:
                text = type(e).__name__
        if body is None and text is not None:
            line = dumps({{"i": i, "error": text}})
        else:
            line = '{{"i": %d, "s": %.4f, "after": %s, "out": %s}}' % (i, clock() - t, dumps(text), body or "null")
        emit(line)
_run({code!r}, {entry!r}, json.loads({args!r}), {seconds!r}, {mark!r})
'''


def plain(s, n: int = 160) -> str:
    """One line of printable text: what a program or a model wrote never adds a line to a board or breaks a UTF-8 write."""
    s = " ".join(str(s).split())
    return s.encode("ascii", "backslashreplace").decode("ascii")[:n]


def _drain(stream, cap: int, box: list, over) -> None:
    got = 0
    while True:
        b = stream.read(65536)
        if not b:
            return
        if got < cap:
            box.append(b[: cap - got])
        got += len(b)
        if got > cap:
            over.set()


class RulerError(RuntimeError):
    """The ruler failed. That says nothing about any idea."""


def run(code: str, entry: str, args: list, seconds: float) -> list[dict]:
    """`entry(*a)` for each a, in the sandbox: one row {"s", "out"} or {"error"} each. The limit is CPU time, checked after each
    call as well, so a program cannot catch it; what a program prints goes nowhere; output past `evolve.MAX_OUTPUT` ends the job."""
    if not args:
        return []
    evolve.check_platform()
    import harness as H
    mark = f"@@{secrets.token_hex(8)}:"
    note = "no output"
    with tempfile.TemporaryDirectory(prefix="compass-") as td:
        f = Path(td) / "job.py"
        f.write_text(RUNNER.format(code=code, entry=entry, args=json.dumps(args), seconds=float(seconds), mark=mark), encoding="utf-8")
        p = subprocess.Popen(H.sandbox_argv(f), stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, cwd=td,
                             start_new_session=True)
        outs, errs, over = [], [], threading.Event()
        readers = [threading.Thread(target=_drain, args=(p.stdout, evolve.MAX_OUTPUT, outs, over), daemon=True),
                   threading.Thread(target=_drain, args=(p.stderr, 20000, errs, threading.Event()), daemon=True)]
        for r in readers:
            r.start()
        deadline = time.monotonic() + 3 * float(seconds) * (len(args) + 2) + 30          # CPU time is the limit; this is a backstop
        while p.poll() is None:
            if over.is_set() or time.monotonic() > deadline:
                note = "too much output" if over.is_set() else "too slow"
                with contextlib.suppress(OSError):
                    os.killpg(p.pid, signal.SIGKILL)
                break
            time.sleep(0.02)
        p.wait()
        for r in readers:
            r.join(10)
        text = b"".join(outs).decode("utf-8", "replace")
        if p.returncode and note == "no output":
            note = plain((b"".join(errs).decode("utf-8", "replace").strip().splitlines() or [f"exit {p.returncode}"])[-1])
    got: dict = {}
    for line in text.splitlines():
        if line.startswith(mark):
            with contextlib.suppress(ValueError, RecursionError):
                r = json.loads(line[len(mark):], parse_constant=lambda c: (_ for _ in ()).throw(ValueError(c)))
                if isinstance(r, dict) and isinstance(r.get("i"), int):
                    for k in ("error", "after"):
                        if r.get(k) is not None:
                            r[k] = plain(r[k])
                    got.setdefault(r["i"], r)                        # the first answer counts
    return [got.get(i, {"error": note}) for i in range(len(args))]


def reject(code: str, entry: str, max_chars: int) -> str | None:
    return evolve.static_reject(code, {"entry": entry, "max_chars": max_chars})


def check(ruler: str, pairs: list, seconds: float = 20.0, strict: bool = True) -> list[float]:
    """The ruler's mark for each (instance, certificate), clipped to 0..1. An answer that crashes the ruler is worth 0. With `strict`
    (the ruler's own test) a check that is too slow or dies condemns the ruler; on an idea's certificate it is worth 0."""
    out = []
    for r in run(ruler, "check", [[x, c] for x, c in pairs], seconds):
        if strict and "error" in r and r["error"] in ("no output", "too slow", "too much output"):
            raise RulerError(f"check: {r['error']}")
        v = r.get("out")
        v = float(v) if isinstance(v, (int, float)) else 0.0         # True counts as 1
        out.append(min(1.0, max(0.0, v)) if math.isfinite(v) else 0.0)
    return out


def marks(ruler: str, code: str, xs: list, seconds: float) -> tuple[list[float], list[dict]]:
    """A recipe's mark on each instance, and its raw rows."""
    rows = run(code, "solve", [[x] for x in xs], seconds)
    todo = [i for i, r in enumerate(rows) if "out" in r and r["out"] is not None]
    got = dict(zip(todo, check(ruler, [(xs[i], rows[i]["out"]) for i in todo], strict=False)))
    return [got.get(i, 0.0) for i in range(len(xs))], rows


# ---------------------------------------------------------------------------------------------------------------- the ruler

def corrupt(c) -> list:
    """Copies of a certificate with one number changed."""
    out = []

    def walk(v, put):
        if isinstance(v, bool):
            put(not v)
        elif isinstance(v, (int, float)):
            put(v + 1)
        elif isinstance(v, list):
            for i in list(range(len(v)))[:3]:
                walk(v[i], lambda w, i=i: put(v[:i] + [w] + v[i + 1:]))
        elif isinstance(v, dict):
            for k in list(v)[:3]:
                walk(v[k], lambda w, k=k: put({**v, k: w}))
    walk(c, out.append)
    return out[:4]


def forgeries(x) -> list:
    """Answers anyone could write without an idea: the instance itself, the numbers in it, and simple changes of them."""
    nums = []

    def walk(v, depth=0):
        if depth > 4 or len(nums) >= 6 or isinstance(v, bool):
            return
        if isinstance(v, (int, float)):
            nums.append(v)
        elif isinstance(v, list):
            for w in v[:8]:
                walk(w, depth + 1)
        elif isinstance(v, dict):
            for w in list(v.values())[:8]:
                walk(w, depth + 1)
    walk(x)
    out = [x]
    for v in nums:
        out += [v, v + 1, v - 1, v / 2, v // 2, -v, [v], [v, v], [v, v, v], [v // 2, v - v // 2]]
    return out


def draw(ruler: str, sizes: list, k: int, fn: str = "instances", seed: int | None = None) -> dict:
    """{size: instances}, from a seed nobody could know when the ruler was written."""
    seed = secrets.randbelow(2 ** 31) if seed is None else seed
    rows = run(ruler, fn, [[z, seed + i, k] for i, z in enumerate(sizes)], 60)
    out = {}
    for z, r in zip(sizes, rows):
        if "error" in r or not isinstance(r.get("out"), list):
            raise RulerError(f"{fn}({z}, seed, {k}): {r.get('error', 'did not return a list')}")
        uniq = {json.dumps(x, sort_keys=True): x for x in r["out"][:k]}
        out[z] = list(uniq.values())
    return out


def _keys(xs) -> set:
    return {json.dumps(x, sort_keys=True) for x in xs}


def gate(ruler: str, known: list[dict], task: dict) -> dict:
    """Test the ruler, then freeze its instances and the known methods' marks on them. {"ok", "problems", "notes", ...}"""
    t = {**DEFAULTS, **task}
    problems, notes = [], []
    res = {"ok": False, "problems": problems, "notes": notes, "task": t, "ruler": ruler, "known": known, "ideas": []}
    why = reject(ruler, "check", 20000) or reject(ruler, "instances", 20000)
    if why:
        problems.append(f"ruler.py: {why}")
    for m in known:
        why = reject(m["code"], "solve", t["max_chars"])
        if why:
            problems.append(f"known method {m['name']}: {why}")
    if len(known) < 2:
        problems.append("at least two known methods are needed, weakest first: with fewer, the ruler's order cannot be tested")
    train, held = [int(z) for z in t.get("train") or []], [int(z) for z in t.get("held") or []]
    if len(train) < 3 or len(held) < 2 or (train and held and min(held) <= max(train)):
        problems.append("give at least three `train` sizes and two `held` sizes, all held sizes larger than every train size")
    if problems:
        return res
    try:
        top = train[-1]
        a = draw(ruler, [top], t["k"], seed=7)[top]
        if a != draw(ruler, [top], t["k"], seed=7)[top]:
            problems.append("instances(size, seed, k) gives different answers for the same seed")
        if len(_keys(a) & _keys(draw(ruler, [top], t["k"], seed=8)[top])) > len(a) / 2:
            problems.append("instances(size, seed, k) gives mostly the same instances for another seed, so a stress test would find nothing new")
        many = draw(ruler, [top], 4 * t["k"], seed=9)[top]
        if len(many) < 3 * t["k"]:
            problems.append(f"only {len(many)} different instances of {4 * t['k']} at the largest training size: too few for a stress test")
        parts = {"train": draw(ruler, train, t["k"]), "held": draw(ruler, held, t["k"])}
        for p, by in parts.items():
            for z, xs in by.items():
                if len(xs) < max(4, 0.6 * t["k"]):
                    problems.append(f"only {len(xs)} different instances of {t['k']} at a {p} size")
        xs = [x for by in parts["train"].values() for x in by]
        sample = random.Random(len(xs)).sample(xs, min(8, len(xs)))     # a stride could pick one residue class only
        junk = [(x, ("m", j), g) for x in sample for j, g in enumerate(MALFORMED)]
        junk += [(x, ("p", j), g) for x in sample for j, g in enumerate(PLAIN)]
        junk += [(x, ("f", j), g) for x in sample for j, g in enumerate(forgeries(x))]
        by: dict = {}
        for (x, key, g), v in zip(junk, check(ruler, [(x, g) for x, _, g in junk])):
            by.setdefault(key, []).append((v, g))
        bad = [rows[0][1] for key, rows in by.items() if key[0] == "m" and any(v > 0 for v, _ in rows)]
        bad += [rows[0][1] for key, rows in by.items() if key[0] != "m" and len(rows) >= 4 and all(v > 0 for v, _ in rows)]
        some = [rows[0][1] for key, rows in by.items() if key[0] != "m" and any(v > 0 for v, _ in rows)]
        if bad:
            problems.append(f"check pays for an answer that needs no idea: {plain(json.dumps(bad[0], default=str), 80)}")
        elif some:
            notes.append(f"check pays on some instances for a simple answer ({plain(json.dumps(some[0], default=str), 60)}); fine if it is valid there")
        if problems:
            return res
        for p, by in parts.items():
            flat, size = [x for z in by for x in by[z]], [z for z in by for _ in by[z]]
            res[p] = {"xs": flat, "size": size}
            for m in known:
                m.setdefault("marks", {})[p], rows = marks(ruler, m["code"], flat, t["seconds"])
                if p == "train":
                    m["certs"] = [(x, r["out"], v) for x, r, v in zip(flat, rows, m["marks"][p]) if v > 0]
                    if not m["certs"]:
                        problems.append(f"known method {m['name']} settles nothing: its program or the ruler is wrong"
                                        + next((f" ({r['error']})" for r in rows if "error" in r), ""))
        certs = [c for m in known for c in m.pop("certs", [])[:4]]
        bad = [(x, b, v) for x, c, v in certs for b in corrupt(c)]
        if bad and all(w >= v - EPS for (_, _, v), w in zip(bad, check(ruler, [(x, b) for x, b, _ in bad]))):
            problems.append(f"check gives every one of {len(bad)} corrupted copies of a good certificate the original's mark")
        if "def decoys" in ruler:
            ds = [x for by in [draw(ruler, train[:2], min(6, t["k"]), "decoys")] for z in by for x in by[z]]
            fooled = [m["name"] for m in known if any(v > 0 for v in marks(ruler, m["code"], ds, t["seconds"])[0])]
            tries = [(d, c) for d in ds for _, c, _ in certs[:6]] + [(d, g) for d in ds[:4] for g in forgeries(d) + PLAIN]
            if fooled or any(v > 0 for v in check(ruler, tries)):
                problems.append("check accepts a certificate for a decoy, an input that has none" + (f" ({fooled[0]})" if fooled else ""))
        else:
            notes.append("no decoys: nothing tests that the ruler refuses an instance without a certificate")
        for p in ("train", "held"):
            n = len(res[p]["xs"])
            level = [sum(m["marks"][p]) / max(1, n) for m in known]
            for (m, u), (o, v) in zip(zip(known, level), zip(known[1:], level[1:])):
                if v < u - 2 * math.sqrt((u * (1 - u) + v * (1 - v)) / max(1, n)) - EPS:          # beyond sampling noise
                    problems.append(f"the {p} order is wrong: {o['name']} ({v:.2f}) should be at least {m['name']} ({u:.2f})")
            if level[-1] <= level[0] + EPS:
                problems.append(f"the ruler cannot tell the strongest known method from the weakest ({p}: {level[0]:.2f}, {level[-1]:.2f})")
            left = [1 - max(m["marks"][p][i] for m in known) for i in range(n)]
            if sum(left) < max(MIN_NEW, (1 - ROOM) * n):
                problems.append(f"known methods already settle almost every {p} instance: use harder instances")
    except RulerError as e:
        problems.append(f"the ruler failed: {e}")
    res["ok"] = not problems
    return res


# -------------------------------------------------------------------------------------------------------------- the reading

def pool(c: dict, part: str, before: int | None = None) -> list[float]:
    """The best mark on each instance so far, by known methods and by the ideas filed before number `before`."""
    rows = [m["marks"][part] for m in c["known"]] + [i["marks"][part] for i in c["ideas"][:before] if i.get("marks")]
    return [max(col) for col in zip(*rows)]


def rivals(c: dict, part: str, before: int | None = None) -> list:
    return [(m["name"], m["marks"][part]) for m in c["known"]] + [(i["id"], i["marks"][part]) for i in c["ideas"][:before] if i.get("marks")]


def by_size(c: dict, part: str, values: list[float]) -> dict:
    out: dict = {}
    for z, v in zip(c[part]["size"], values):
        out.setdefault(z, []).append(v)
    return out


def need(n: int) -> int:
    """How many of the `n` instances still open an idea must newly settle before it is more than noise. Noise in a count grows like
    its square root: 3 of 36, 5 of 72, 2 of 8. The fixed 3 of before called the best program of Test B2 cold: it had settled 2 of
    the 8 Hadamard orders left. One instance is never enough, unless it was the last."""
    return max(1, min(n, max(2, math.ceil(math.sqrt(n) / 2))))


def reading(c: dict, part: str, got: list[float], base: list[float], others=(), whole: list[float] | None = None) -> dict:
    """How much of what was left the recipe settles, by size, and one word for it. A gain under STEP on an instance counts for nothing.
    `whole`: the marks with the parents' answers standing in where the recipe has none (`lineage`)."""
    whole = whole or got
    gain = [max(0.0, g - b) for g, b in zip(got, base)]
    real, left = [g if g >= STEP else 0.0 for g in gain], [1 - b for b in base]
    new, room = sum(1 for g in real if g > 0), sum(left)
    n = sum(1 for v in left if v >= STEP)
    least = need(n)
    rs, ls = by_size(c, part, real), by_size(c, part, left)
    share = {z: (sum(rs[z]) / sum(ls[z]) if sum(ls[z]) > EPS else None) for z in rs}
    count = {z: sum(1 for g in rs[z] if g > 0) for z in rs}
    seen = [z for z in sorted(share) if share[z] is not None]
    half = max(1, len(seen) // 2)
    mean = lambda zs: sum(share[z] for z in zs) / len(zs) if zs else 0.0
    small, large = mean(seen[:half]), mean(seen[-half:])
    r = {"coverage": sum(got) / max(1, len(got)), "whole": sum(whole) / max(1, len(whole)), "new": new, "of": n, "need": least,
         "gain": sum(real) / room if room > EPS else 0.0, "room": round(room, 3), "by_size": share, "small": small, "large": large}

    def alike(o):
        both = [i for i in range(len(got)) if got[i] > EPS or o[i] > EPS]
        return sum(1 for i in both if abs(got[i] - o[i]) < 0.02) / len(both) if both else 0.0
    best = max(((alike(o), name) for name, o in others), default=(0.0, None))
    if new and whole and min(whole) >= 1 - 1e-6:
        r["word"] = "settles all"
    elif new < least:
        r["word"] = "same wall" if sum(got) > EPS and best[0] >= 0.9 else "cold"
        if r["word"] == "same wall":
            r["wall"] = best[1]
    else:
        drop = sum(count[z] for z in seen[:half]) - sum(count[z] for z in seen[-half:])
        r["word"] = "fades" if large < 0.5 * small and drop >= least else "warmer"
    return r


def lineage(c: dict, idea: dict) -> list[dict]:
    """The measured ideas this one builds on: its parents, theirs, and so on. Only earlier ideas count."""
    ids = [i["id"] for i in c["ideas"]]
    found, todo = set(), [idea["id"]]
    while todo:
        x = ids.index(todo.pop())
        for p in c["ideas"][x].get("parents") or []:
            if p in ids[:x] and p not in found:
                found.add(p)
                todo.append(p)
    return [i for i in c["ideas"] if i["id"] in found and i.get("marks")]


def with_parents(c: dict, idea: dict, part: str) -> list[float]:
    """The idea's marks with its parents' answers standing in wherever its own program has none, or a worse one. The parents' marks
    are already known, so this runs nothing. It never adds to `new` or `gain`: what a parent settles is not this idea's find."""
    return [max(col) for col in zip(*(i["marks"][part] for i in [idea] + lineage(c, idea)))]


def reread(c: dict, part: str = "train") -> None:
    """Every idea's reading again, each against what came before it: after `stress` the old lines would be wrong."""
    for i, idea in enumerate(c["ideas"]):
        if idea.get("marks"):
            idea[part] = reading(c, part, idea["marks"][part], pool(c, part, i), rivals(c, part, i), with_parents(c, idea, part))


def leftover(c: dict, part: str) -> dict:
    """The share of each size that nothing settles yet. A theorem needs it at 0 for every size."""
    return {z: round(sum(1 - v for v in vs) / len(vs), 3) for z, vs in by_size(c, part, pool(c, part)).items()}


def submit(c: dict, code: str, mechanism: str = "", **more) -> dict:
    """Measure one idea and file it. The reply holds training readings only. Training and held-out instances run in separate
    processes, so a program never holds both."""
    idea = {"id": f"i{len(c['ideas']) + 1}", "mechanism": plain(mechanism, 600), "code": code,
            **{k: plain(v, 1500) if isinstance(v, str) else v for k, v in more.items()}}
    c["ideas"].append(idea)
    i = len(c["ideas"]) - 1
    try:
        why = reject(code, "solve", c["task"]["max_chars"])
        if why is None:
            key = evolve.program_key(code)
            twin = next((j["id"] for j in c["ideas"][:i] if j.get("key") == key), None)
            why, idea["key"] = f"the same program as {twin}" if twin else None, key
        if why is None:
            ms, rows = {}, {}
            for part in ("train", "held"):
                ms[part], rows[part] = marks(c["ruler"], code, c[part]["xs"], c["task"]["seconds"])
            idea["marks"] = ms
            for part in ("train", "held"):
                idea[part] = reading(c, part, ms[part], pool(c, part, i), rivals(c, part, i), with_parents(c, idea, part))
            late = sum(1 for r in rows["train"] if r.get("error") == "too slow")
            errors = [w for r in rows["train"] if (w := r.get("error") or r.get("after")) and w != "too slow"]
            if late:
                idea["late"] = late
            if errors:
                idea["crashes"], idea["crash"] = len(errors), plain(errors[0], 80)
            table = evolve.table_warning(code)
            if table:
                idea["warning"] = plain(table, 200)
    except RulerError:
        raise
    except Exception as e:                                           # noqa: BLE001 - a program must never end a paid run
        why = f"could not be measured ({type(e).__name__})"
        for k in ("marks", "train", "held"):
            idea.pop(k, None)
    if why:
        idea["why"] = why
    return {k: v for k, v in idea.items() if k not in ("held", "marks", "key", "code")}


def stress(c: dict, n: int = 240, cap: int = 24, seed: int | None = None) -> dict:
    """Draw fresh instances at the training sizes, and file those that nothing settles as new training instances. A sample that
    is settled says little: 4/n = 1/x + 1/y + 1/z gives way on any small sample to a longer list of cases."""
    sizes = c["task"]["train"]
    fresh = draw(c["ruler"], sizes, math.ceil(n / len(sizes)), seed=seed)
    old = _keys(c["train"]["xs"])
    todo = [(z, x) for z, xs in fresh.items() for x in xs if json.dumps(x, sort_keys=True) not in old]
    drawn, progs = len(todo), [i for i in reversed(c["ideas"]) if i.get("marks")] + list(reversed(c["known"]))
    for r in sorted(progs, key=lambda r: -sum(r["marks"]["train"])):
        if todo:
            todo = [p for p, v in zip(todo, marks(c["ruler"], r["code"], [x for _, x in todo], c["task"]["seconds"])[0]) if v < 1 - 1e-6]
    add = todo[:: max(1, math.ceil(len(todo) / cap))] if todo else []
    if add:
        extra = [marks(c["ruler"], r["code"], [x for _, x in add], c["task"]["seconds"])[0] for r in progs]   # all first, then file
        for r, e in zip(progs, extra):
            r["marks"]["train"] += e
        c["train"]["size"] += [z for z, _ in add]
        c["train"]["xs"] += [x for _, x in add]
        reread(c)
    rec = {"drawn": drawn, "unsettled": len(todo), "added": len(add)}
    c.setdefault("stress", []).append(rec)
    return rec


def _pct(v) -> str:
    return "-" if v is None else f"{100 * v:.0f}%"


def line(i: dict, part: str = "train") -> str:
    """One idea and its reading on one line."""
    if i.get("why"):
        return f"- {i['id']}: not measured, {i['why']}. {i['mechanism']}"
    r = i[part]
    helped = r.get("whole", 0) > r["coverage"] + EPS
    more = "".join([f"; {_pct(r['whole'])} with its parents' answers where it has none" if helped else "",
                    f"; same wall as {r['wall']}" if r.get("wall") else "", f"; too slow on {i['late']}" if i.get("late") else "",
                    f"; crashed on {i['crashes']} ({i['crash']})" if i.get("crashes") else ""])
    of = f" of {r['of']}" if "of" in r else ""
    return (f"- {i['id']}: {r['word'].upper()}. Settles {_pct(r['coverage'])} of all, {r['new']}{of} that nothing before it settled "
            f"({_pct(r['gain'])} of what was left; small sizes {_pct(r['small'])}, large {_pct(r['large'])}){more}. {i['mechanism']}")


def examples(c: dict, n: int = 8) -> str:
    """Training instances that nothing settles, the largest part from the largest sizes."""
    best = pool(c, "train")
    left = [(z, x, b) for z, x, b in zip(c["train"]["size"], c["train"]["xs"], best) if b < 1 - EPS]
    pick = left[:: max(1, len(left) // n)][:n]
    return "\n".join(f"- size {z}: {json.dumps(x)[:300]}" + (f" (best mark {b:.3f})" if b > EPS else "") for z, x, b in pick) or "(none)"


def board(c: dict, part: str = "train", room: int = 12) -> str:
    """Known methods, ideas and what is left."""
    out = ["KNOWN METHODS (share of the instances each settles):"]
    out += [f"- {m['name']}: {_pct(sum(m['marks'][part]) / len(m['marks'][part]))}. {m.get('about', '')}".rstrip() for m in c["known"]]
    ideas = sorted(c["ideas"], key=lambda i: -((i.get(part) or {}).get("gain") or 0.0))
    if ideas:
        out += ["", "IDEAS TRIED, most useful first:"] + [line(i, part) for i in ideas[:room]]
        if len(ideas) > room:
            out.append(f"- and {len(ideas) - room} more that gained less")
    out += ["", "STILL UNSETTLED BY EVERYTHING TOGETHER, by size: " + ", ".join(f"{z}: {_pct(v)}" for z, v in leftover(c, part).items())]
    if c.get("stress"):
        s = c["stress"][-1]
        out.append("LAST STRESS TEST: no fresh instances could be drawn, so the sample is all the evidence there is." if not s["drawn"] else
                   f"LAST STRESS TEST: {s['unsettled']} of {s['drawn']} fresh instances defeat everything above"
                   + ("." if s["unsettled"] else ". That is evidence, not a proof."))
    return "\n".join(out)


# ------------------------------------------------------------------------------------------------------------------- ideas

# Each lens sends a proposer somewhere the others do not go. What the harness's few significant results had in common was a
# theorem brought in from another field (r1-ideas.md 1.3), so half of them import.
LENSES = [
    ("leftovers", "Look only at the unsettled instances. What do they have in common that the settled ones lack? Name that property, "
                  "then find the construction that uses it as an advantage."),
    ("import: algebra", "Bring in a theorem from algebra or algebraic geometry that nobody uses on this problem: finite fields, norm "
                        "forms, class groups, resultants, group actions, representation theory. Say which object plays which part."),
    ("opposite", "Suppose the statement is false. Describe the least counterexample as sharply as you can: what must it satisfy? Turn "
                 "each thing it cannot avoid into a construction that settles it."),
    ("import: optimisation", "Bring in duality: linear, integer or semidefinite programming, flows, matchings, transport. What is the dual "
                             "object, and is there an explicit rule for it?"),
    ("other coordinates", "Restate the problem in different objects: a graph, a lattice, a polynomial identity, an automaton, a matrix. "
                          "Choose the form in which the unsettled instances look simple."),
    ("import: probability", "Bring in a probabilistic or entropy argument (alteration, local lemma, nibble, concentration), then remove the "
                            "randomness by an explicit deterministic rule."),
    ("generalise", "Prove more. Add a free parameter that the known methods fix without saying so, and use the freedom on the "
                   "unsettled instances."),
    ("import: dynamics", "Bring in an iteration: a descent, a continued fraction, a substitution, a greedy process with a potential "
                         "function. What does one step do to an unsettled instance, and why does it stop?"),
    ("combine", "Take two methods that fail on different instances. Do not run one after the other. Find the single construction of "
                "which both are special cases."),
    ("import: coding", "Bring in a tool from coding theory, design theory or additive combinatorics: characters, difference sets, "
                       "polynomial method, containers. Say what plays the part of the code."),
    ("break a habit", "List three choices every known method makes without argument (an order, a symmetry, a prime, a size of the first "
                      "piece). Reverse one of them."),
    ("local to global", "Settle the instance modulo several small moduli, or on several small pieces, and glue. What is the obstruction "
                        "to gluing, and which free choice removes it?"),
]

def modules() -> str:
    """What a program may import on this machine. The screen allows more than is installed."""
    import harness as H
    here = [m for m in sorted(H.EXPLORE_MODULES) if importlib.util.find_spec(m)]
    return ", ".join(here)


IDEA_PROMPT = """You propose one new idea for a hard problem. A machine will measure it, so a plausible story is worth nothing.

THE PROBLEM:
{statement}

THE MEASUREMENT. Your idea must come as a short Python program with a function `solve(x)`. It receives one instance and
returns a certificate that settles it, or None. {output}
The program has {seconds:g} seconds an instance and at most {max_chars} characters. It may import only {modules}, and
it may not touch files. When the time runs out, a program that would `return` its answer at the end has none. So if yours searches, write
`yield certificate` instead: hand in a quick answer first and a better one whenever you find it. The last one handed in before the
limit counts.
It is scored on instances like the ones below and on much larger ones that you do not see. Search that works only because an
instance is small will fail there, and so will a table of answers. What scores is a RULE.

WHAT EXISTS:
{board}

UNSETTLED INSTANCES, a sample:
{examples}
{parents}
YOUR LENS ({lens}): {hint}

A program scores only for instances that nothing above settles. A known method in other words scores 0, and so does running the
known methods one after another. Prefer an idea that settles a few unsettled instances for a clear reason over one that hopes to
settle many. Work out by hand that it settles at least one of the instances above before you answer.

Answer in exactly this form:
=== IDEA
MECHANISM: <one or two sentences: the idea, and why it reaches instances the others miss>
THEOREM: <the general statement this would prove if the rule always works>
WEAK POINT: <where it is most likely to fail>
```python
def solve(x):
    ...
```"""


PARENTS_NOTE = """
You build on the programs below. Where yours has no answer, theirs stand in for it, so you need not copy them: write what is new. Only
the instances that nothing above settles add to your score. You may also rewrite one of them whole.
"""


def parse_ideas(text: str) -> list[dict]:
    """Every `=== IDEA` block that holds a program."""
    out = []
    for b in re.split(r"(?m)^\s*=+\s*IDEA\b.*$", text or "")[1:]:
        m = re.search(r"```(?:python|py)?[ \t]*\n(.*?)```", b, re.S)
        if m and "def solve" in m.group(1):
            f = {k: " ".join(v.split()) for k, v in re.findall(r"(?ms)^\W*(MECHANISM|THEOREM|WEAK POINT)\W*:\s*(.*?)(?=^\W*(?:MECHANISM|"
                                                             r"THEOREM|WEAK POINT)\W*:|^```|\Z)", b[: m.start()])}
            out.append({"code": m.group(1), "mechanism": f.get("MECHANISM", ""), "theorem": f.get("THEOREM", "")[:1500],
                        "weak": f.get("WEAK POINT", "")[:600]})
    return out


def prompt(c: dict, lens: tuple[str, str], parents: list[dict] = ()) -> str:
    t = c["task"]
    par = PARENTS_NOTE if parents else ""
    par += "".join(f"\nA PROGRAM TO IMPROVE OR COMBINE ({i['id']}; its reading is above):\n```python\n{i['code'].strip()}\n```\n" for i in parents)
    return IDEA_PROMPT.format(statement=t["statement"], output=t["output"], seconds=t["seconds"], max_chars=t["max_chars"], modules=modules(), board=board(c),
                              examples=examples(c), parents=par, lens=lens[0], hint=lens[1])


def pick_parents(c: dict, k: int = 2) -> list[dict]:
    """The ideas that together settle the most: the best one, then whatever adds most to it."""
    live = [i for i in c["ideas"] if i.get("marks") and sum(i["marks"]["train"]) > EPS]
    have, out = [max(col) for col in zip(*(m["marks"]["train"] for m in c["known"]))], []
    while live and len(out) < k:
        add = lambda i: sum(max(0.0, a - b) for a, b in zip(i["marks"]["train"], have))
        best = max(live, key=add)
        if add(best) <= EPS:
            break
        out.append(best)
        live.remove(best)
        have = [max(a, b) for a, b in zip(have, best["marks"]["train"])]
    return out


def search(c: dict, call, generations: int = 3, width: int = 4, effort: str = "high", budget: float = 0.6, patience: int = 2,
           room=lambda: True, keep=lambda: None, workers: int = 4, fatal=lambda e: False) -> float:
    """Propose, measure, show what is left, propose again. `call(purpose, prompt, effort, budget) -> (text, cost)`. Every other
    proposer after the first generation gets the best programs so far; the rest start afresh, or the search would only polish
    its first find. Returns what it cost."""
    cost, dry = 0.0, 0
    if c.get("stopped"):
        return cost
    for g in range(len(c.setdefault("generations", [])), generations):
        if not room():
            break
        if dry >= patience:
            c["stopped"] = f"{patience} generations without a gain"
            break
        used = sum(x["asked"] for x in c["generations"])
        parents = pick_parents(c)
        jobs = [(LENSES[(used + j) % len(LENSES)], parents if g and parents and j % 2 == 0 else []) for j in range(width)]

        def ask(job):
            try:
                return call("compass-idea", prompt(c, *job), effort, budget)
            except Exception as e:                                   # noqa: BLE001 - one lost proposal must not end the search
                if fatal(e):
                    raise
                return None, float(getattr(e, "cost", 0.0) or 0.0)
        with ThreadPoolExecutor(max_workers=max(1, min(workers, width))) as ex:
            answers = list(ex.map(ask, jobs))
        if all(text is None for text, _ in answers):                 # an outage, not a dry generation: a resume asks again
            cost += sum(float(x or 0.0) for _, x in answers)
            break
        before, mine = sum(leftover(c, "train").values()), []
        for (lens, par), (text, spent) in zip(jobs, answers):
            cost += float(spent or 0.0)
            for x in parse_ideas(text)[:2]:
                mine.append(submit(c, x.pop("code"), x.pop("mechanism"), lens=lens[0], generation=g + 1,
                                   parents=[p["id"] for p in par], **x)["id"])
        after = sum(leftover(c, "train").values())
        dry = 0 if after < before - STEP else dry + 1
        c["generations"].append({"asked": width, "ideas": mine, "left": round(after / max(1, len(leftover(c, "train"))), 4)})
        keep()
        if after <= EPS:
            c["generations"][-1]["stress"] = stress(c)               # hunt for instances that defeat the winner, then go on with them
            dry = 0
            keep()
            if not c["generations"][-1]["stress"]["added"]:
                c["stopped"] = "nothing left to settle in the sample or in fresh instances"
                break
    c["cost"] = round(float(c.get("cost") or 0.0) + cost, 4)
    return cost


def ranked(c: dict) -> list[dict]:
    """The ideas worth a session: chosen by training gain, dropped if the held-out reading does not bear it out (unless earlier ideas
    left nothing there to show). This choice uses the held-out instances: once the engine has chosen by them, they are no clean test."""
    good = [i for i in c["ideas"] if i.get("marks") and i["train"]["word"] in ("warmer", "settles all")
            and (i["held"]["word"] in ("warmer", "settles all") or i["held"].get("room", 1) < MIN_NEW)]
    return sorted(good, key=lambda i: (i["held"]["word"] != "settles all", -i["train"]["gain"]))


# --------------------------------------------------------------------------------------------------------- the engine's stage

RULER_PROMPT = """You build the measuring device for a research team. The team will have many ideas about the problem below, and
your ruler decides which of them get closer. It is tested before it is used, and it is frozen afterwards.

THE PROBLEM:
{statement}

THE PRECISE STATEMENT (Lean 4):
```lean
{lean}
```

WHAT IS KNOWN:
{known}

THE IDEA. Find a family of concrete instances of the problem, of growing size, such that a proof of the statement would yield a
certificate for each, and an exact program can check a certificate quickly. An existence statement has its witness. An upper bound
or an impossibility has a dual object (weights, a covering, an invariant). An extremal question has the object, marked by its
quality on a scale from 0 (what is trivial) to 1 (what the statement claims). The instances must be the ones the known methods fail
on: a sample that is easy measures nothing.

Say NO RULER when the statement has no such family. A forced ruler, which rewards something other than progress on this problem,
does more harm than none.

RULES
- Programs may import only {modules}. No files, no printing.
- `check` is exact (integers, fractions, or intervals with a stated margin), returns 0 for anything malformed or false, never
  trusts a number inside the certificate that it can recompute, and takes under a second on the largest size.
- The known methods come as recipes, weakest first, at least two and at most four. Each must really be in the literature, or be
  the obvious first attempt. The strongest must leave a good part of the instances unsettled, at every size.
- Brute force must be hopeless at the held-out sizes.
- `decoys` returns inputs of the same shape for which no certificate exists, if the problem has a natural false neighbour. Leave it out otherwise.

Answer in exactly this form, or with the single line `=== NO RULER: <why>`:
=== TASK
{{"title": "...", "output": "<what an instance looks like, and what solve(x) must return>", "train": [three sizes], "held": [two larger
sizes], "k": 24, "seconds": 2.0}}
=== RULER
```python
def instances(size, seed, k): ...
def check(x, out): ...
def decoys(size, seed, k): ...
```
=== KNOWN <short-name>
```python
\"\"\"One line: the method and its source.\"\"\"
def solve(x): ...
```
{again}"""

SESSION_NOTE = """
THE COMPASS. A frozen program measures how close an idea comes. It takes a recipe, `solve(x)`, and counts the instances the recipe
settles that nothing before it settled, as they grow. {output}
{board}
If your work gives a rule that settles instances nothing above settles, put the program in NOTEBOOK.md under `## Recipe`, in one
```python block that defines `solve(x)`. It is measured after your session, and the team goes where it gets warmer. A recipe that
settles everything measured is a conjecture, never a proof.
"""


def parse_ruler(text: str) -> dict:
    """{"none": why} or {"task", "ruler", "known"}; {"error"} when the answer cannot be read."""
    m = re.search(r"(?m)^\s*=+\s*NO RULER\W*(.*)$", text or "")
    if m:
        return {"none": m.group(1).strip()[:600] or "no reason given"}
    part = {}
    known = []
    blocks = re.split(r"(?m)^\s*===\s*(TASK|RULER|KNOWN)\b[ \t:]*(.*)$", text or "")
    for kind, name, body in zip(blocks[1::3], blocks[2::3], blocks[3::3]):
        code = re.search(r"```(?:python|py|json)?[ \t]*\n(.*?)```", body, re.S)
        code = code.group(1) if code else body
        if kind == "KNOWN":
            about = re.match(r'\s*"""(.*?)"""', code, re.S)
            known.append({"name": re.sub(r"[^\w.+-]+", "-", name.strip())[:50] or f"known-{len(known) + 1}", "code": code,
                          "about": " ".join(about.group(1).split())[:300] if about else ""})
        else:
            part[kind] = code
    if "TASK" not in part or "RULER" not in part:
        return {"error": "the answer has no `=== TASK` or no `=== RULER` section"}
    try:
        task = json.loads(part["TASK"][part["TASK"].index("{"): part["TASK"].rindex("}") + 1])
        task = {"title": str(task.get("title") or "")[:200], "output": str(task.get("output") or "")[:1500],
                "train": sorted({int(z) for z in task["train"]}), "held": sorted({int(z) for z in task["held"]}),
                "k": min(40, max(12, int(task.get("k") or 24))), "seconds": min(5.0, max(0.2, float(task.get("seconds") or 2.0)))}
    except (ValueError, KeyError, TypeError, AttributeError) as e:
        return {"error": f"TASK is not readable: {type(e).__name__}: {e}"}
    return {"task": task, "ruler": part["RULER"], "known": known}


def make(call, statement: str, lean: str, known: str, effort: str = "high", budget: float = 2.0, tries: int = 3, room=lambda: True,
         fatal=lambda e: False) -> dict:
    """Ask for a ruler, test it, and send it back with what is wrong. {"status": "ready" | "none" | "failed", "cost", "tries", "c"}"""
    again, cost, log = "", 0.0, []
    for _ in range(tries):
        if not room():
            log.append("no budget left")
            break
        try:
            text, spent = call("compass-ruler", RULER_PROMPT.format(statement=statement, lean=lean, known=known, modules=modules(), again=again),
                               effort, budget)
        except Exception as e:                                       # noqa: BLE001 - no ruler is a result, and the engine goes on
            if fatal(e):
                raise
            log.append(f"the call failed: {plain(e, 200)}")
            cost += float(getattr(e, "cost", 0.0) or 0.0)
            continue
        cost += float(spent or 0.0)
        r = parse_ruler(text)
        if "none" in r:
            return {"status": "none", "why": r["none"], "cost": round(cost, 4), "tries": log}
        if "error" in r:
            bad = [r["error"]]
        else:
            c = gate(r["ruler"], r["known"], {**r["task"], "statement": statement})
            if c["ok"]:
                return {"status": "ready", "cost": round(cost, 4), "tries": log, "c": c}
            bad = c["problems"]
        log.append("; ".join(bad)[:800])
        again = ("\nYOUR LAST ANSWER FAILED ITS TEST:\n" + "\n".join(f"- {b}" for b in bad) + "\n\nHere it is. Repair the cause, and do not hide "
                 "the symptom. If the problem has no honest ruler, say NO RULER.\n\n" + (text or "")[:16000])
    return {"status": "failed", "why": log[-1] if log else "not tried", "cost": round(cost, 4), "tries": log}


def note(c: dict) -> str:
    return SESSION_NOTE.format(output=c["task"]["output"], board=board(c))


def angles(c: dict, n: int = 3) -> list[dict]:
    """The best ideas as assignments for sessions. `probe_score` puts them ahead of lines that were only talked about."""
    out = []
    for i in ranked(c)[:n]:
        r = i["train"]
        done = "It settles every instance measured, which is evidence and no proof." if r["word"] == "settles all" else (
            f"It settles {r['new']} measured instances that nothing before it settled ({_pct(r['gain'])} of what was left), and holds as they grow.")
        if r.get("whole", 0) > r["coverage"] + EPS:
            done += f" Where it has no answer, those of {', '.join(p['id'] for p in lineage(c, i))} stand in for it."
        out.append({"id": i["id"].upper(), "technique": f"a measured idea ({i.get('lens') or 'session'})",
                    "idea": f"{i['mechanism']} {done} WHAT IT WOULD PROVE: {i.get('theorem') or 'state it'}\nTHE RECIPE:\n{i['code'].strip()}"[:9000],
                    "barriers": i.get("weak") or "not stated",
                    "first_step": "Prove that the rule works on an infinite class of instances, and state the class exactly. Then find the "
                                  "instances it misses and say what they have in common.",
                    "probe_score": round((4.0 if r["word"] == "settles all" else 2.0) + min(1.0, r["gain"]), 3)})
    return out


def from_notebook(c: dict, notebook: str, label: str) -> str | None:
    """Measure the recipe a session left in its notebook. Its reading on one line, or None."""
    m = re.search(r"(?ms)^#+\s*Recipe\b.*?```(?:python|py)?[ \t]*\n(.*?)```", notebook or "")
    if not m or "def solve" not in m.group(1):
        return None
    about = re.search(r"(?ms)^#+\s*Result\b[^\n]*\n(.*?)(?=^#+\s|\Z)", notebook)
    return line(submit(c, m.group(1), f"session {label}: " + (" ".join(about.group(1).split())[:400] if about else ""), lens=label))


# ------------------------------------------------------------------------------------------------------------- command line

def load(d: Path) -> dict:
    c, h = json.loads(evolve._read(d / "compass.json")), json.loads(evolve._read(evolve._beside(d) / "held.json"))
    c["held"] = h["held"]
    for row, back in zip(c["known"] + c["ideas"], h["known"] + h["ideas"]):
        if back:
            row["marks"]["held"] = back["marks"]
            if back.get("reading"):
                row["held"] = back["reading"]
    if evolve._sha(c["ruler"]) != h["ruler"]:
        raise SystemExit("the ruler changed after it was frozen; start a new directory")
    return c


def save(d: Path, c: dict) -> None:
    """The held-out instances and every reading on them go to the second directory."""
    back = lambda rows: [{"marks": r["marks"]["held"], "reading": r.get("held")} if r.get("marks") else None for r in rows]
    front = lambda rows: [{**{k: v for k, v in r.items() if k != "held"}, **({"marks": {"train": r["marks"]["train"]}} if r.get("marks") else {})}
                          for r in rows]
    evolve._beside(d).mkdir(parents=True, exist_ok=True)
    d.mkdir(parents=True, exist_ok=True)
    task = {k: v for k, v in c["task"].items() if k != "held"}
    for p, data in ((evolve._beside(d) / "held.json", {"held": c["held"], "ruler": evolve._sha(c["ruler"]), "known": back(c["known"]),
                                                       "ideas": back(c["ideas"])}),
                    (d / "compass.json", {**c, "held": None, "task": task, "known": front(c["known"]), "ideas": front(c["ideas"])})):
        tmp = p.with_suffix(".tmp")
        tmp.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        tmp.replace(p)


def read_dir(d: Path) -> tuple[str, list[dict], dict]:
    """ruler.py, known/*.py in name order (a method's docstring is its description) and task.json."""
    known = []
    for f in sorted((d / "known").glob("*.py")):
        code = evolve._read(f)
        m = re.match(r'\s*"""(.*?)"""', code, re.S)
        known.append({"name": f.stem, "code": code, "about": " ".join(m.group(1).split())[:300] if m else ""})
    return evolve._read(d / "ruler.py"), known, json.loads(evolve._read(d / "task.json"))


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("cmd", choices=["gate", "brief", "submit", "stress", "board", "reveal"])
    ap.add_argument("dir", type=Path)
    ap.add_argument("--file", type=Path)
    ap.add_argument("--mechanism", default="")
    ap.add_argument("--lens", type=int, default=0)
    a = ap.parse_args(argv)
    if a.cmd == "gate":
        c = gate(*read_dir(a.dir))
        for p in c["problems"]:
            print("PROBLEM:", p)
        for n in c["notes"]:
            print("note:", n)
        if not c["ok"]:
            return 1
        save(a.dir, c)
        print(board(c))
        return 0
    c = load(a.dir)
    if a.cmd == "brief":
        print(prompt(c, LENSES[a.lens % len(LENSES)], pick_parents(c)))
    elif a.cmd == "submit":
        r = submit(c, evolve._read(a.file), a.mechanism)
        save(a.dir, c)
        print(line({**r, "mechanism": ""}))
        return 1 if r.get("why") else 0
    else:
        if a.cmd == "stress":
            stress(c)
            save(a.dir, c)
        print(board(c, "held" if a.cmd == "reveal" else "train", 40))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
