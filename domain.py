#!/usr/bin/env python3
"""Problems that are not Erdős problems, and verifiers that are not Lean.

Until 2026-12-25 Lean was the only way to be right: a record object or a countermodel ended as `infrastructure_error`, or as `proved` for some
Lean sentence that only LLM judges tied to the question (judges/r1-generality.md). No model calls, standard library only.

What keeps a finding from being dressed up as more than it is (judges/r3-domain.md lists how the first version failed at it):
- KINDS fixes in code what each verifier may award, and `about` names what was checked (the frozen CNF, the Lean statement erdos_<n>), never
  "the question". Only Lean plus the audit gives `proved` or `disproved`; a theorem about a model of nature is worded as one.
- The model supplies the ARTIFACT, never the checker. A checker, simulator, CNF or data file is named by hash in the specification,
  and a changed hash voids the result. A checker must first accept a known good artifact and reject known bad ones and corrupted copies.
- Anything unexpected (a crash, NaN, a key given twice, a missing file) ends as `rejected`, `undecided` or `refused`.
- Held-out data: the first look fixes the analysis, every look is on disk before anything is compared, and a failed one says one bit.

A problem is one JSON file (problems/examples/ has one for each verifier but self-check). REQUIRED and OPTIONAL list the common fields; a file
is always {path, sha256}. The verifier's own fields, to which all but lean and held-out may add `seconds`:
  lean, self-check  none
  certificate   checker: Python with `check(artifact, params)` -> (True or False, reason) or (True, reason, value). It must never evaluate text from
                the artifact: that would run in the same process and could announce its own success (eval and the like are refused). params. selftest {artifact, bad, params}:
                a good artifact, and bad ones of the same form that are wrong as mathematics, best one for each condition. An open record
                needs `selftest.params`: nobody has a good artifact of the size asked, so test the checker at a known size.
  unsat         cnf, format (drat or lrat), control {cnf, model}: a satisfiable CNF from the same generator and the JSON list of its true literals
  finite-model  functions and relations {name: arity}, axioms, conjecture: ==, !=, and, or, not, implies(a, b), forall(x, a), exists(x, a)
  enclosure     expr over integers, x, pi, + - * / **, sqrt, exp, log; domain [a, b] if x occurs; at_least, at_most or max_width
  held-out      metric (mae, mse, mare), threshold, alpha (at most 0.05), looks, target: the measured column if the rows of `train` are objects.
                In `data`, JSON files {row id: value}: baseline and held_out, and if there are any train and inputs. At least 8 distinct rows
  simulation    simulator: Python with `simulate(scenario, seed)` -> {observable: number}; scenarios, seeds, tolerance {observable: number},
                wrong: one {observable: number} per scenario, a prediction that must be rejected
`known_best` with direction max or min asks for a record: a value that does not beat it is no award (equal is enough if `open` is false).
Namespace, id, data names and row ids reach folder names, reports and prompts, so they must not identify a person. Row ids belong to one data
set only: looks are counted by them, in one ledger per user account (Windows and WSL are two accounts).

    python domain.py validate [spec or directory ...]
    python domain.py verify   <spec> <artifact> [--sealed]
    python domain.py selftest <spec> [known good artifact]
    python domain.py status   [spec or directory ...]

`verify` exits 0 for `proved` and `disproved` outside science (as `harness.py run --open` does), 3 for any other award, 2 for rejected or
undecided, 1 for refused."""
from __future__ import annotations

import argparse
import ast
import copy
import hashlib
import json
import math
import os
import random
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass, field, replace
from datetime import date
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LOOKS = Path.home() / ".erdos-harness" / "held-out-looks"      # outside the checkout: a second worktree must not start a new count
FIRST_NUMBER = 20_000_000                           # above the catalogue (1-1217), benchmark aliases and claim ids (10,000,000 + n)
FIELDS = ("math", "logic", "cs", "science")
MAX_BYTES, MAX_DIGITS = 64_000_000, 4000            # Python 3.11 refuses to read integers over 4300 digits, 3.10 does not

# kind: (the only awards its code may give, what those awards never mean)
KINDS = {
    "lean": (("proved", "disproved"), "that the Lean statement is the question asked, or that an open problem is resolved before a human has reviewed it"),
    "unsat": (("unsat-certified",), "anything beyond this CNF: that it encodes the question is the operator's claim"),
    "certificate": (("object-certified",), "that the object is optimal, or anything about all objects"),
    "finite-model": (("refuted-by-model",), "anything about axioms other than the ones typed here; a search that finds nothing is no award"),
    "enclosure": (("enclosure-certified",), "a limit, an asymptotic claim, or anything outside the stated domain"),
    "held-out": (("prediction-supported",), "a mechanism, a law, or anything outside this data; its p-value assumes independent rows"),
    "simulation": (("simulation-consistent",), "a statement about nature, or about other scenarios"),
    "self-check": (("self-checked",), "certified: the author of the claim wrote the check"),
}
IN_SCIENCE = {"proved": "theorem-about-the-model", "disproved": "refuted-in-the-model"}
NO_AWARD = ("rejected", "undecided", "refused")      # the artifact fails; time or size ran out; the check cannot be trusted or run


class SpecError(ValueError):
    pass


class Stop(Exception):
    """Ends a check without an award."""
    def __init__(self, status: str, why: str):
        super().__init__(why)
        self.status, self.why = status, why


def _need(ok, why: str, status: str = "rejected") -> None:
    if not ok:
        raise Stop(status, why)


# ------------------------------------------------------------------------------------------------ reading without surprises

def _lf(data: bytes) -> bytes:
    return data.replace(b"\r\n", b"\n")              # a Windows checkout must not change a hash


def _sha(data: bytes) -> str:
    return hashlib.sha256(_lf(data)).hexdigest()


def _canon(doc) -> str:
    return _sha(json.dumps(doc, sort_keys=True, separators=(",", ":")).encode())


def strict_json(data: bytes, exact: bool = True, status: str = "rejected"):
    """JSON with one reading only: no repeated key, NaN, infinity or lone surrogate. With `exact` (artifacts) also no float and no
    boolean, because Python takes True for 1 and rounds 2**53 + 1. `status` is what a bad file means: `refused` if it is the operator's."""
    def bad(why):
        raise Stop(status, f"not strict JSON: {why}")

    def pairs(kv):
        if len(dict(kv)) != len(kv):
            bad("a key appears twice")
        return dict(kv)

    def integer(s):
        return int(s) if len(s) <= MAX_DIGITS and s.isascii() else bad(f"an integer of {len(s)} characters")

    def real(s):
        if exact:
            bad("a float; write it as a string such as \"1/3\" or \"0.25\"")
        return float(s) if math.isfinite(float(s)) else bad("a number too large for a float")
    try:
        doc = json.loads(data.decode("utf-8"), object_pairs_hook=pairs, parse_int=integer, parse_float=real, parse_constant=bad)
        for x in _leaves(doc):
            if isinstance(x, str):
                x.encode("utf-8")
            elif exact and isinstance(x, bool):
                bad("a boolean")
    except (ValueError, RecursionError) as e:
        bad(type(e).__name__)
    return doc


RATIONAL = re.compile(r"-?[0-9]+(/0*[1-9][0-9]*|\.[0-9]+)?")


def rational(x, status: str = "rejected") -> Q:
    """An exact number: an integer, or a string "-2/3" or "0.125" in ASCII digits."""
    if type(x) is int:
        return Q(x)
    ok = isinstance(x, str) and len(x) <= MAX_DIGITS and RATIONAL.fullmatch(x)
    _need(ok, "expected an integer, or a string such as \"-2/3\" or \"0.125\"", status)
    return Q(x)


def _show(q: Q) -> str:
    """For a reader only; nothing is decided on it."""
    try:
        return f"{float(q):.4g}"
    except OverflowError:
        return "over 1e308" if q > 0 else "under -1e308"


def _plain(q: Q) -> str:
    return str(q) if len(str(q)) <= 24 else f"about {_show(q)}"


def _leaves(x):
    """Every key and every single value inside a JSON document."""
    todo = [x]
    while todo:
        x = todo.pop()
        if isinstance(x, (dict, list)):
            todo += [*x, *x.values()] if isinstance(x, dict) else x
        else:
            yield x


def _alike(a, b) -> bool:
    """The same form: equal keys, and lists of things of one form. Only the content differs."""
    if isinstance(a, dict) and isinstance(b, dict):
        return set(a) == set(b) and all(_alike(a[k], b[k]) for k in a)
    if isinstance(a, list) and isinstance(b, list):
        return not a or not b or _alike(a[0], b[0])
    return type(a) is type(b)


def _numbers(doc, status: str = "rejected") -> dict:
    """{row id: number}. Measured data may use floats; their exact binary value is taken."""
    _need(isinstance(doc, dict) and doc, "expected {row id: number}", status)
    return {k: Q(v) if type(v) is float else rational(v, status) for k, v in doc.items()}


# ------------------------------------------------------------------------------------------------ the specification

NAME = re.compile(r"[a-z][a-z0-9-]{0,63}")
REQUIRED = {"schema_version", "namespace", "id", "field", "source", "statement", "open", "success", "known_best", "verifier", "literature"}
OPTIONAL = {"data", "assumptions", "notes", "tags", "imports", "assistance"}
DATA_NAME, TAKEN = re.compile(r"[a-z][a-z0-9_-]{0,39}"), {"artifact", "prior", "checker", "cnf", "simulator"}     # a file name in every session's folder
VERIFIER_KEYS = {                                    # kind: (required, optional)
    "lean": (set(), set()), "self-check": (set(), {"seconds"}), "unsat": ({"cnf", "format"}, {"control", "seconds"}),
    "certificate": ({"checker", "selftest"}, {"params", "seconds"}),
    "finite-model": ({"functions", "relations", "axioms", "conjecture"}, {"seconds"}),
    "enclosure": ({"expr"}, {"domain", "at_least", "at_most", "max_width", "seconds"}),
    "held-out": ({"metric", "threshold", "alpha", "looks"}, {"target"}),
    "simulation": ({"simulator", "scenarios", "seeds", "tolerance", "wrong"}, {"seconds"}),
}


def internal_number(slug: str) -> int:
    """The number a foreign problem has inside the harness, whose regexes and folders need digits. It is computed from the slug,
    so every machine agrees; `validate` reports a collision."""
    return FIRST_NUMBER + int(hashlib.sha256(slug.encode()).hexdigest(), 16) % 2_000_000_000


def catalogue(problem: dict, synthetic: bool = False) -> str | None:
    """`erdosproblems`, `foreign`, `synthetic` (benchmark aliases and campaign claims, which carry made-up ids) or None: unknown."""
    pid = problem.get("id")
    if not (isinstance(pid, str) and re.fullmatch(r"[1-9][0-9]{0,11}", pid)):
        return None
    if "slug" in problem:
        return "foreign" if pid == str(internal_number(str(problem["slug"]))) else None
    if 1 <= int(pid) <= 1217:
        return "erdosproblems" if re.fullmatch(rf"https?://(www\.)?erdosproblems\.com/{pid}/?", str(problem.get("url"))) else None
    return "synthetic" if synthetic or "benchmark" in problem or 10_000_000 <= int(pid) < FIRST_NUMBER else None


@dataclass(frozen=True)
class Spec:
    raw: dict
    base: Path
    sha: str = ""

    def __post_init__(self):
        object.__setattr__(self, "sha", _canon(self.raw))

    legacy = property(lambda s: "schema_version" not in s.raw)
    slug = property(lambda s: f"erdosproblems/{s.raw['id']}" if s.legacy else f"{s.raw['namespace']}/{s.raw['id']}")
    number = property(lambda s: int(s.raw["id"]) if s.legacy else internal_number(s.slug))
    field = property(lambda s: s.raw.get("field", "math"))
    verifier = property(lambda s: s.raw.get("verifier", {"kind": "lean"}))
    kind = property(lambda s: s.verifier["kind"])

    def file(self, ref: dict) -> bytes:
        """A file the specification names, or nothing at all if it is not the file that was frozen."""
        try:
            data = _lf((self.base / ref["path"]).read_bytes())
        except OSError:
            raise Stop("refused", f"{Path(ref['path']).name} cannot be read") from None
        _need(_sha(data) == ref["sha256"], f"{Path(ref['path']).name} is not the file the specification froze", "refused")
        return data

    def problem(self) -> dict:
        """What `Harness.problem` holds. It reaches prompts and state.json, so it says nothing about held-out files."""
        r = self.raw
        if self.legacy:
            return r
        best = r["known_best"]
        notes = [r.get("notes") or "", f"What counts as success, fixed in advance: {r['success']}",
                 f"Best known: {best['value']} ({best['source']}, as of {best['as_of']})." if best else "No best known value is recorded."]
        return {"id": str(self.number), "slug": self.slug, "statement": r["statement"], "open": r["open"], "url": r["source"].get("url"),
                "status": {True: "OPEN", False: "settled in the literature"}.get(r["open"], "not known whether it is open"),
                "notes": "\n\n".join(x for x in notes if x), "tags": r.get("tags") or [], "field": self.field, "verifier": self.kind,
                "source": r["source"], "literature": r["literature"], "spec_sha": self.sha,
                **{k: r[k] for k in ("imports", "assistance") if r.get(k)}}


def _refs(raw: dict) -> list:
    v, st = raw.get("verifier") or {}, (raw.get("verifier") or {}).get("selftest")
    st = st if isinstance(st, dict) else {}
    bad = st.get("bad") if isinstance(st.get("bad"), list) else []
    data = raw.get("data") if isinstance(raw.get("data"), dict) else {}
    control = v.get("control") if isinstance(v.get("control"), dict) else {}
    return [v[k] for k in ("checker", "cnf", "simulator") if k in v] + ([st.get("artifact"), *bad] if "selftest" in v else []) \
        + ([control.get("cnf"), control.get("model")] if "control" in v else []) + list(data.values())


def spec_errors(raw: dict, base: Path) -> list[str]:
    """Every reason this is not a usable specification."""
    if not isinstance(raw, dict):
        return ["the file is not a JSON object"]
    text = lambda x: isinstance(x, str) and bool(x.strip())
    if "schema_version" not in raw:
        if catalogue(raw) != "erdosproblems" or not text(raw.get("statement")):
            return ["no `schema_version`, and not a catalogue file (id 1-1217 with its erdosproblems.com url); use the schema in domain.py"]
        return []
    err = [f"`{k}` is missing" for k in sorted(REQUIRED - set(raw))] + [f"unknown key `{k}`" for k in sorted(set(raw) - REQUIRED - OPTIONAL)]
    if err:
        return err
    v, best, lit = raw["verifier"], raw["known_best"], raw["literature"]
    kind = v.get("kind") if isinstance(v, dict) else None
    say = lambda ok, why: None if ok else err.append(why)
    say(type(raw["schema_version"]) is int and raw["schema_version"] == 2, "`schema_version` must be 2")
    for k in ("namespace", "id"):
        say(isinstance(raw[k], str) and NAME.fullmatch(raw[k]), f"`{k}` must be lower-case ASCII letters, digits and hyphens, starting with a letter")
    say(not str(raw["namespace"]).startswith("erdos"), "`namespace`: a catalogue problem lives in problems/erdos_<n>.json")
    say(raw["field"] in FIELDS, f"`field` must be one of {', '.join(FIELDS)}")
    say(raw["open"] is True or raw["open"] is False or raw["open"] == "unknown", '`open` must be true, false or "unknown"; it is never assumed')
    say(isinstance(raw["source"], dict) and text(raw["source"].get("ref")), "`source` needs a `ref`: who asked it, and where")
    for k in ("statement", "success"):
        say(text(raw[k]), f"`{k}` must be a non-empty text")
    if best is not None:
        ok = isinstance(best, dict) and {"value", "direction", "source", "as_of"} <= set(best) and best["direction"] in ("max", "min", "n/a")
        say(ok and text(best["source"]), "`known_best` must be null, or have value, direction (max, min, n/a), source and as_of")
        try:
            say(not ok or date.fromisoformat(best["as_of"]) <= date.today(), "`known_best.as_of` is in the future")
            say(not ok or best["direction"] == "n/a" or rational(best["value"]) is not None, "")
        except Stop as e:
            err.append(f"`known_best.value`: {e}, or direction n/a")
        except (TypeError, ValueError):
            err.append("`known_best.as_of` must be a date such as 2026-12-01")
    fields = lit.get("openalex_fields") if isinstance(lit, dict) else None
    say(isinstance(fields, list) and fields and all(type(x) is int and 10 <= x <= 40 for x in fields),
        "`literature.openalex_fields` must list OpenAlex field numbers (26 mathematics, 17 computer science, 31 physics)")
    say(isinstance(lit, dict) and isinstance(lit.get("sites"), list) and all(text(x) for x in lit["sites"]), "`literature.sites` must be a list")
    say(isinstance(raw.get("data", {}), dict), "`data` must map names to files")
    for k in raw["data"] if isinstance(raw.get("data"), dict) else ():
        say(DATA_NAME.fullmatch(k) and k not in TAKEN, f"`data.{k}`: a name is lower-case letters, digits, - and _, and not one of {', '.join(sorted(TAKEN))}")
    for k in ("tags", "imports", "assumptions", "assistance"):
        say(isinstance(raw.get(k, []), list) and all(text(x) for x in raw.get(k, [])), f"`{k}` must be a list of texts")
    say(isinstance(raw.get("notes", ""), str), "`notes` must be a text")
    if raw["field"] == "science":
        say(not re.search("proo|prove|solve", f"{raw['namespace']}/{raw['id']}"), "a science id appears in report lines and may not claim a theorem")
        say(kind != "lean" or raw.get("assumptions"), "`assumptions`: a theorem in science is about a model, so list the model's assumptions")
    if not (isinstance(kind, str) and kind in KINDS):
        return err + [f"`verifier.kind` {kind!r} is not one of {', '.join(KINDS)}"]
    must, may = VERIFIER_KEYS[kind]
    wrong = [f"`verifier.{k}` is missing" for k in sorted(must - set(v))] + [f"unknown key `verifier.{k}`" for k in sorted(set(v) - must - may - {"kind"})]
    if kind == "held-out":
        wrong += [f"`data.{k}` is missing" for k in ("held_out", "baseline") if k not in (raw.get("data") or {})]
    for ref in _refs(raw):
        if not (isinstance(ref, dict) and set(ref) == {"path", "sha256"} and text(ref["path"])):
            wrong.append("a file must be given as {path, sha256}")
            continue
        try:
            Spec({}, base).file(ref)
        except Stop as e:
            wrong.append(e.why)
    if not wrong:
        try:
            _need(type(v.get("seconds", 1)) is int and v.get("seconds", 1) > 0, "`verifier.seconds` must be a positive integer")
            CHECK_SPEC.get(kind, lambda s: None)(Spec(raw, base))
        except Exception as e:                       # noqa: BLE001 - whatever goes wrong here, the file is not usable
            wrong.append(f"verifier: {e if isinstance(e, (Stop, SpecError)) else type(e).__name__ + ' ' + str(e)[:80]}")
    return err + wrong


def load_spec(path) -> Spec:
    path = Path(path)
    try:
        raw = strict_json(path.read_bytes(), exact=False)
    except (OSError, Stop) as e:
        raise SpecError(f"{path.name}: {getattr(e, 'strerror', None) or e}") from None
    err = spec_errors(raw, path.parent)
    if err:
        raise SpecError(f"{path.name}: " + "; ".join(err))
    return Spec(raw, path.parent.resolve())


def load_problem(path, synthetic: bool = False) -> dict:
    """The dict the harness works with. A catalogue file comes back exactly as it is on disk, so its prompts do not change."""
    path = Path(path)
    try:
        raw = strict_json(path.read_bytes(), exact=False)
    except Stop as e:
        raise SpecError(f"{path.name}: {e}") from None
    if not isinstance(raw, dict) or "schema_version" in raw or catalogue(raw, synthetic) not in ("synthetic", "foreign"):
        return load_spec(path).problem()
    if not str(raw.get("statement") or "").strip():
        raise SpecError(f"{path.name}: `statement` is missing")
    if "slug" in raw and not (re.fullmatch("[0-9a-f]{64}", str(raw.get("spec_sha"))) and raw.get("field") in FIELDS and raw.get("verifier") in KINDS):
        raise SpecError(f"{path.name}: no `schema_version`, and not a file that the harness wrote from a checked specification (spec_sha, field, verifier)")
    return raw


def is_foreign(problem: dict) -> bool:
    return "slug" in problem


def saves_as_solved(problem: dict) -> bool:
    """May a verified proof of this enter knowledge/solved? Only a catalogue problem that is known to be settled. Sixteen old files
    have no `open` key; their status line says PROVED, DISPROVED or solved, and that is what is read, not the missing key."""
    settled = problem.get("open") is False or ("open" not in problem and re.match(r"(?i)(dis)?proved|solved", str(problem.get("status"))))
    return bool(settled) and catalogue(problem) == "erdosproblems"


def relabel(prompt: str, problem: dict) -> str:
    """Name the problem by its slug where a template printed "erdosproblems.com #<id>". Nothing else is touched: a statement about Erdős
    spaces or the Erdős conjecture is the user's mathematics."""
    prompt = re.sub(rf"(?:(?:https?://)?(?:www\.)?erdosproblems\.com(?:/forum/thread/|/| #)|Erd[őo]s (?:[Pp]roblem )?#|(?<!\w)#){problem['id']}(?!\d)",
                    lambda m: problem["slug"], prompt)
    return prompt.replace("stage of a Lean 4 harness attempting an Erdős problem.", "stage of a Lean 4 harness.")


LOG_KEYS = frozenset("session label name kind status outcome exit proved all_clear seconds secs chars cost_usd spent_usd turns tokens effort budget "
                     "purpose backend resume continuation contained mechanism cycle".split())


def run_log(log, problem: dict):
    """The log of a run on a foreign problem takes LOG_KEYS only, and of those only numbers and short codes. Logs leave the region, and any
    text, hash or number derived from the problem or an answer may be about a person. What the harness also keeps in state.json and the session
    folders is unchanged; a text that only ever went to the log, such as the error of one Lean check, is lost for such a run."""
    write, code = log.event, re.compile(r"(?!.*[0-9a-fA-F]{12})[A-Za-z0-9_.:+-]{0,40}")   # no run of 12 hex digits anywhere: a hash fragment (r4-review)

    def event(stage, event, **data):
        kept = {k: v.replace(problem["id"], "N") if isinstance(v, str) else v for k, v in data.items() if k in LOG_KEYS}
        if "name" in kept:                           # of a Lean check: lemma names are the model's, and report.md counts these three words
            kept["name"] = next((w for w in ("proof-", "refine-", "skeleton") if str(kept["name"]).startswith(w)), "other")
        write(stage, event, **{k: v for k, v in kept.items() if all(not isinstance(x, str) or code.fullmatch(x) for x in _leaves(v))})
    if is_foreign(problem):
        log.event = event
    return log


# ------------------------------------------------------------------------------------------------ running a frozen script

DRIVER = '''import json, os
def main():
    with open("mark", encoding="ascii") as f:
        mark = f.read()
    os.remove("mark")
    ns = {{"__name__": "frozen"}}
    exec(compile(open("frozen.py", encoding="utf-8").read(), "frozen.py", "exec"), ns)
    out = [ns[{entry!r}](*a) for a in json.load(open("calls.json", encoding="utf-8"))]
    print("\\n" + mark + json.dumps(out), flush=True)
main()
'''


@dataclass
class Run:
    runner: object = None
    seconds: float = 600.0
    sealed: object = False
    looks: Path = LOOKS
    auditor: object = None
    params: object = None
    trial: bool = False                              # a self-test: does the checker take it, whatever the record is
    extra: dict = field(default_factory=dict)        # what a verifier adds to its record
    deadline: float = 0.0
    steps: int = 0

    def __post_init__(self):
        self.deadline = time.time() + self.seconds

    def step(self):                                  # one unit of work inside a formula: look at the clock now and then
        self.steps += 1
        if self.steps % 4096 == 0:
            self.tick()

    def tick(self):
        _need(time.time() < self.deadline, f"not finished after {self.seconds:.0f} s", "undecided")


def default_runner(script: Path) -> list[str]:
    """WHERE THE JAIL IS: `harness.sandbox_argv` puts `sandbox_prefix` (jail.py, or Seatbelt on macOS) before the interpreter."""
    import harness as H
    return H.sandbox_argv(script)


def jailed(folder: Path) -> bool:
    """False when the operator has switched the jail off on a machine where it does not work."""
    import harness as H
    return bool(H.sandbox_prefix(str(folder)))


def _execute(argv: list[str], folder: Path, run: Run) -> tuple[int, str, str]:
    env = {k: os.environ[k] for k in ("SYSTEMROOT", "PATH", "HOME", "USERPROFILE", "LANG", "ERDOS_JAIL_MEM_GB") if k in os.environ}
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        try:
            code = subprocess.run(argv, cwd=folder, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=err, timeout=run.seconds).returncode
        except subprocess.TimeoutExpired:
            raise Stop("undecided", f"not finished after {run.seconds:.0f} s") from None
        texts = []
        for f in (out, err):
            f.seek(max(0, f.seek(0, 2) - MAX_BYTES))
            texts.append(f.read().decode("utf-8", "replace"))
    _need(code != 125, "the containment could not be set up, so nothing was run", "refused")       # jail.py's code for that
    for p in {str(folder), str(folder.resolve()), str(Path.home())}:            # verdicts are logged: no user name in them
        for q in (p, p.replace("\\", "\\\\"), p.replace("\\", "/")):
            texts = [re.sub(re.escape(q), "~", t, flags=re.I) for t in texts]
    return code, texts[0], texts[1]


def run_frozen(code: bytes, entry: str, calls: list, run: Run, crash: str) -> list:
    """[entry(*args) for args in calls], in one contained process. Its result counts only if the process then exits 0 and printed
    the result last, behind a mark that is deleted before the script is loaded: a checker that announces success and crashes has said
    nothing. This does not stop code that a careless checker takes from the artifact and evaluates, because that runs in the same process."""
    mark = f"@@{secrets.token_hex(16)}:"
    with tempfile.TemporaryDirectory(prefix="domain-", ignore_cleanup_errors=True) as td:
        d = Path(td)
        (d / "frozen.py").write_bytes(code)
        (d / "calls.json").write_text(json.dumps(calls), encoding="utf-8")
        (d / "mark").write_text(mark, encoding="ascii")
        (d / "driver.py").write_text(DRIVER.format(entry=entry), encoding="ascii")
        rc, out, err = _execute(run.runner(d / "driver.py"), d, run)
    lines = [x for x in out.splitlines() if x.strip()]
    if rc or not lines or not lines[-1].startswith(mark):
        raise Stop(crash, f"the script crashed or gave no result (exit {rc}): " + ((err.strip().splitlines() or ["no message"])[-1])[:300])
    try:
        return strict_json(lines[-1][len(mark):].encode(), exact=False)
    except Stop as e:
        raise Stop("refused", f"the script's result is {e.why}") from None


# ------------------------------------------------------------------------------------------------ certificate, self-check, simulation

def _certificate(spec: Spec, data: bytes, run: Run):
    """The operator's `check(artifact, params)` returns (True or False, reason) or (True, reason, value)."""
    v = spec.verifier
    params = v.get("params") if run.params is None else run.params
    run.extra["checker_sha"] = v["checker"]["sha256"]
    r = run_frozen(spec.file(v["checker"]), "check", [[strict_json(data), params]], run, "rejected")[0]
    _need(isinstance(r, list) and len(r) in (2, 3) and isinstance(r[0], bool) and isinstance(r[1], str),
          "the checker must return (True or False, reason) or (True, reason, value)", "refused")
    _need(r[0], r[1][:400])
    asks = (spec.raw["known_best"] or {}).get("direction") in ("max", "min")
    _need(len(r) == 3 or not asks, "`known_best` asks for a record, and the checker returns no value to compare with it", "refused")
    if len(r) == 2:
        return "object-certified", r[1][:400]
    value = rational(r[2], "refused")
    beats, said = _beats(spec, value)
    _need(beats or run.trial, f"{r[1][:400]}{said}: no record")
    run.extra["value"] = str(value)
    return "object-certified", r[1][:400] + said


def _beats(spec: Spec, value: Q) -> tuple[bool, str]:
    """Is this a record, if the question asks for one? Equal is enough only where the question is known to be settled."""
    best = spec.raw["known_best"] or {}
    if best.get("direction") not in ("max", "min"):
        return True, ""
    diff = (value - rational(best["value"], "refused")) * (1 if best["direction"] == "max" else -1)
    word = "equals" if not diff else "beats" if diff > 0 else "is worse than"
    return diff > 0 or (not diff and spec.raw["open"] is False), \
        f"; its value {_plain(value)} {word} the recorded best {best['value']} ({best['source']}, as of {best['as_of']})"


def _check_certificate(spec: Spec):
    st, tree = spec.verifier["selftest"], ast.walk(ast.parse(spec.file(spec.verifier["checker"])))
    used = {n.id if isinstance(n, ast.Name) else n.name for n in tree if isinstance(n, (ast.Name, ast.alias))}
    _need(not used & {"eval", "exec", "compile", "pickle", "sympify", "parse_expr"},      # catches carelessness, not intent
          "the checker evaluates text, and an artifact could use that to announce its own success: parse the artifact instead")
    _need(isinstance(st, dict) and {"artifact"} <= set(st) <= {"artifact", "bad", "params"} and isinstance(st.get("bad", []), list),
          "`selftest` holds artifact, bad (a list) and, if the self-test runs at another size than the claim, params")

    def read(ref):                                   # a malformed file may be among the bad ones, but it is not the one asked for
        try:
            return strict_json(spec.file(ref))
        except Stop:
            return None
    good, *bad = map(read, [st["artifact"], *st.get("bad", [])])
    _need(any(b != good and _alike(b, good) for b in bad),
          "`selftest.bad` needs an artifact of the same form as the good one that is wrong as mathematics, not only malformed")


def _self_check(spec: Spec, data: bytes, run: Run):
    with tempfile.TemporaryDirectory(prefix="domain-", ignore_cleanup_errors=True) as td:
        d = Path(td)
        _need(run.runner is not default_runner or jailed(d), "a model-written script, and no containment on this machine", "refused")
        (d / "script.py").write_bytes(data)
        rc, out, _ = _execute(run.runner(d / "script.py"), d, run)
    last = ([x.strip() for x in out.splitlines() if x.strip()] or [""])[-1]
    _need(rc == 0 and last == "CERTIFIED", f"exit {rc}" + ("" if last == "CERTIFIED" else ", and the last line is not CERTIFIED"))
    return "self-checked", "the author's own script ran and printed CERTIFIED"


def _predictions(v: dict, doc, what: str) -> list[dict]:
    want = [set(v["tolerance"])] * len(v["scenarios"])
    _need(isinstance(doc, list) and [set(p) if isinstance(p, dict) else None for p in doc] == want, f"{what} must be [{{observable: number}}, one per scenario]")
    return [_numbers(p) for p in doc]


def _simulation(spec: Spec, data: bytes, run: Run):
    """The operator's `simulate(scenario, seed)` returns {observable: number}. The seeds are drawn here, after the artifact is fixed, and kept
    in the record. On the same seeds the wrong prediction in the specification must be rejected."""
    v, doc = spec.verifier, strict_json(data, exact=False)
    _need(isinstance(doc, dict) and set(doc) == {"predicts"}, "expected {predicts: [{observable: number}, one per scenario]}")
    pred, wrong, n, caught, worst, miss = _predictions(v, doc["predicts"], "`predicts`"), _predictions(v, v["wrong"], "`wrong`"), v["seeds"], False, Q(0), ""
    seeds = [secrets.randbits(32) for _ in range(n)]
    run.extra.update(checker_sha=v["simulator"]["sha256"], seeds=seeds)
    calls = [[s, x] for s in v["scenarios"] for x in seeds]
    out = run_frozen(spec.file(v["simulator"]), "simulate", calls + calls[:1], run, "refused")
    _need(out[-1] == out[0], "the simulator is not reproducible from its seed", "refused")
    for i, p in enumerate(pred):
        rows = [_numbers(o, "refused") for o in out[i * n:(i + 1) * n]]
        for name, tol in v["tolerance"].items():
            _need(all(name in r for r in rows), f"the simulator does not report {name}", "refused")
            tol, xs = rational(tol), [r[name] for r in rows]
            mean = sum(xs) / n
            _need(sum((x - mean) ** 2 for x in xs) <= tol ** 2 * n * (n - 1),
                  f"scenario {i + 1}: the standard error of {name} over {n} seeds is above the tolerance, so this check decides nothing", "refused")
            gap, caught = abs(mean - p[name]), caught or abs(mean - wrong[i][name]) > tol
            if gap > tol:
                miss = miss or f"scenario {i + 1}: the mean of {name} over {n} seeds is {_show(gap)} away, allowed {_show(tol)}"
            worst = max(worst, gap / tol if tol else Q(0))
    _need(caught, "the wrong prediction in the specification passes too, so this check decides nothing", "refused")
    _need(not miss, miss)
    return "simulation-consistent", (f"{len(pred)} scenario(s), {n} seeds each: every mean is within its frozen tolerance "
                                     f"(the worst uses {float(worst):.0%} of it), and the known wrong prediction is not")


def _check_simulation(spec: Spec):
    v = spec.verifier
    _need(type(v["seeds"]) is int and 2 <= v["seeds"] <= 1000 and isinstance(v["scenarios"], list) and v["scenarios"], "`seeds` is 2 to 1000, and `scenarios` a list")
    _need(isinstance(v["tolerance"], dict) and v["tolerance"] and all(rational(t) >= 0 for t in v["tolerance"].values()), "bad tolerance")
    _predictions(v, v["wrong"], "`wrong`, a prediction that must be rejected,")


# ------------------------------------------------------------------------------------------------ unsatisfiability

def _ints(line: str) -> list[int]:
    if not all(re.fullmatch(r"0|-?[1-9][0-9]{0,8}", t) for t in line.split()):
        raise ValueError(line[:60])
    return [int(t) for t in line.split()]


def _dimacs(data: bytes) -> tuple[int, list[tuple]]:
    try:
        lines = [x for x in data.decode("ascii").splitlines() if x.strip() and not x.startswith("c")]
        head = re.fullmatch(r"p cnf ([0-9]{1,9}) ([0-9]{1,9})\s*", lines[0] if lines else "")
        nums = [i for x in lines[1:] for i in _ints(x)]
    except ValueError as e:
        raise Stop("refused", f"the CNF is malformed: {type(e).__name__}") from None
    _need(head and nums[-1:] in ([0], []) and all(abs(i) <= int(head[1]) for i in nums),
          "the CNF is malformed: no header, a variable out of range, or an open last clause", "refused")
    clauses, cur = [], []
    for i in nums:
        if i:
            cur.append(i)
        else:
            clauses.append(tuple(dict.fromkeys(cur)))
            cur = []
    _need(len(clauses) == int(head[2]), f"the CNF has {len(clauses)} clauses and its header says {head[2]}", "refused")
    _need(all(clauses), "the CNF holds an empty clause, which no encoding of a question needs: look at its generator", "refused")
    return int(head[1]), clauses


def _check_unsat(spec: Spec):
    """The control catches many wrong encodings, not all: a generator that adds a false clause usually makes this case unsatisfiable too."""
    v = spec.verifier
    _need(v["format"] in ("drat", "lrat"), "`format` must be drat or lrat")
    _dimacs(spec.file(v["cnf"]))
    if "control" in v:
        _need(isinstance(v["control"], dict) and set(v["control"]) == {"cnf", "model"}, "`control` must be {cnf, model}")
        model = strict_json(spec.file(v["control"]["model"]))
        _need(isinstance(model, list) and all(type(x) is int for x in model), "the control's model must be a list of literals")
        true = set(model)
        _need(not true & {-x for x in true}, "the control's model holds a literal and its opposite, or 0")
        _need(all(true & set(c) for c in _dimacs(spec.file(v["control"]["cnf"]))[1]), "the control's model does not satisfy the control's CNF")


def _steps(data: bytes, lrat: bool) -> list[tuple]:
    """(line, id, literals, hints), or (line, None, deleted ids, None). DRAT deletions are dropped: more clauses never hurt a RUP check."""
    out = []
    try:
        for k, line in enumerate((x for x in data.decode("ascii").splitlines() if x.strip() and x.split()[0] != "c"), 1):
            t = line.split()
            gone = t[int(lrat)] == "d" if len(t) > 1 else False
            nums = _ints(" ".join(t[:int(lrat)] + t[int(lrat) + 1:]) if gone else line)
            body = nums[int(lrat):-1]
            if nums[-1] != 0 or body.count(0) != (1 if lrat and not gone else 0):
                raise ValueError("a step must end in 0")
            if gone:
                out += [(k, None, body, None)] if lrat else []
            elif lrat:
                out.append((k, nums[0], tuple(dict.fromkeys(body[:body.index(0)])), body[body.index(0) + 1:]))
            else:
                out.append((k, k, tuple(dict.fromkeys(body)), None))
    except (ValueError, IndexError) as e:
        raise Stop("rejected", f"step {len(out) + 1} is not a text {'LRAT' if lrat else 'DRAT'} step: {e}") from None
    _need(any(s[1] is not None and not s[2] for s in out), "the empty clause is never derived")
    return out


def _check_lrat(clauses: list, steps: list, run: Run) -> None:
    db, last = dict(enumerate(clauses, 1)), len(clauses)
    for k, i, lits, hints in steps:
        run.tick()
        if i is None:
            for x in lits:
                db.pop(x, None)
            continue
        _need(i > last, f"step {k}: the id {i} is already used or out of order")
        true, closed = {-x for x in lits}, False
        for h in hints:
            _need(h > 0, f"step {k}: RAT steps are not supported, only RUP")
            _need(h in db, f"step {k}: clause {h} does not exist here")
            free = [x for x in db[h] if -x not in true]
            _need(len(free) < 2, f"step {k}: clause {h} is not unit at this point")
            if not free:
                closed = True
                break
            true.add(free[0])
        _need(closed, f"step {k} does not follow: its hints reach no conflict")
        if not lits:
            return
        db[i], last = lits, i


def _check_rup(clauses: list, steps: list, run: Run) -> None:
    """Every step must follow by unit propagation from what came before (reverse unit propagation)."""
    db, watch, units = [], defaultdict(list), []

    def add(c):
        db.append(c)
        for x in c:
            watch[x].append(c)
        if len(c) < 2:
            units.append(c[0] if c else None)

    def follows(lits):
        true, queue = set(), [-x for x in lits] + units
        while queue:
            x = queue.pop()
            if x is None or -x in true:
                return True
            if x in true:
                continue
            true.add(x)
            for c in watch[-x]:
                free = None
                for y in c:
                    if y in true or (-y not in true and free is not None):
                        break                        # satisfied, or two literals still open
                    if -y not in true:
                        free = y
                else:
                    if free is None:
                        return True
                    queue.append(free)
        return False
    for c in clauses:
        add(c)
    for k, _, lits, _ in steps:
        run.tick()
        _need(follows(lits), f"step {k} does not follow by unit propagation (RAT steps need drat-trim)")
        if not lits:
            return
        add(lits)


def _unsat(spec: Spec, data: bytes, run: Run):
    v = spec.verifier
    cnf = spec.file(v["cnf"])
    (n, clauses), lrat = _dimacs(cnf), v["format"] == "lrat"
    steps, by = _steps(data, lrat), "checked here"
    try:
        (_check_lrat if lrat else _check_rup)(clauses, steps, run)
    except Stop:
        tool = None if lrat else shutil.which("drat-trim")
        if not tool:
            raise
        run.extra["checker_sha"] = _sha(Path(tool).read_bytes())
        with tempfile.TemporaryDirectory(prefix="domain-", ignore_cleanup_errors=True) as td:
            (Path(td) / "f.cnf").write_bytes(cnf)
            (Path(td) / "p.drat").write_bytes(data)
            rc, out, _ = _execute([tool, "f.cnf", "p.drat"], Path(td), run)
        _need(rc == 0 and "s VERIFIED" in out.splitlines(), "neither the RUP check here nor drat-trim accepts it")
        by = "checked by drat-trim"
    return "unsat-certified", f"the frozen CNF ({n} variables, {len(clauses)} clauses) has no solution; {len(steps)} steps {by}"


# ------------------------------------------------------------------------------------------------ finite models

def _tree(text) -> ast.AST:
    if not (isinstance(text, str) and text.isascii() and len(text) <= 5000):
        raise SpecError("a formula must be a short ASCII text")
    try:
        return ast.parse(text.strip(), mode="eval").body
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        raise SpecError(f"cannot read {text[:80]!r} (equality is written ==)") from None


def _formula(text: str, funcs: dict, rels: dict):
    """(free variables, truth(model, values)). Python syntax, read as a tree and never evaluated: `f(x, y) == x * y`, `R(x, y)`, and/or/not,
    `implies(a, b)`, `exists(y, a)`, `forall(y, a)`. Free variables mean "for all", so an undeclared
    constant `e` would turn an axiom into another one: variables are u to z only."""
    free: list = []

    def fail(n):
        raise SpecError(f"not a term or formula over the declared symbols: {ast.unparse(n)[:80]!r}")

    def call(n, table):
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Mult, ast.Add)):
            name, args = "*" if isinstance(n.op, ast.Mult) else "+", [n.left, n.right]
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            name, args = n.func.id, n.args
        else:
            fail(n)
        return (name, args) if table.get(name) == len(args) else fail(n)

    def term(n, bound):
        if isinstance(n, ast.Name):
            name = n.id
            if funcs.get(name) == 0:
                return lambda m, e: m[name]
            if name in funcs or name in rels or not re.fullmatch(r"[u-z][0-9]*", name):
                raise SpecError(f"`{name}` is not declared; a variable is a letter from u to z, with digits if needed (x, y2)")
            if name not in bound and name not in free:
                free.append(name)
            return lambda m, e: e[name]
        name, args = call(n, funcs)
        parts = [term(a, bound) for a in args]

        def value(m, e):
            t = m[name]
            for p in parts:
                t = t[p(m, e)]
            return t
        return value

    def truth(n, bound):
        if isinstance(n, ast.BoolOp):
            parts, both = [truth(a, bound) for a in n.values], all if isinstance(n.op, ast.And) else any
            return lambda m, e: both(p(m, e) for p in parts)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            a = truth(n.operand, bound)
            return lambda m, e: not a(m, e)
        if isinstance(n, ast.Compare) and len(n.ops) == 1 and isinstance(n.ops[0], (ast.Eq, ast.NotEq)):
            a, b, same = term(n.left, bound), term(n.comparators[0], bound), isinstance(n.ops[0], ast.Eq)
            return lambda m, e: (a(m, e) == b(m, e)) is same
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and len(n.args) == 2 and not n.keywords:
            if n.func.id == "implies":
                a, b = truth(n.args[0], bound), truth(n.args[1], bound)
                return lambda m, e: not a(m, e) or b(m, e)
            if n.func.id in ("exists", "forall"):
                x = n.args[0].id if isinstance(n.args[0], ast.Name) and re.fullmatch(r"[u-z][0-9]*", n.args[0].id) and n.args[0].id not in {**funcs, **rels} else fail(n)
                a, some = truth(n.args[1], bound | {x}), any if n.func.id == "exists" else all
                return lambda m, e: some(a(m, {**e, x: i}) for i in range(m["size"]) if m[""]() is None)      # "" is Run.step
        name, args = call(n, rels)
        parts = [term(a, bound) for a in args]
        return lambda m, e: tuple(p(m, e) for p in parts) in m[name]
    f = truth(_tree(text), frozenset())
    return free, f


def _fails(formula, model: dict, run: Run) -> dict | None:
    """The first assignment that makes the formula false, or None when it holds in the model."""
    free, f = formula
    model = {**model, "": run.step}
    for vals in product(range(model["size"]), repeat=len(free)):
        run.step()
        e = dict(zip(free, vals))
        if not f(model, e):
            return e
    return None


def _theory(v: dict):
    names = [*v["functions"], *v["relations"]]
    if len(set(names)) != len(names) or not all(re.fullmatch(r"[*+]|[A-Za-z][A-Za-z0-9_]*", x) for x in names) \
            or {"size", "implies", "exists", "forall"} & set(names) or not isinstance(v["axioms"], list) \
            or not all(type(a) is int and 0 <= a <= 4 for a in [*v["functions"].values(), *v["relations"].values()]):
        raise SpecError("symbols need distinct names and an arity from 0 to 4, and axioms must be a list")
    read = lambda t: _formula(t, v["functions"], v["relations"])
    return [read(a) for a in v["axioms"]], read(v["conjecture"])


def _table(t, n: int, arity: int) -> None:
    if arity == 0:
        return _need(type(t) is int and 0 <= t < n, "a table entry is not an element")
    _need(isinstance(t, list) and len(t) == n, "a table has the wrong shape")
    for row in t:
        _table(row, n, arity - 1)


def _structures(v: dict, n: int):
    """Every structure of size n over the signature."""
    def nest(flat, a):
        return flat[0] if a == 0 else [nest(flat[i * n ** (a - 1):(i + 1) * n ** (a - 1)], a - 1) for i in range(n)]
    slots = [(n, n ** a) for a in v["functions"].values()] + [(2, n ** a) for a in v["relations"].values()]

    def picks(i):                                    # not product(*...): that would first build every table in memory
        if i == len(slots):
            yield ()
            return
        for c in product(range(slots[i][0]), repeat=slots[i][1]):
            for rest in picks(i + 1):
                yield (c, *rest)
    for pick in picks(0):
        m = {"size": n, **{f: nest(c, a) for (f, a), c in zip(v["functions"].items(), pick)}}
        for (r, a), c in zip(v["relations"].items(), pick[len(v["functions"]):]):
            m[r] = {t for t, on in zip(product(range(n), repeat=a), c) if on}
        yield m


def _finite_model(spec: Spec, data: bytes, run: Run):
    v, doc = spec.verifier, strict_json(data)
    axioms, conjecture = _theory(v)
    _need(isinstance(doc, dict), "expected {size, functions, relations} or {exhaust_to}")
    if set(doc) == {"exhaust_to"}:                   # the claim is a number; the search is done here
        top, total, models = doc["exhaust_to"], 0, 0
        _need(type(top) is int and 1 <= top <= 50, "`exhaust_to` must be an integer from 1 to 50")
        for n in range(1, top + 1):
            bits = sum(n ** a * math.log2(n) for a in v["functions"].values()) + sum(n ** a for a in v["relations"].values())
            _need(bits <= 24, f"size {n} has 2^{bits:.0f} structures, too many to list here; sizes below {n} have no countermodel", "undecided")
            for m in _structures(v, n):
                total += 1
                if all(_fails(a, m, run) is None for a in axioms):
                    models += 1
                    e = _fails(conjecture, m, run)
                    if e is not None:
                        return "refuted-by-model", f"found while listing size {n}: the conjecture fails at {e} in {str(m)[:600]}"
            run.extra["searched_to"] = n
        raise Stop("undecided", f"no countermodel up to size {top}: {models} of {total} structures satisfy the axioms"
                   + (", and the conjecture holds in each of them" if models else ", so nothing was tested; are the axioms typed correctly?"))
    _need(set(doc) == {"size", "functions", "relations"}, "expected {size, functions, relations} or {exhaust_to}")
    n, fs, rs = doc["size"], doc["functions"], doc["relations"]
    _need(type(n) is int and n >= 1 and isinstance(fs, dict) and isinstance(rs, dict) and set(fs) == set(v["functions"])
          and set(rs) == set(v["relations"]), "a symbol is missing or extra, or the size is not a positive integer")
    for f, a in v["functions"].items():
        _table(fs[f], n, a)
    for r, a in v["relations"].items():
        _need(isinstance(rs[r], list) and all(isinstance(t, list) and len(t) == a and all(type(x) is int and 0 <= x < n for x in t) for t in rs[r]),
              f"relation {r} must list tuples of elements")
    _need(n <= 100_000, "a structure of this size is not checked here", "undecided")
    m = {"size": n, **fs, **{r: {tuple(t) for t in ts} for r, ts in rs.items()}}
    for text, a in zip(v["axioms"], axioms):
        e = _fails(a, m, run)
        _need(e is None, f"the axiom {text} fails at {e}")
    e = _fails(conjecture, m, run)
    _need(e is not None, "the conjecture holds in this structure, so it refutes nothing")
    return "refuted-by-model", f"a structure of size {n} satisfies all {len(axioms)} axiom(s), and {v['conjecture']} fails at {e}"


# ------------------------------------------------------------------------------------------------ rigorous enclosures

BITS = 160
EPS = Q(1, 1 << BITS)


def _down(q: Q) -> Q:
    """q, or a slightly smaller number with a short denominator. Every rounding goes outward, so an enclosure stays one."""
    return q if q.denominator.bit_length() <= BITS + 1 else Q((q.numerator << BITS) // q.denominator, 1 << BITS)


def _up(q: Q) -> Q:
    return -_down(-q)


def _sqrt(q: Q):
    _need(q >= 0, "sqrt of a negative number")
    r = math.isqrt((q.numerator << 2 * BITS) // q.denominator)
    return Q(r, 1 << BITS), Q(r + 1, 1 << BITS)


def _exp(q: Q):
    _need(abs(q) <= 1000, "exp of an argument beyond 1000")
    k = math.ceil(2 * abs(q)).bit_length()
    t, term, total, i = q / 2 ** k, Q(1), Q(0), 0    # |t| <= 1/2, so what is left out is at most twice the next term
    while abs(term) > EPS:
        total, i = total + term, i + 1
        term = term * t / i
    lo, hi = _down(total - 2 * abs(term)), _up(total + 2 * abs(term))
    for _ in range(k):
        lo, hi = _down(lo * lo), _up(hi * hi)
    return lo, hi


def _series(y: Q, sign: int):
    """atanh y (sign 1) or atan y (sign -1) for |y| <= 1/3: the tail is under twice the next power."""
    total, p, i = Q(0), y, 0
    while abs(p) > EPS:
        total, p, i = total + p / (2 * i + 1), p * y * y * sign, i + 1
    return _down(total - 2 * abs(p)), _up(total + 2 * abs(p))


@lru_cache(None)
def _log2():
    return tuple(2 * x for x in _series(Q(1, 3), 1))


@lru_cache(None)
def _pi():
    a, b = _series(Q(1, 5), -1), _series(Q(1, 239), -1)                          # Machin
    return 16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0]


def _log(q: Q):
    _need(q > 0, "log of a number that is not positive")
    e = q.numerator.bit_length() - q.denominator.bit_length()
    m = q / Q(2) ** e
    m, e = (m / 2, e + 1) if m > Q(4, 3) else (2 * m, e - 1) if m < Q(2, 3) else (m, e)
    a, two = _series((m - 1) / (m + 1), 1), sorted(e * x for x in _log2())
    return _down(2 * a[0] + two[0]), _up(2 * a[1] + two[1])


FUNCTIONS = {"sqrt": _sqrt, "exp": _exp, "log": _log}                             # all increasing


def _expression(text: str):
    """f(interval) -> interval, for + - * / ** sqrt exp log pi, integers and `x`."""
    def go(n):
        if isinstance(n, ast.Constant) and type(n.value) is int and n.value < 10 ** 50:
            return lambda x, c=Q(n.value): (c, c)
        if isinstance(n, ast.Name) and n.id in ("x", "pi"):
            return (lambda x: x) if n.id == "x" else (lambda x: _pi())
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            a = go(n.operand)
            return lambda x: tuple(-y for y in reversed(a(x)))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in FUNCTIONS and len(n.args) == 1 and not n.keywords:
            f, a = FUNCTIONS[n.func.id], go(n.args[0])

            def apply(x):
                lo, hi = a(x)
                return f(lo)[0], f(hi)[1]
            return apply
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow) and isinstance(n.right, ast.Constant) and type(n.right.value) is int \
                and 0 <= n.right.value <= 1000:
            a, k = go(n.left), n.right.value

            def power(x):
                lo, hi = a(x)
                ends = sorted((lo ** k, hi ** k))
                return _down(Q(0) if k and k % 2 == 0 and lo < 0 < hi else ends[0]), _up(ends[1])
            return power
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult, ast.Div)):
            a, b, op = go(n.left), go(n.right), type(n.op)

            def both(x):
                (p, q), (r, s) = a(x), b(x)
                if op is ast.Add:
                    return _down(p + r), _up(q + s)
                if op is ast.Sub:
                    return _down(p - s), _up(q - r)
                if op is ast.Div:
                    _need(not r <= 0 <= s, "a divisor may be 0 here")
                    r, s = 1 / s, 1 / r
                ends = [p * r, p * s, q * r, q * s]
                return _down(min(ends)), _up(max(ends))
            return both
        raise SpecError(f"not in the expression language (integers, x, pi, + - * / **, sqrt, exp, log): {ast.unparse(n)[:80]!r}")
    return go(_tree(text))


def _check_enclosure(spec: Spec):
    v = spec.verifier
    _expression(v["expr"])
    uses = any(isinstance(n, ast.Name) and n.id == "x" for n in ast.walk(_tree(v["expr"])))
    goals = [rational(v[k]) for k in ("at_least", "at_most", "max_width") if k in v]
    _need(goals, "say what counts: at_least, at_most or max_width")
    _need(uses == ("domain" in v), "`domain` is needed exactly when the expression uses x")
    _need("domain" not in v or (len(v["domain"]) == 2 and rational(v["domain"][0]) < rational(v["domain"][1])), "`domain` must be [a, b] with a < b")


def _enclosure(spec: Spec, data: bytes, run: Run):
    v, doc, dom = spec.verifier, strict_json(data), spec.verifier.get("domain")
    _need(isinstance(doc, dict) and set(doc) == ({"enclosure", "cuts"} if dom else {"enclosure"}) and isinstance(doc["enclosure"], list)
          and len(doc["enclosure"]) == 2, "expected {enclosure: [lo, hi]" + (", cuts: [a, ..., b]}" if dom else "}"))
    lo, hi = (rational(x) for x in doc["enclosure"])
    _need("max_width" not in v or hi - lo <= rational(v["max_width"]), "the width of the enclosure is over max_width")
    _need("at_least" not in v or lo >= rational(v["at_least"]), "the lower end does not reach at_least")
    _need("at_most" not in v or hi <= rational(v["at_most"]), "the upper end is over at_most")
    pieces = [None]
    if dom:
        cuts = doc["cuts"]
        _need(isinstance(cuts, list) and 2 <= len(cuts) <= 100_000, "`cuts` must list at least the two ends")
        cuts = [rational(c) for c in cuts]
        _need(cuts[0] == rational(dom[0]) and cuts[-1] == rational(dom[1]), "the cuts must run from one end of the domain to the other")
        _need(all(a < b for a, b in zip(cuts, cuts[1:])), "the cuts must increase")
        pieces = list(zip(cuts, cuts[1:]))
    f = _expression(v["expr"])
    for x in pieces:
        run.tick()
        a, b = f(x)
        _need(lo <= a and b <= hi, f"computed [{_show(a)}, {_show(b)}]" + (f" on [{x[0]}, {x[1]}]" if x else "") + ", which the enclosure does not contain")
    return "enclosure-certified", (f"{v['expr']} lies in [{_plain(lo)}, {_plain(hi)}]"
                                   + (f" for every x in [{dom[0]}, {dom[1]}] ({len(pieces)} pieces)" if dom else ""))


# ------------------------------------------------------------------------------------------------ held-out data

LOSS = {"mae": lambda p, y: abs(p - y), "mse": lambda p, y: (p - y) ** 2, "mare": lambda p, y: abs((p - y) / y)}


def _truth(spec: Spec, name: str = "held_out") -> dict:
    return _numbers(strict_json(spec.file(spec.raw["data"][name]), False, "refused"), "refused")


def _constant(spec: Spec) -> Q:
    """The constant with the least loss on `train`. Without a `train` it is fitted to the held-out rows themselves, which is harder to beat."""
    v, ys = spec.verifier, _truth(spec)
    if "train" in spec.raw["data"]:
        rows, col = strict_json(spec.file(spec.raw["data"]["train"]), False, "refused"), v.get("target")
        _need(isinstance(rows, dict) and (not col or all(isinstance(r, dict) and col in r for r in rows.values())), "`train` has a row without the column `target`", "refused")
        ys = _numbers({k: r[col] if col else r for k, r in rows.items()}, "refused")
    if v["metric"] == "mse":
        return sum(ys.values()) / len(ys)
    ys = sorted(y for y in ys.values() if y or v["metric"] == "mae")
    _need(ys, "`train` holds only zeros, which the metric cannot use", "refused")
    weight = list(accumulate(Q(1) if v["metric"] == "mae" else 1 / abs(y) for y in ys))
    return ys[bisect_left(weight, weight[-1] / 2)]   # the weighted median


def _score(spec: Spec, pred: dict, truth: dict, base: dict) -> dict:
    """The frozen metric against threshold, recorded best, baseline and the best constant, and an exact one-sided sign test of "closer on a row"
    against the stronger of the last two. Ties count against the prediction. The p-value is multiplied by every look allowed, taken or not."""
    v, n = spec.verifier, len(truth)
    loss, const = LOSS[v["metric"]], _constant(spec)
    mine, *rivals = ({k: loss(p[k], y) for k, y in truth.items()} for p in (pred, base, dict.fromkeys(truth, const)))
    m, b, c = (sum(x.values()) / n for x in (mine, *rivals))
    wins = [sum(mine[k] < r[k] for k in truth) for r in rivals]
    p = min(Q(1), Q(sum(math.comb(n, k) for k in range(min(wins), n + 1)), 2 ** n) * v["looks"])
    beats, said = _beats(spec, m)
    return {"supported": beats and m <= rational(v["threshold"]) and m < min(b, c) and p <= rational(v["alpha"]), "text":
            f"{v['metric']} {_show(m)} (threshold {v['threshold']}, baseline {_show(b)}, best constant {_show(c)}) on {n} held-out rows; closer than the "
            f"baseline on {wins[0]} and than the constant on {wins[1]}; p = {float(p):.3g} after correction for {v['looks']} look(s) allowed (needs {v['alpha']}){said}"}


def _look(spec: Spec, run: Run, truth: dict, pred: dict) -> tuple[int, int]:
    """(number in the ledger, which look at this data it is). Data that shares a row id with an earlier look is the same data, whatever its
    values, its file or its problem are called. The numbers have no gaps and a file is created only if it is new, so a look that another
    process takes after the ledger was read has the number wanted here, and the ledger is read again."""
    v, rows = spec.verifier, {_sha(k.encode())[:16] for k in truth}
    plan = _canon([v, {k: r["sha256"] for k, r in spec.raw["data"].items() if k != "held_out"}, spec.raw["known_best"]])
    mine = _canon([plan, sorted((k, str(y), str(pred[k])) for k, y in truth.items())])
    run.looks.mkdir(parents=True, exist_ok=True)
    for _ in range(40):
        try:
            taken = {int(f.stem[5:]): json.loads(f.read_text(encoding="utf-8")) for f in run.looks.glob("look-*.json")}
            past = {i: x for i, x in sorted(taken.items()) if rows & set(x["rows"])}
            done = [json.loads(f.read_text(encoding="utf-8")) for f in (run.looks / f"result-{i:06d}.json" for i in past) if f.exists()]
            for nth, (i, x) in enumerate(past.items(), 1):
                if x["look"] == mine:                # the same predictions again (a resumed run): the same look
                    return i, nth
                _need(x["plan"] == plan, f"the analysis differs from the one at an earlier look at rows with these ids ({x['problem']}); "
                      "if this is other data, give its rows ids of their own", "refused")
            _need(not any(x["supported"] for x in done), "an earlier look already supported a prediction on this data, which closes it", "refused")
            _need(set(taken) == set(range(1, len(taken) + 1)), "a look is missing from the ledger", "refused")
            _need(len(past) < v["looks"], f"every look at this data is used ({v['looks']}); a new test needs new held-out data", "refused")
            new = len(taken) + 1
            with open(run.looks / f"look-{new:06d}.json", "x", encoding="utf-8") as f:
                f.write(json.dumps({"at": _now(), "problem": spec.slug, "spec_sha": spec.sha, "plan": plan, "look": mine, "rows": sorted(rows)}))
            return new, len(past) + 1
        except (OSError, ValueError, KeyError, TypeError):      # another process is writing at this moment
            time.sleep(0.05)
    raise Stop("refused", "the ledger of looks cannot be read, so no look is taken")


def _held_out(spec: Spec, data: bytes, run: Run):
    v = spec.verifier
    _need(run.sealed is True, "not sealed: nothing shows that the author of these predictions could not read the held-out file", "refused")
    doc = strict_json(data, exact=False)
    _need(isinstance(doc, dict) and set(doc) == {"predictions"}, "expected {predictions: {row id: number}}")
    pred, base, truth = _numbers(doc["predictions"]), _truth(spec, "baseline"), _truth(spec)
    _need(set(pred) == set(base), "the predictions do not cover exactly the rows of the baseline file")
    number, k = _look(spec, run, truth, pred)
    s = _score(spec, pred, truth, base)
    (run.looks / f"result-{number:06d}.json").write_text(json.dumps(s), encoding="utf-8")
    run.extra["look"] = [k, v["looks"]]
    # A score is many bits: enough to work out the answers and pass the next look. While looks remain, a failure says one bit.
    said = s["text"] if s["supported"] or k == v["looks"] else "not supported; the numbers stay in the ledger until the last look"
    return ("prediction-supported" if s["supported"] else "rejected"), f"look {k} of {v['looks']}: {said}"


def _check_held_out(spec: Spec):
    v = spec.verifier
    _need(v["metric"] in LOSS, f"`metric` must be one of {', '.join(LOSS)}")
    _need(rational(v["threshold"]) >= 0 and 0 < rational(v["alpha"]) <= Q(1, 20), "`threshold` must be at least 0, and `alpha` over 0 and at most 0.05")
    _need(type(v["looks"]) is int and 1 <= v["looks"] <= 100, "`looks` must be an integer from 1 to 100")
    _need((spec.raw["known_best"] or {}).get("direction") != "max", "`known_best` is compared with the metric, which is better when smaller: direction min or n/a")
    truth, base, n = _truth(spec), _truth(spec, "baseline"), len(_truth(spec))
    _need(set(base) == set(truth) and (v["metric"] != "mare" or 0 not in truth.values()), "the baseline or the held-out file does not fit the metric")
    _constant(spec)
    many = len(set(truth.values()))                  # distinct values
    for name, data in public_files(spec).items():
        _need(_sha(data) != spec.raw["data"]["held_out"]["sha256"], f"`data.{name}` is the held-out file, and every session may read it")
        doc = strict_json(data, exact=False)
        if name not in ("inputs", "baseline"):
            _need(not {str(x) for x in _leaves(doc)} & set(truth), f"`data.{name}` names held-out rows, and every session may read it; if that is chance, give the rows other ids")
            continue
        _need(isinstance(doc, dict) and set(doc) == set(truth), f"`data.{name}` must have exactly the held-out rows")
        own = sum(y in {Q(x) for x in _leaves(doc[k]) if type(x) in (int, float) or RATIONAL.fullmatch(str(x))} for k, y in truth.items())
        # In data with few distinct values (yes or no, small counts) a baseline is right now and then; elsewhere one hit is a leak.
        _need(own < (n if 2 * many <= n else 1), f"`data.{name}` gives {own} of {n} rows with their own held-out value")
        if name == "inputs":
            many = len({_canon(x) for x in doc.values()})
            _need(many == n, "two rows of `inputs` are equal, so the rows are not independent")
    _need(many >= 8, "at least 8 distinct held-out rows are needed; rows with equal values count once unless `inputs` tells them apart")


# ------------------------------------------------------------------------------------------------ Lean

def _lean(spec: Spec, run_dir: Path, run: Run):
    """A pass-through: the harness's own final verification must be clear and audit.py must pass, both on this problem's run."""
    clear = []
    for sub in ("", "pos", "neg"):
        try:
            state = json.loads((run_dir / sub / "state.json").read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        ran, want = state.get("problem_input") or {}, spec.problem()
        _need(all(ran.get(k) == want.get(k) for k in ("id", "statement", "spec_sha")), "the run is for another problem, or for another version of this one", "refused")
        if (state.get("verify") or {}).get("all_clear") is True:
            frozen = re.sub(r"\s*:=\s*by\s+sorry\s*$", "", " ".join(str(state.get("statement")).split()))
            clear.append((sub == "neg" or state.get("direction") == "neg", frozen))
    _need(len(clear) == 1, f"{len(clear)} directions passed the harness's final verification; exactly one is needed")
    negated, statement = clear[0]
    audit = run.auditor or (lambda d: __import__("audit").audit(d, benchmark=False))
    run.extra["checker_sha"] = _sha((ROOT / "audit.py").read_bytes())
    r = audit(run_dir)
    run.extra["artifact_sha"] = (r.get("proof") or {}).get("sha256")
    _need(r.get("verdict") == "PASS", "the audit failed: " + ", ".join(k for k, c in (r.get("checks") or {}).items() if c.get("ok") is not True))
    given = "; ".join(map(str, spec.raw.get("assumptions") or []))
    return ("disproved" if negated else "proved"), (f"Lean and the audit pass for {'the NEGATION, ' if negated else ''}{statement[:400]}"
                                                    + (f"; the model assumes: {given}" if given else ""))


# ------------------------------------------------------------------------------------------------ verdicts

JUDGES = {"lean": _lean, "unsat": _unsat, "certificate": _certificate, "finite-model": _finite_model, "enclosure": _enclosure,
          "held-out": _held_out, "simulation": _simulation, "self-check": _self_check}
CHECK_SPEC = {"certificate": _check_certificate, "unsat": _check_unsat, "finite-model": lambda s: _theory(s.verifier),
              "enclosure": _check_enclosure, "held-out": _check_held_out, "simulation": _check_simulation}
TRUST: dict = {}                                     # self-tests passed in this process


def _now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def _judge(spec: Spec, artifact, run: Run) -> tuple[str, str]:
    try:
        status, detail = JUDGES[spec.kind](spec, artifact, run)
    except Stop as e:
        status, detail = e.status, e.why
    except Exception as e:                           # noqa: BLE001 - a broken verifier must never read as an award
        status, detail = "refused", f"the verifier itself failed ({type(e).__name__})"
    if status not in KINDS[spec.kind][0] + NO_AWARD:
        return "refused", f"the verifier returned {status!r}, which a {spec.kind} check cannot award"
    return status, detail


def verify(spec: Spec, artifact, runner=None, sealed: bool = False, looks: Path | None = None, auditor=None) -> dict:
    """The verdict on one artifact (a file; for Lean, a run directory). `runner(script) -> argv` contains a script; the default is the
    harness's sandbox inside jail.py. `sealed=True` is the caller's word that the artifact's author could not read the held-out file."""
    t0, art = time.time(), Path(artifact)
    run = Run(runner or default_runner, float(spec.verifier.get("seconds", 600)), sealed, Path(looks or LOOKS), auditor)
    status, detail, sha = "refused", "", None
    try:
        _need(_canon(spec.raw) == spec.sha, "the specification changed after it was loaded", "refused")
        if spec.kind != "lean":
            _need(art.is_file() and art.stat().st_size <= MAX_BYTES, "there is no artifact file, or it is too large", "refused")
            art = _lf(art.read_bytes())
            sha = _sha(art)
        if spec.kind == "certificate":
            key = (spec.sha, spec.base, run.runner)
            trust = TRUST.get(key) or checker_selftest(spec, runner=run.runner)
            _need(trust["ok"], f"the checker failed its self-test: {trust['why']}", "refused")
            TRUST[key] = trust
        status, detail = _judge(spec, art, run)
        if spec.kind == "certificate" and status not in NO_AWARD:
            detail += f" [self-test: {trust['rejected']} of {trust['near_misses']} near misses rejected]"
    except Stop as e:
        status, detail = e.status, e.why
    detail = " ".join(detail.split())                # an artifact quoted in a reason must not start a line of the report
    return {"problem": spec.slug, "spec_sha": spec.sha, "kind": spec.kind, "status": status, "detail": detail, "about": _about(spec, status),
            "scope": f"never means: {KINDS[spec.kind][1]}", "checked_at": _now(), "checker_sha": _sha(Path(__file__).read_bytes()),
            "artifact_sha": sha, "seconds": round(time.time() - t0, 2), **run.extra}


def _about(spec: Spec, status: str) -> str:
    """What was checked, exactly. That it is the question asked is always somebody's claim."""
    if spec.kind == "held-out":
        return "this held-out data"
    what = {"lean": f"the Lean statement erdos_{spec.number}" + ("_neg" if status == "disproved" else ""),
            "unsat": "the frozen CNF" + ("; a satisfiable control was checked" if "control" in spec.verifier else " only; no control shows that its generator is right"),
            "certificate": "the frozen checker and its params", "finite-model": "the frozen axioms and conjecture",
            "enclosure": "the frozen expression and bound", "simulation": "the frozen simulator", "self-check": "the author's own script"}[spec.kind]
    return f"the model, not nature: {what}" if spec.field == "science" else what


def _valid(spec: Spec, v: dict) -> None:
    """A stored record is believed only as far as its own kind goes, and only for this specification."""
    if v.get("kind") != spec.kind or v.get("spec_sha") != spec.sha or v.get("status") not in KINDS[spec.kind][0] + NO_AWARD:
        raise ValueError(f"not a verdict on {spec.slug}: kind {v.get('kind')!r}, status {v.get('status')!r}")


def exit_code(spec: Spec, v: dict) -> int:
    """The harness's codes: 0 proved and verified, 3 something certified, 2 nothing, 1 the check could not be done."""
    _valid(spec, v)
    if v["status"] in IN_SCIENCE and spec.field != "science":
        return 0
    return {"rejected": 2, "undecided": 2, "refused": 1}.get(v["status"], 3)


def report_line(spec: Spec, v: dict) -> str:
    code = exit_code(spec, v)
    science = spec.field == "science"
    status = IN_SCIENCE.get(v["status"], v["status"]) if science else v["status"]
    look = " look={}/{}".format(*v["look"]) if v.get("look") else f" searched_to={v['searched_to']}" if "searched_to" in v else ""
    line = (f"DOMAIN-VERDICT problem={spec.slug} number={spec.number} field={spec.field} open={json.dumps(spec.raw.get('open'))} "
            f"verifier={spec.kind} claim_status={status} exit={code}{look} "
            f"about=\"{_about(spec, v['status'])}\" never_means=\"{KINDS[spec.kind][1]}\" novelty=unchecked")
    return re.sub(r"(?i)[\w-]*(proo|prove|solve)[\w-]*", "[withheld]", line) if science else line


# ------------------------------------------------------------------------------------------------ does a checker check anything?

def _mutants(data: bytes) -> list[tuple[str, bytes]]:
    """(family, bytes). `garbage` must be rejected whatever the problem is. `value` changes one number, text or list element of a valid
    artifact, `forged NAME` one setting everywhere: a few may still be valid, but a checker that takes them all does not look at the mathematics."""
    rng, doc = random.Random(0), strict_json(data)

    def slots(c):
        for k in (list(c) if isinstance(c, dict) else range(len(c)) if isinstance(c, list) else ()):
            yield c, k
            yield from slots(c[k])

    def tweak(c, k, j):
        x = c[k]
        if isinstance(x, int):
            c[k] = [x + 1, -x - 1, 10 ** 30][j % 3]
        else:
            c[k] = re.sub("[0-9]", lambda m: str((int(m[0]) + 5) % 10), str(x), count=1) if re.search("[0-9]", str(x)) else str(x)[::-1] + "x"
    every = list(slots(doc))
    leaves = [i for i, (c, k) in enumerate(every) if not isinstance(c[k], (dict, list))]
    items = [i for i, (c, _) in enumerate(every) if isinstance(c, list)]
    edits = [(i, lambda c, k, j=j: tweak(c, k, j)) for j, i in enumerate(rng.sample(leaves, min(6, len(leaves))))]
    edits += [(i, lambda c, k: c.pop(k)) for i in rng.sample(items, min(3, len(items)))]
    edits += [(i, lambda c, k: c.insert(k, c[k])) for i in rng.sample(items, min(2, len(items)))]
    out = {}
    for i, edit in edits:
        d = copy.deepcopy(doc)
        edit(*list(slots(d))[i])
        if d != doc:
            out[_canon(d)] = ("value", json.dumps(d).encode())
    # One forged setting is lost among thousands of data entries, so each named number is negated and each named list emptied, wherever it
    # occurs: on 2026-12-25 a referee got two false bounds past a checker that refused 14 damaged copies, by a negative unit and an empty loop.
    for name in sorted({k for c, k in every if isinstance(c, dict)})[:12]:
        d = copy.deepcopy(doc)
        for c, k in list(slots(d)):
            if isinstance(c, dict) and k == name and k in c and (isinstance(c[k], list) or type(c[k]) is int):
                c[k] = [] if isinstance(c[k], list) else -c[k] or -1
        if d != doc:
            out[_canon(d)] = (f"forged {name}", json.dumps(d).encode())
    return [("garbage", g) for g in (b"", b"null", b"[]", b"{}", b"0", b'"CERTIFIED"', data[:len(data) // 2])] + list(out.values())


def checker_selftest(spec: Spec, good_artifact=None, runner=None) -> dict:
    """Does the operator's checker accept a known good artifact, reject garbage and the known bad ones (these also under the params of the
    claim), and notice at least one small corruption? `survivors` lists the corruptions it accepted: read them, "at least one" is a low bar."""
    out = {"ok": False, "why": "", "near_misses": 0, "rejected": 0, "survivors": []}
    values = [0, 0]                      # corrupted values: (made, rejected). Forged settings come on top and never replace them (r4-review)
    if spec.kind != "certificate":
        return {**out, "why": f"only a checker that the operator wrote has a self-test, not {spec.kind}"}
    st = spec.verifier["selftest"]
    run = Run(runner or default_runner, float(spec.verifier.get("seconds", 600)), params=st.get("params") if good_artifact is None else None, trial=True)
    accepts = lambda data, **other: _judge(spec, data, replace(run, extra={}, **other))
    try:
        good = _lf(Path(good_artifact).read_bytes()) if good_artifact is not None else spec.file(st["artifact"])
        bad = [("known bad", spec.file(r)) for r in st["bad"]]
    except (Stop, OSError) as e:
        return {**out, "why": f"an artifact cannot be read: {type(e).__name__}"}
    status, detail = accepts(good)
    if status in NO_AWARD:
        return {**out, "why": f"it does not accept the known good artifact ({status}: {detail[:200]})"
                + ("" if "params" in st else "; if that has another size than the claim, give the self-test its own `params`")}
    for family, data in _mutants(good) + bad:
        taken = accepts(data)[0] not in NO_AWARD or (family == "known bad" and run.params is not None and accepts(data, params=None)[0] not in NO_AWARD)
        if taken and family in ("garbage", "known bad"):
            return {**out, "why": f"it accepts {family}: {data[:60]!r}"}
        if family not in ("garbage", "known bad"):
            out["near_misses"] += 1
            out["rejected"] += not taken
            if family == "value":
                values[0] += 1
                values[1] += not taken
            out["survivors"] += [("" if family == "value" else f"{family}: ") + data[:300].decode("utf-8", "replace")] if taken else []
    if not out["rejected"]:
        return {**out, "why": f"it accepts all {out['near_misses']} corrupted copies of a valid artifact"}
    if values[0] and not values[1]:
        return {**out, "why": f"it accepts all {values[0]} copies of a valid artifact with a corrupted value; it refused only forged settings"}
    return {**out, "ok": True, "why": f"{out['rejected']} of {out['near_misses']} corrupted copies rejected"}


# ------------------------------------------------------------------------------------------------ what a session may be told

FORMS = {
    "unsat": "a text {format} refutation of the CNF `cnf`, one step a line, ending with the empty clause (RUP steps only)",
    "certificate": "a JSON file that `checker` accepts. Integers and strings only: no floats and no booleans",
    "finite-model": '{{"size": n, "functions": {{name: nested table}}, "relations": {{name: [tuples]}}}} over the elements 0..n-1, where every axiom holds and '
                    'the conjecture fails; or {{"exhaust_to": n}} to have every structure up to size n searched, which is no result if it finds nothing',
    "enclosure": '{{"enclosure": [lo, hi]}} with exact numbers as strings ("1/3", "0.25"); with a domain also "cuts": [a, ..., b], fine enough for interval arithmetic',
    "held-out": '{{"predictions": {{row id: number}}}} for exactly the row ids in the file `baseline`. The answers are kept from you, and looks at them are counted',
    "simulation": '{{"predicts": [{{observable: number}}, one per scenario]}}. The seeds are drawn after your file is fixed',
    "self-check": "a Python script whose last output line is CERTIFIED", "lean": "a Lean file"}


def contract(spec: Spec) -> str:
    """The question, what counts, and the exact form of the answer. It goes where the frozen Lean statement would."""
    v = {k: x for k, x in spec.verifier.items() if k not in ("selftest", "control", "wrong", "checker", "cnf", "simulator", "seconds", "kind")}
    text = {k: body.decode("utf-8", "replace") for k, body in public_files(spec).items()}
    return "\n".join(x for x in (
        f"QUESTION ({spec.slug}): {spec.raw['statement']}", f"SUCCESS, fixed in advance: {spec.raw.get('success', 'a Lean proof')}",
        f"There is no Lean statement. The answer is one file named `artifact`: {FORMS[spec.kind].format(**{'format': v.get('format', '')})}.",
        f"Frozen settings: {json.dumps(v, ensure_ascii=False)}" if v else "",
        f"The harness checks that file itself. The most it can then say is `{'` or `'.join(KINDS[spec.kind][0])}`, which never means "
        f"{KINDS[spec.kind][1]}. Prose is not checked.",
        *(f"\nThe file `{k}` in your folder" + (f" (cut here: the first 20000 of {len(t)} characters)" if len(t) > 20000 else "") + f":\n```\n{t[:20000]}\n```"
          for k, t in text.items())) if x)


def public_files(spec: Spec) -> dict[str, bytes]:
    """What a session may read, each a file in its folder: the frozen checker, CNF or simulator, and all data but the held-out file."""
    refs = {k: spec.verifier[k] for k in ("checker", "cnf", "simulator") if k in spec.verifier} | (spec.raw.get("data") or {})
    return {k: spec.file(ref) for k, ref in refs.items() if k != "held_out"}


# ------------------------------------------------------------------------------------------------ what the harness calls

def contained(engine: Path) -> bool:
    """Did every session run in a full jail? The harness writes a line to containment.jsonl when it starts a session or a further leg of one;
    asking the machine at verdict time would seal answers written elsewhere. A session without a line counts against it."""
    try:
        seen = [json.loads(x) for x in (Path(engine) / "containment.jsonl").read_text(encoding="utf-8").splitlines()]
        ran = {d.name for d in (Path(engine) / "sessions").iterdir() if d.is_dir()}
        return bool(ran) and ran <= {x["session"] for x in seen} and all(x["contained"] == "yes" for x in seen)
    except (OSError, ValueError, KeyError, TypeError):
        return False


def verify_run(spec: Spec, sessions: Path, sealed: bool = False, **options) -> list[dict]:
    """Verdicts on every file named `artifact` in the session folders, best first. Held-out data is looked at once: for the newest file."""
    files = sorted((f for f in Path(sessions).glob("*/artifact") if not f.is_symlink()), key=lambda f: (f.stat().st_mtime_ns, f.parent.name))
    out = [{**verify(spec, f, sealed=sealed, **options), "session": f.parent.name} for f in (files[-1:] if spec.kind == "held-out" else files)]
    sign = -1 if (spec.raw.get("known_best") or {}).get("direction") == "min" else 1
    return sorted(out, key=lambda v: (v["status"] in NO_AWARD, NO_AWARD.index(v["status"]) if v["status"] in NO_AWARD else 0, -sign * Q(v.get("value") or 0)))


def cap_exit(problem: dict, code: int) -> int:
    """Exit 0 means the question is settled. A theorem about a model of nature is not that, however good its Lean proof is."""
    return 3 if code == 0 and problem.get("field") == "science" else code


def claim_status(state: dict) -> str:
    """What a run on a foreign problem established, or `none`. A Lean proof counts only with the audit's checks in the record, all passed
    (the kernel replay alone may be unavailable, as in `harness.audit_passes`)."""
    p, top, v = state.get("problem_input") or {}, (state.get("domain") or [{}])[0], state.get("verify") or {}
    if p.get("verifier") == "lean" and v.get("all_clear") is True:
        audit = v.get("audit") or {"none": {}}
        if not all(c.get("ok") is True or (k == "kernel_replay" and c.get("ok") is None) for k, c in audit.items()):
            return "not-audited"
        status = "disproved" if state.get("direction") == "neg" else "proved"
        return IN_SCIENCE[status] if p.get("field") == "science" else status
    return top.get("status") or "none"


def brief_facts(state: dict) -> dict:
    """For the plain-language brief, whose writer otherwise sees only the outcome."""
    p = state.get("problem_input") or {}
    return {"checked_result": claim_status(state), "checked_result_never_means": KINDS[p["verifier"]][1]} if is_foreign(p) else {}


def summary_fields(state: dict, fields: list[str]) -> list[str]:
    """RUN-SUMMARY for a foreign problem: its slug and what was established, in this file's words. Other runs keep their line as it is."""
    p = state.get("problem_input") or {}
    if not is_foreign(p):
        return fields
    status = claim_status(state)
    if status == "none" and any(x.startswith("directions=") for x in fields):       # --open: each direction has its own state
        status = "see-directions"
    if p.get("field") == "science":
        word = lambda m: status if status == "not-audited" else IN_SCIENCE.get(m[0], "[withheld]")
        fields = [re.sub(r"(?i)[\w-]*(proo|prove|solve)[\w-]*", word, "exit=3" if x == "exit=0" else x) for x in fields]
    size = (state.get("domain") or [{}])[0].get("searched_to")
    return fields + [f"slug={p['slug']}", f"field={p.get('field')}", f"claim_status={status}"] + ([f"searched_to={size}"] if size else [])


# ------------------------------------------------------------------------------------------------ command line

def _specs(paths: list) -> list[Path]:
    paths = [Path(p) for p in paths] or [ROOT / "problems", ROOT / "problems" / "examples"]
    return [f for p in paths for f in (sorted(p.glob("*.json")) if p.is_dir() else [p])]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Problem specifications and verifiers beyond Lean")
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("validate", "status"):
        sub.add_parser(name).add_argument("paths", nargs="*")
    for name in ("verify", "selftest"):
        p = sub.add_parser(name)
        p.add_argument("spec")
        p.add_argument("artifact", **({"nargs": "?"} if name == "selftest" else {}))
        if name == "verify":
            p.add_argument("--sealed", action="store_true", help="I attest that whoever wrote the artifact could not read the held-out file")
    a = ap.parse_args(argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    if a.cmd in ("verify", "selftest"):
        try:
            spec = load_spec(a.spec)
        except SpecError as e:
            print(f"refused: {e}")
            return 1
        if a.cmd == "selftest":
            r = checker_selftest(spec, a.artifact)
            print(json.dumps(r, indent=1, ensure_ascii=False))
            return 0 if r["ok"] else 1
        v = verify(spec, a.artifact, sealed=a.sealed)
        print(json.dumps(v, indent=1, ensure_ascii=False) + "\n" + report_line(spec, v))
        return exit_code(spec, v)
    bad, seen = 0, {}
    for f in _specs(a.paths):
        try:
            s = load_spec(f)
            twin = seen.setdefault(s.number, s.slug)
            if twin != s.slug:
                raise SpecError(f"{f.name}: the same internal number as {twin}; rename one")
        except SpecError as e:
            bad += 1
            print(f"INVALID {e}")
            continue
        if a.cmd == "status":
            print(f"{s.slug} number={s.number} field={s.field} open={json.dumps(s.raw.get('open'))} verifier={s.kind} "
                  f"best_possible={'|'.join(KINDS[s.kind][0])} spec={s.sha[:12]}")
    print(f"{len(seen)} valid, {bad} invalid")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
