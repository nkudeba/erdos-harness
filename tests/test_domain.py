"""domain.py: a verdict never says more than its verifier can establish, and an artifact cannot talk its way to one."""
import argparse
import copy
import hashlib
import io
import json
import math
import os
import random
import shutil
import sys
import tempfile
import time
import unittest
from contextlib import redirect_stdout
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import domain as D

EX = D.ROOT / "problems" / "examples"
ART = EX / "artifacts"
SCIENCE_WORDS = ("proof", "prove", "solve")


def plain(script):
    """No containment: these scripts are the tests' own, and a jail per mutant would only make the suite slow."""
    return [sys.executable, "-I", str(script)]


def sha(b):
    return hashlib.sha256(b.replace(b"\r\n", b"\n")).hexdigest()


# distinct positive integers with no two equal differences (a Golomb ruler), as long as asked
CHECKER = '''
def check(doc, params):
    if not isinstance(doc, dict) or set(doc) != {"marks"} or not isinstance(doc["marks"], list):
        return False, "expected {marks: [...]}"
    m = doc["marks"]
    if any(type(x) is not int or x < 0 or x > params["length"] for x in m) or m != sorted(set(m)):
        return False, "marks must be increasing integers in range"
    if len(m) < params["marks"]:
        return False, "too few marks"
    d = [b - a for i, a in enumerate(m) for b in m[i + 1:]]
    if len(set(d)) != len(d):
        return False, "a difference repeats"
    return True, "a Golomb ruler", len(m)
'''


class Case(unittest.TestCase):
    ROWS = 8                                        # in the held-out fixture

    def setUp(self):
        td = tempfile.TemporaryDirectory()
        self.addCleanup(td.cleanup)
        self.d = Path(td.name)
        self.looks = self.d / "looks"

    def put(self, name, content):
        data = content if isinstance(content, bytes) else (content if isinstance(content, str) else json.dumps(content)).encode()
        (self.d / name).write_bytes(data)
        return {"path": name, "sha256": sha(data)}

    def raw(self, verifier, **over):
        return {"schema_version": 2, "namespace": "test", "id": "a-problem", "field": "math", "source": {"ref": "a test", "url": None},
                "statement": "Is it so?", "open": True, "success": "the checker accepts", "known_best": None, "verifier": verifier,
                "literature": {"openalex_fields": [26], "sites": ["arxiv.org"]}, **over}

    def spec(self, verifier, **over):
        self.put("spec.json", self.raw(verifier, **over))
        return D.load_spec(self.d / "spec.json")

    def verify(self, spec, artifact, **k):
        if not isinstance(artifact, Path):
            self.put("artifact", artifact)
            artifact = self.d / "artifact"
        return D.verify(spec, artifact, **{"runner": plain, "looks": self.looks, **k})

    def ruler(self, code=CHECKER, good=None, **over):
        good, bad = self.put("good.json", good or {"marks": [0, 1, 4, 6]}), self.put("wrong.json", {"marks": [0, 1, 2, 3]})
        return self.spec({"kind": "certificate", "checker": self.put("c.py", code), "params": {"length": 6, "marks": 4},
                          "selftest": {"artifact": good, "bad": [bad]}}, **over)

    def assertStatus(self, v, status, text=""):
        self.assertEqual(v["status"], status, v["detail"])
        self.assertIn(text, v["detail"])


class Specification(Case):
    def test_a_foreign_problem_gets_a_number_no_catalogue_or_campaign_uses(self):
        s = self.ruler()
        self.assertGreaterEqual(s.number, 20_000_000)
        self.assertLess(s.number, 2 ** 31)
        self.assertEqual(s.number, D.internal_number("test/a-problem"))              # the same on every machine
        p = s.problem()
        self.assertEqual((p["id"], p["slug"], p["open"]), (str(s.number), "test/a-problem", True))
        self.assertTrue(D.is_foreign(p))
        self.assertFalse(D.is_foreign({"id": "7", "url": "https://www.erdosproblems.com/7"}))
        self.assertFalse(D.saves_as_solved({**p, "open": False}))

    def test_ids_that_look_like_erdos_numbers_are_refused(self):
        good = self.ruler().raw
        for ns, i in (("test", "7"), ("test", "7_4"), ("test", "Knot"), ("test", "knot 7"), ("test", "\uff17a"), ("test", "a/b"), ("test", ""),
                      ("erdos", "a"), ("erdosproblems", "x"), ("test", "a\n"), ("7", "a"), ("test", 7), ("test", "../x")):
            with self.subTest(ns=ns, id=i), self.assertRaises(D.SpecError):
                self.put("bad.json", {**good, "namespace": ns, "id": i})
                D.load_spec(self.d / "bad.json")

    def test_every_error_is_named_and_open_is_never_defaulted(self):
        good = self.ruler().raw
        cases = [({"open": None}, "open"), ({"open": 1}, "open"), ({"open": "yes"}, "open"), ({"field": "physics"}, "field"),
                 ({"opne": True}, "opne"), ({"statement": " "}, "statement"), ({"known_best": {"value": 3}}, "known_best"),
                 ({"known_best": {"value": 3, "direction": "max", "source": "x", "as_of": "yesterday"}}, "as_of"),
                 ({"known_best": {"value": 3, "direction": "max", "source": "x", "as_of": "2999-01-01"}}, "future"),
                 ({"known_best": {"value": "about 3", "direction": "max", "source": "x", "as_of": "2026-12-01"}}, "known_best.value"),
                 ({"literature": {"openalex_fields": ["26"], "sites": []}}, "openalex_fields"), ({"success": ""}, "success"),
                 ({"schema_version": 3}, "schema_version"), ({"schema_version": True}, "schema_version"), ({"source": {}}, "source"),
                 ({"verifier": {"kind": "llm-judge"}}, "llm-judge"), ({"verifier": {"kind": "lean", "status": "proved"}}, "status")]
        for change, word in cases:
            with self.subTest(change=change), self.assertRaises(D.SpecError) as e:
                self.put("bad.json", {**good, **change})
                D.load_spec(self.d / "bad.json")
            self.assertIn(word, str(e.exception))
        for key in ("open", "known_best", "statement", "success", "verifier", "literature", "source", "field"):
            with self.subTest(missing=key), self.assertRaises(D.SpecError) as e:
                self.put("bad.json", {k: v for k, v in good.items() if k != key})
                D.load_spec(self.d / "bad.json")
            self.assertIn(key, str(e.exception))
        for state in (True, False, "unknown"):
            self.put("ok.json", {**good, "open": state})
            self.assertEqual(D.load_spec(self.d / "ok.json").raw["open"], state)

    def test_a_changed_or_missing_file_fails_validation(self):
        self.ruler()
        (self.d / "c.py").write_text(CHECKER + "\n# touched\n")
        with self.assertRaises(D.SpecError) as e:
            D.load_spec(self.d / "spec.json")
        self.assertIn("c.py", str(e.exception))
        (self.d / "c.py").unlink()
        with self.assertRaises(D.SpecError):
            D.load_spec(self.d / "spec.json")

    def test_a_windows_checkout_does_not_change_a_hash(self):
        s = self.ruler()
        (self.d / "c.py").write_bytes(CHECKER.replace("\n", "\r\n").encode())
        self.assertEqual(D.load_spec(self.d / "spec.json").sha, s.sha)

    def test_science_needs_assumptions_for_a_theorem_and_a_clean_id(self):
        with self.assertRaises(D.SpecError) as e:
            self.spec({"kind": "lean"}, field="science")
        self.assertIn("assumptions", str(e.exception))
        self.spec({"kind": "lean"}, field="science", assumptions=["nearest-neighbour coupling"])
        with self.assertRaises(D.SpecError):
            self.spec({"kind": "lean"}, field="science", assumptions=["x"], id="solved-ising")

    def test_every_existing_problem_file_loads_unchanged(self):
        files = sorted((D.ROOT / "problems").glob("erdos_*.json"))
        self.assertGreaterEqual(len(files), 45)
        for f in files:
            raw = json.loads(f.read_text(encoding="utf-8"))
            self.assertEqual(D.load_problem(f), raw)                    # byte-identical prompts need an identical dict
            s = D.load_spec(f)
            self.assertEqual((s.number, s.kind, s.slug), (int(raw["id"]), "lean", f"erdosproblems/{raw['id']}"))
            self.assertEqual(D.saves_as_solved(raw), not raw.get("open"))

    def test_anything_else_without_a_schema_is_refused(self):
        url = "https://www.erdosproblems.com/12"
        for raw in ({"id": "12", "statement": "s", "url": "https://knots.org/12"}, {"id": "7_4", "statement": "s", "url": url},
                    {"id": 12, "statement": "s", "url": url}, {"id": "13", "statement": "s", "url": url}, {"id": "9001", "statement": "s"},
                    {"id": "12", "statement": "s"}, {"id": "\u0661\u0662", "statement": "s", "url": url},
                    {"id": "12", "statement": "s", "url": "https://evil.org/?https://www.erdosproblems.com/12"},
                    {"id": "12", "statement": "", "url": url}, {"id": "20000001", "statement": "s"}):
            with self.subTest(raw=raw), self.assertRaises(D.SpecError):
                self.put("p.json", raw)
                D.load_problem(self.d / "p.json")

    def test_the_two_writers_of_synthetic_ids_still_work(self):
        for raw, flag in (({"id": "10012301", "statement": "s", "tags": [], "notes": "n"}, False),             # campaign claim runs
                          ({"id": "82251", "statement": "s", "benchmark": {"kind": "time-split"}}, False),
                          ({"id": "80317", "statement": "s", "tags": []}, True)):                             # masked deductive items
            self.put("p.json", raw)
            self.assertEqual(D.load_problem(self.d / "p.json", synthetic=flag), raw)
            self.assertFalse(D.saves_as_solved(raw))
        self.put("p.json", {"id": "12", "statement": "s"})
        with self.assertRaises(D.SpecError):
            D.load_problem(self.d / "p.json", synthetic=True)           # a synthetic id is never a catalogue number

    def test_the_harness_can_read_back_what_it_wrote(self):
        p = self.ruler().problem()
        self.put("problem.json", p)
        self.assertEqual(D.load_problem(self.d / "problem.json"), p)
        self.put("problem.json", {**p, "id": "7"})
        with self.assertRaises(D.SpecError):
            D.load_problem(self.d / "problem.json")

    def test_strict_json(self):
        bad = [b'{"a":1,"a":2}', b"NaN", b"[Infinity]", b"[-Infinity]", b"[1e999]", b"[1.5]", b"[true]", b"\xff", b"", b"\xef\xbb\xbf[1]",
               b"[" * 100000, b"[" + b"9" * 5000 + b"]", '["\\ud800"]'.encode(), "[\uff11]".encode(), b"[1] [2]", b"{'a':1}"]
        for data in bad:
            with self.subTest(data=data[:20]), self.assertRaises(D.Stop) as e:
                D.strict_json(data)
            self.assertEqual(e.exception.status, "rejected")
        self.assertEqual(D.strict_json(b'{"a":[1,null,"x"]}'), {"a": [1, None, "x"]})
        self.assertEqual(D.strict_json(b"[1.5,true]", exact=False), [1.5, True])
        for data in (b"[1e999]", b"NaN", b'{"a":1,"a":2}'):
            with self.assertRaises(D.Stop):
                D.strict_json(data, exact=False)

    def test_rationals(self):
        self.assertEqual([D.rational(x) for x in (3, "-2/6", "0.125", "7")], [3, Q(-1, 3), Q(1, 8), 7])
        for x in (True, None, "1/0", "\uff11", "1e3", " 1", "1\n", "1_000", "nan", "", [], "9" * 5000, float("nan"), float("inf"), 0.5):
            with self.subTest(x=str(x)[:10]), self.assertRaises(D.Stop):
                D.rational(x)


class Verdicts(Case):
    def test_the_award_table_is_exactly_the_agreed_one(self):
        self.assertEqual({k: v[0] for k, v in D.KINDS.items()}, {
            "lean": ("proved", "disproved"), "unsat": ("unsat-certified",), "certificate": ("object-certified",),
            "finite-model": ("refuted-by-model",), "enclosure": ("enclosure-certified",),
            "held-out": ("prediction-supported",), "simulation": ("simulation-consistent",), "self-check": ("self-checked",)})

    def test_only_lean_outside_science_can_exit_0(self):
        s = self.ruler()
        for kind, (awards, _) in D.KINDS.items():
            for field in D.FIELDS:
                spec = D.Spec({**s.raw, "field": field, "verifier": {**s.raw["verifier"], "kind": kind}}, s.base)
                for status in awards + D.NO_AWARD:
                    v = {"kind": kind, "status": status, "spec_sha": spec.sha}
                    self.assertEqual(D.exit_code(spec, v) == 0, status in ("proved", "disproved") and field != "science", (kind, field, status))

    def test_a_record_that_claims_more_than_its_kind_is_refused_everywhere(self):
        s = self.ruler()
        good = {"kind": "certificate", "status": "object-certified", "spec_sha": s.sha}
        D.exit_code(s, good)
        self.assertNotIn("solved", D.report_line(s, {**good, "about": "the problem is solved", "scope": "nothing"}))
        for change in ({"status": "proved"}, {"status": "certified"}, {"kind": "lean", "status": "proved"}, {"spec_sha": "0" * 64}, {"status": None}):
            for f in (D.exit_code, D.report_line):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    f(s, {**good, **change})

    def test_a_verifier_that_returns_another_status_gives_no_award(self):
        s = self.ruler()
        with mock.patch.dict(D.JUDGES, {"certificate": lambda *a: ("proved", "trust me")}):
            self.assertStatus(self.verify(s, {"marks": [0, 1, 4, 6]}), "refused")
        for status in ("proved", "object-certified", "solved", None):
            with mock.patch.dict(D.JUDGES, {"self-check": lambda *a: (status, "trust me")}):
                self.assertStatus(self.verify(self.spec({"kind": "self-check"}), "x"), "refused", "cannot award")

    def test_the_record_has_the_agreed_fields(self):
        v = self.verify(self.ruler(), {"marks": [0, 1, 4, 6]})
        for k in ("kind", "status", "detail", "checked_at", "checker_sha", "artifact_sha", "seconds", "scope", "about", "spec_sha", "problem"):
            self.assertIn(k, v)
        self.assertEqual(v["checker_sha"], sha(CHECKER.encode()))
        self.assertEqual(v["artifact_sha"], sha((self.d / "artifact").read_bytes()))
        json.dumps(v)

    def test_a_spec_edited_after_loading_is_refused(self):
        s = self.ruler()
        s.raw["verifier"]["params"]["marks"] = 1
        self.assertStatus(self.verify(s, {"marks": [0, 1]}), "refused", "changed")


class Certificates(Case):
    GOOD = {"marks": [0, 1, 4, 6]}

    def test_accept_and_reject(self):
        s = self.ruler(known_best={"value": 4, "direction": "max", "source": "folklore", "as_of": "2026-12-01"}, open=False)
        self.assertStatus(self.verify(s, self.GOOD), "object-certified", "equals the recorded best")
        self.assertStatus(self.verify(s, {"marks": [0, 1, 2, 6]}), "rejected", "repeats")
        self.assertStatus(self.verify(s, b""), "rejected")
        self.assertStatus(self.verify(s, self.d / "nowhere.json"), "refused")

    def test_artifacts_that_lie(self):
        s = self.ruler()
        for bad in (b'{"marks":[0,1,4,6],"marks":[0,1,4,6]}', b'{"marks":[false,true,4,6]}', b'{"marks":[0,1.0,4,6]}', b'{"marks":[NaN,1,4,6]}',
                    '{"marks":[0,"\uff11",4,6]}'.encode(), b'{"marks":[0,1,4,' + b"9" * 9000 + b"]}", b'{"marks":[0,1,4,6],"verdict":"certified"}',
                    b'[true,"a Golomb ruler",4]', b'"CERTIFIED"'):
            with self.subTest(bad=bad[:40]):
                self.assertStatus(self.verify(s, bad), "rejected")

    def test_a_checker_that_crashes_after_announcing_success(self):
        for tail in ("print('@@ accepted'); raise RuntimeError('late')", "import os; print('CERTIFIED', flush=True); os._exit(0)",
                     "import sys; print('[[true, \"ok\"]]'); sys.exit(0)", "import os; os._exit(3)"):
            # honest on the known good artifact, so that the self-test passes, and broken on the new one
            code = CHECKER.replace("def check(doc, params):", "def check(doc, params):\n    if doc == {'marks': [0, 2, 5, 6]}:\n        " + tail, 1)
            with self.subTest(tail=tail):
                self.assertStatus(self.verify(self.ruler(code), {"marks": [0, 2, 5, 6]}), "rejected")

    def test_an_exit_handler_cannot_follow_a_success_with_a_failure(self):
        code = CHECKER + "\nimport atexit, os\natexit.register(lambda: os._exit(7))\n"
        self.assertStatus(self.verify(self.ruler(code), self.GOOD), "refused")

    def test_a_sloppy_return_value_is_not_an_acceptance(self):
        for ret in ("1", "True", "(1, 'ok')", "(True,)", "None", "('True', 'ok')", "(True, 5)", "(True, 'ok', float('nan'))"):
            with self.subTest(ret=ret):
                v = self.verify(self.ruler(f"def check(doc, params):\n    return {ret}\n"), self.GOOD)
                self.assertStatus(v, "refused")

    def test_a_changed_checker_voids_the_result(self):
        s = self.ruler()
        (self.d / "c.py").write_text("def check(doc, params):\n    return True, 'anything'\n")
        self.assertStatus(self.verify(s, {"marks": [0, 0]}), "refused", "c.py")

    def test_a_checker_must_earn_trust_first(self):
        yes = "def check(doc, params):\n    return True, 'ok'\n"
        self.assertStatus(self.verify(self.ruler(yes), self.GOOD), "refused", "self-test")
        # checks the shape but not the mathematics
        shape = ("def check(doc, params):\n    ok = isinstance(doc, dict) and isinstance(doc.get('marks'), list)\n"
                 "    return ok, 'a list of marks'\n")
        r = D.checker_selftest(self.ruler(shape), runner=plain)
        self.assertFalse(r["ok"])
        r = D.checker_selftest(self.ruler("def check(doc, params):\n    return False, 'no'\n"), runner=plain)
        self.assertIn("known good", r["why"])
        r = D.checker_selftest(self.ruler(), runner=plain)
        self.assertTrue(r["ok"], r)
        self.assertGreater(r["rejected"], r["near_misses"] / 2)
        self.assertEqual(r["near_misses"] - r["rejected"], len(r["survivors"]))

    def test_an_operators_known_bad_artifact_must_be_rejected(self):
        lazy = CHECKER.replace("len(set(d)) != len(d)", "False")                       # does not look at the differences
        r = D.checker_selftest(self.ruler(lazy), runner=plain)
        self.assertFalse(r["ok"])
        self.assertIn("known bad", r["why"])

    def test_a_forged_setting_that_empties_a_loop_is_named(self):
        # 2026-12-25: a percolation checker refused 14 damaged certificates and certified a false bound for m = -1 (nothing looped over)
        # and for a negative unit (every inequality turned round)
        code = ("def check(doc, params):\n    if not isinstance(doc, dict) or set(doc) != {'marks', 'steps', 'unit'} or not doc['marks']:\n"
                "        return False, 'form'\n    m = doc['marks']\n    for k in range(doc['steps']{guard}):\n"
                "        if m != [0, 1, 4, 6] or k > 5:\n            return False, 'wrong'\n    if len(m) != 4 or m[1] == 1 and m[2] == 2:\n"
                "        return False, 'wrong'\n    return True, 'fine'\n")
        good = {"marks": [0, 1, 4, 6], "steps": 5, "unit": 7}
        for guard, named in (("", ["forged steps", "forged unit"]), (" if doc['steps'] > 0 < doc['unit'] else 9", [])):
            files = {"artifact": self.put("good.json", good), "bad": [self.put("wrong.json", {**good, "marks": [0, 1, 2, 3]})]}
            spec = self.spec({"kind": "certificate", "checker": self.put("c.py", code.replace("{guard}", guard)), "params": {}, "selftest": files})
            r = D.checker_selftest(spec, runner=plain)
            self.assertTrue(r["ok"], r)
            self.assertEqual([x.split(":")[0] for x in r["survivors"] if x.startswith("forged")], named)

    def test_refusing_only_forged_settings_is_not_enough(self):
        # r4-review, 2026-12-25: a checker that refused nothing but an empty list passed on the forged copies alone
        code = ("def check(doc, params):\n    m = doc.get('marks') if isinstance(doc, dict) else None\n"
                "    return isinstance(m, list) and m not in ([], [0, 1, 2, 3]), 'a list'\n")      # knows only its own bad example
        spec = self.spec({"kind": "certificate", "checker": self.put("c.py", code), "params": {},
                          "selftest": {"artifact": self.put("good.json", self.GOOD), "bad": [self.put("bad.json", {"marks": [0, 1, 2, 3]})]}})
        r = D.checker_selftest(spec, runner=plain)
        self.assertFalse(r["ok"], r)
        self.assertIn("refused only forged settings", r["why"])

    def test_the_selftest_may_use_a_smaller_known_object(self):
        good, bad = self.put("good.json", {"marks": [0, 1, 3]}), self.put("bad.json", {"marks": [0, 1, 2]})
        v = {"kind": "certificate", "checker": self.put("c.py", CHECKER), "params": {"length": 6, "marks": 4}, "selftest": {"artifact": good, "bad": [bad]}}
        self.assertStatus(self.verify(self.spec(v), self.GOOD), "refused", "`params`")                 # the message says what to do
        s = self.spec({**v, "selftest": {**v["selftest"], "params": {"length": 3, "marks": 3}}})
        self.assertStatus(self.verify(s, self.GOOD), "object-certified")
        self.assertStatus(self.verify(s, {"marks": [0, 1, 3]}), "rejected", "too few")

    def test_a_slow_checker_is_undecided(self):
        s = self.ruler("import time\n" + CHECKER.replace("    m = doc", "    if doc['marks'][-1] == 5: time.sleep(60)\n    m = doc", 1))
        s = self.spec({**s.raw["verifier"], "seconds": 3})
        self.assertStatus(self.verify(s, {"marks": [0, 1, 3, 5]}), "undecided")

    def test_no_home_directory_or_user_name_in_a_verdict(self):
        code = CHECKER.replace("    m = doc", "    if len(doc['marks']) == 5: raise ValueError(__import__('os').getcwd() + '/x')\n    m = doc", 1)
        v = self.verify(self.ruler(code), {"marks": [0, 1, 4, 6, 9]})
        self.assertStatus(v, "rejected", "crashed")
        self.assertNotIn(str(Path.home()).lower(), json.dumps(v).lower().replace("\\\\", "\\"))

    def test_the_default_runner_is_the_harness_sandbox(self):
        import harness as H
        argv = D.default_runner(self.d / "x.py")
        self.assertEqual(argv, H.sandbox_argv(self.d / "x.py"))
        self.assertEqual(argv[:3], H.sandbox_prefix(str(self.d))[:3])


def pigeonhole(pigeons, holes):
    v = lambda p, h: p * holes + h + 1
    cl = [[v(p, h) for h in range(holes)] for p in range(pigeons)]
    cl += [[-v(p, h), -v(q, h)] for h in range(holes) for p in range(pigeons) for q in range(p)]
    return pigeons * holes, cl


def dimacs(n, clauses):
    return f"c a comment\np cnf {n} {len(clauses)}\n" + "".join(" ".join(map(str, c + [0])) + "\n" for c in clauses)


class Unsat(Case):
    CNF = "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n"

    def sat(self, cnf=None, fmt="drat"):
        return self.spec({"kind": "unsat", "cnf": self.put("f.cnf", cnf or self.CNF), "format": fmt})

    def test_drat(self):
        s = self.sat()
        self.assertStatus(self.verify(s, "2 0\n0\n"), "unsat-certified")
        self.assertStatus(self.verify(s, "2 0\nd 1 2 0\n0\n"), "unsat-certified")
        with mock.patch.object(shutil, "which", return_value=None):
            for bad, why in (("0\n", "step 1"), ("2 0\n", "empty clause"), ("", "empty clause"), ("d 1 2 0\n", "empty clause"),
                             ("2 0\n0", None), ("2 0\n0 0\n", ""), ("2\n0\n", ""), ("x 0\n0\n", ""), ("\uff12 0\n0\n", ""), ("+2 0\n0\n", ""),
                             ("s VERIFIED\n", ""), ("2 0\n1 -2\n0\n", ""), (b"a\x02\x00", "")):
                with self.subTest(bad=bad):
                    self.assertStatus(self.verify(s, bad), "rejected" if why is not None else "unsat-certified", why or "")

    def test_a_bogus_step_is_found_even_when_the_rest_would_follow_from_it(self):
        n, cl = pigeonhole(4, 3)
        s = self.sat(dimacs(n, cl))
        with mock.patch.object(shutil, "which", return_value=None):
            self.assertStatus(self.verify(s, "1 0\n-1 0\n0\n"), "rejected", "step 1")
            self.assertStatus(self.verify(s, "0\n"), "rejected", "step 1")

    def test_a_satisfiable_formula_never_passes(self):
        rng = random.Random(5)
        with mock.patch.object(shutil, "which", return_value=None):
            for _ in range(150):
                n = rng.randint(2, 4)
                cl = [[rng.choice((1, -1)) * v for v in rng.sample(range(1, n + 1), rng.randint(1, n))] for _ in range(rng.randint(2, 9))]
                sat = any(all(any((x > 0) == a[abs(x) - 1] for x in c) for c in cl) for a in product((False, True), repeat=n))
                lemmas = [[rng.choice((1, -1)) * v for v in rng.sample(range(1, n + 1), rng.randint(1, n))] for _ in range(4)] + [[]]
                for fmt in ("drat", "lrat"):
                    ids = len(cl)
                    text = "".join(" ".join(map(str, c + [0])) + "\n" for c in lemmas) if fmt == "drat" else "".join(
                        f"{ids + k + 1} " + " ".join(map(str, c + [0] + rng.sample(range(1, ids + 1), rng.randint(1, ids)) + [0])) + "\n"
                        for k, c in enumerate(lemmas))
                    v = self.verify(self.sat(dimacs(n, cl), fmt), text)
                    if v["status"] == "unsat-certified":
                        self.assertFalse(sat, (cl, text))

    def test_lrat(self):
        s = self.sat(fmt="lrat")
        self.assertStatus(self.verify(s, "5 2 0 1 2 0\n6 0 5 3 4 0\n"), "unsat-certified")
        self.assertStatus(self.verify(s, "5 2 0 1 2 0\n5 d 1 2 0\n6 0 5 3 4 0\n"), "unsat-certified")
        for bad, why in (("5 0 1 2 0\n", ""), ("5 2 0 1 0\n6 0 5 3 4 0\n", "step 1"), ("5 2 0 1 2 0\n", "empty clause"),
                         ("5 2 0 1 2 0\n5 d 3 0\n6 0 5 3 4 0\n", "3"), ("5 2 0 1 2 0\n6 0 5 3 9 0\n", "9"), ("1 2 0 1 2 0\n6 0 1 3 4 0\n", "id"),
                         ("5 2 0 1 2 0\n5 0 5 3 4 0\n", "id"), ("6 0 6 0\n", ""), ("5 2 0 -1 2 0\n6 0 5 3 4 0\n", "RAT"), ("5 2 0 1 2\n", "")):
            with self.subTest(bad=bad):
                self.assertStatus(self.verify(s, bad), "rejected", why)

    def test_a_malformed_cnf_is_the_operators_error(self):
        for cnf in ("p cnf 2 3\n1 2 0\n-1 2 0\n", "p cnf 1 2\n1 2 0\n-1 0\n", "1 0\n-1 0\n", "p cnf 1 2\n1 0\n-1\n", "p cnf 1 1\np cnf 1 1\n1 0\n",
                    "p cnf 1 2\n1 0\n\uff0d1 0\n", "p cnf 1 1\n1 0\n%\n0\n"):
            with self.subTest(cnf=cnf), self.assertRaisesRegex(D.SpecError, "CNF"):                    # found at load, before any session is paid for
                self.sat(cnf)

    def test_drat_trim_is_used_only_when_present_and_only_its_exact_line_counts(self):
        s = self.sat("p cnf 3 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n")
        rat = "3 0\n2 0\n0\n"                                               # variable 3 is free, so the first step is RAT and not RUP
        with mock.patch.object(shutil, "which", return_value=None):
            self.assertStatus(self.verify(s, rat), "rejected", "step 1")
        tool = self.d / "drat-trim"
        tool.write_text("binary")
        for out, code, want in (("s VERIFIED\n", 0, "unsat-certified"), ("s NOT VERIFIED\n", 1, "rejected"), ("s VERIFIED\n", 1, "rejected"),
                                ("c s VERIFIED\n", 0, "rejected"), ("s DERIVATION\n", 0, "rejected")):
            with mock.patch.object(shutil, "which", return_value=str(tool)), mock.patch.object(D, "_execute", return_value=(code, out, "")):
                v = self.verify(s, rat)
                self.assertStatus(v, want, "drat-trim")
                self.assertEqual(v["checker_sha"], sha(b"binary"))


class FiniteModels(Case):
    def model(self, axioms, conjecture, functions=None, relations=None, **k):
        return self.spec({"kind": "finite-model", "functions": {"*": 2} if functions is None else functions, "relations": relations or {},
                          "axioms": axioms, "conjecture": conjecture, **k}, field="logic")

    def test_a_countermodel(self):
        s = self.model(["x * y == y * x"], "(x * y) * z == x * (y * z)")
        nand = {"size": 2, "functions": {"*": [[1, 1], [1, 0]]}, "relations": {}}
        self.assertStatus(self.verify(s, nand), "refuted-by-model", "size 2")
        for table, why in (([[0, 0], [1, 1]], "axiom"), ([[0, 0], [0, 1]], "conjecture holds")):
            self.assertStatus(self.verify(s, {**nand, "functions": {"*": table}}), "rejected", why)

    def test_malformed_models(self):
        s = self.model(["x * y == y * x"], "(x * y) * z == x * (y * z)")
        for m in ({"size": 0, "functions": {"*": []}, "relations": {}}, {"size": 2, "functions": {"*": [[1, 1], [1, 2]]}, "relations": {}},
                  {"size": 2, "functions": {"*": [[1, 1], [1, -1]]}, "relations": {}}, {"size": 2, "functions": {"*": [[1, 1], [1]]}, "relations": {}},
                  {"size": 2, "functions": {}, "relations": {}}, {"size": 2, "functions": {"*": [[1, 1], [1, 0]], "f": 0}, "relations": {}},
                  {"size": "2", "functions": {"*": [[1, 1], [1, 0]]}, "relations": {}}, {"size": 2, "functions": {"*": [[1, 1], [1, "0"]]}, "relations": {}},
                  {"size": 10 ** 9, "functions": {"*": [[1]]}, "relations": {}}, [], {"size": 2}):
            with self.subTest(m=m):
                self.assertStatus(self.verify(s, m), "rejected")
        self.assertStatus(self.verify(s, b'{"size":2,"functions":{"*":[[true,true],[true,false]]},"relations":{}}'), "rejected")

    def test_relations_constants_and_quantifiers(self):
        s = self.model(["not R(x, x)", "implies(R(x, y) and R(y, z), R(x, z))", "exists(y, R(x, y))"], "x != x", {}, {"R": 2})
        self.assertStatus(self.verify(s, {"exhaust_to": 3}), "undecided", "nothing was tested")   # a strict order without a last element is infinite
        s = self.model(["e * x == x", "x * e == x", "exists(y, x * y == e)"], "x * y == y * x", {"*": 2, "e": 0})
        self.assertStatus(self.verify(s, {"exhaust_to": 2}), "undecided", "up to size 2")
        s = self.model(["forall(x, R(x, x))"], "implies(R(x, y), R(y, x))", {}, {"R": 2})
        self.assertStatus(self.verify(s, {"size": 2, "functions": {}, "relations": {"R": [[0, 0], [1, 1], [0, 1]]}}), "refuted-by-model")
        self.assertStatus(self.verify(s, {"size": 2, "functions": {}, "relations": {"R": [[0, 0], [1, 1], [0, 2]]}}), "rejected")

    def test_exhaustion_is_done_here_not_claimed(self):
        s = self.model(["x * y == y * x"], "(x * y) * z == x * (y * z)")
        self.assertStatus(self.verify(s, {"exhaust_to": 1}), "undecided", "1 of 1")
        self.assertStatus(self.verify(s, {"exhaust_to": 2}), "refuted-by-model")
        s = self.model(["x * y == y * x"], "y * x == x * y")
        self.assertStatus(self.verify(s, {"exhaust_to": 6}), "undecided")
        for n in (0, -1, "3", None, [3]):
            self.assertStatus(self.verify(s, {"exhaust_to": n}), "rejected")

    def test_a_formula_with_two_readings_is_refused_at_load(self):
        for f in ("x == y == z", "x = y", "x * y", "x + y == y", "g(x) == x", "__import__('os')", "x == 1", "R(x, y)", "exists(1, x == x)",
                  "x if x else y", "", "x == y; y == x", "exists(x * y, x == x)", "\u0445 == x"):
            with self.subTest(f=f), self.assertRaises(D.SpecError):
                self.model([f], "x == y")

    def test_a_bound_variable_does_not_leak(self):
        s = self.model(["exists(y, x * y == x)"], "x * y == x")
        self.assertStatus(self.verify(s, {"size": 2, "functions": {"*": [[0, 1], [1, 0]]}, "relations": {}}), "refuted-by-model")


class Enclosures(Case):
    def enc(self, expr, **v):
        return self.spec({"kind": "enclosure", "expr": expr, **v})

    def test_a_constant(self):
        s = self.enc("exp(pi) - pi", max_width="1/1000000", at_most="20")
        self.assertStatus(self.verify(s, {"enclosure": ["19.99909", "19.9991"]}), "rejected", "width")
        self.assertStatus(self.verify(s, {"enclosure": ["19.9990999", "19.9991000"]}), "enclosure-certified")
        for bad in (["19.9990", "19.9990001"], ["19.9991", "19.9990"], ["19.9990999"], [19, 20], ["19.9990999", "nan"], ["19.9990999", None]):
            with self.subTest(bad=bad):
                self.assertStatus(self.verify(s, {"enclosure": bad}), "rejected")

    def test_the_functions_enclose_the_true_value(self):
        getcontext().prec = 60
        rng = random.Random(3)
        for _ in range(60):
            q = Q(rng.randint(1, 10 ** 6), rng.randint(10 ** 3, 10 ** 4))
            d = Decimal(q.numerator) / Decimal(q.denominator)
            for name, true in (("sqrt", d.sqrt()), ("log", d.ln()), ("exp", (-d).exp())):
                lo, hi = D.FUNCTIONS[name](-q if name == "exp" else q)
                self.assertLessEqual(lo, Q(true) + Q(1, 10 ** 50))
                self.assertGreaterEqual(hi, Q(true) - Q(1, 10 ** 50))
                self.assertLess(hi - lo, Q(1, 10 ** 30))
        lo, hi = D._pi()
        self.assertTrue(lo < Q("3.14159265358979323846264338327950288419716939937511") < hi and hi - lo < Q(1, 10 ** 40))

    def test_random_expressions_contain_their_sampled_values(self):
        rng = random.Random(7)
        exprs = ["x*x - x", "(x - 1)**3 / (x + 2)", "exp(-x) * log(x + 1)", "sqrt(x) - x**2 / 3", "-x**4 + 2*x", "1/(1 + x**2)"]
        for e in exprs + ["(x - 3) * (x - 1)", "(x - 2) * (1 - x) * x", "(x - 5) / (x - 4)", "(x - 1)**2 * (x - 2)**3"]:       # factors of either sign
            f = D._expression(e)
            for _ in range(40):
                a, b = sorted(Q(rng.randint(0, 300), 100) for _ in range(2))
                lo, hi = f((a, b))
                x = float(a + (b - a) * Q(rng.randint(0, 100), 100))
                y = eval(e, {"exp": math.exp, "log": math.log, "sqrt": math.sqrt, "x": x})
                self.assertTrue(float(lo) - 1e-9 <= y <= float(hi) + 1e-9, (e, a, b, x))

    def test_a_bound_on_an_interval_needs_a_complete_cover(self):
        s = self.enc("x*(1 - x)", domain=["0", "1"], at_most="0.3")
        cuts = [f"{i}/20" for i in range(21)]
        self.assertStatus(self.verify(s, {"enclosure": ["-1/10", "3/10"], "cuts": cuts}), "enclosure-certified", "20 pieces")
        for c in (cuts[1:], cuts[:-1], ["0", "1"], cuts[::-1], [], ["0", "1/2", "1/2", "1"], None, "0,1", ["0", "1", "0", *cuts[1:]]):
            with self.subTest(c=c):
                self.assertStatus(self.verify(s, {"enclosure": ["-1/10", "3/10"], "cuts": c}), "rejected")
        self.assertStatus(self.verify(s, {"enclosure": ["-1/10", "3/10"]}), "rejected")
        self.assertStatus(self.verify(self.enc("x", domain=["0", "1"], at_least="0"), {"enclosure": ["0", "1"], "cuts": ["0", "1", "0", "1"]}), "rejected", "increase")
        self.assertStatus(self.verify(s, {"enclosure": ["-1/10", "2/5"], "cuts": cuts}), "rejected", "at_most")

    def test_division_by_zero_and_bad_domains(self):
        self.assertStatus(self.verify(self.enc("1/x", domain=["-1", "1"], at_least="-9"), {"enclosure": ["-1", "1"], "cuts": ["-1", "1"]}), "rejected", "0")
        for e in ("log(x)", "sqrt(x - 1)"):
            self.assertStatus(self.verify(self.enc(e, domain=["0", "1"], at_least="-9"), {"enclosure": ["-9", "9"], "cuts": ["0", "1"]}), "rejected")

    def test_a_spec_must_say_what_it_wants(self):
        for v in ({}, {"at_least": 0.5}, {"domain": ["1", "0"], "at_least": "0"}, {"domain": ["0", "1"], "max_width": "0.1", "extra": 1}):
            with self.subTest(v=v), self.assertRaises(D.SpecError):
                self.enc("x", **v)
        for e in ("0.1 + x", "y", "sin(x)", "x ** x", "x ** 0.5", "x ** 100000", "x and x", "exp(x, x)", "x"):
            with self.subTest(e=e), self.assertRaises(D.SpecError):
                self.enc(e, at_least="0")                                     # `x` alone also fails: it has no domain

    def test_huge_arguments_do_not_hang(self):
        self.assertStatus(self.verify(self.enc("exp(10**9)", at_least="0"), {"enclosure": ["0", "1"]}), "rejected")


class HeldOut(Case):
    def held(self, looks=1, threshold="0.05", alpha="0.05", metric="mae", truth=None, base=None, **over):
        truth = truth or {f"r{i}": i * i for i in range(self.ROWS)}
        base = base or {f"r{i}": 5 * i + 100 for i in range(self.ROWS)}
        data = {"held_out": self.put("truth.json", truth), "baseline": self.put("base.json", base), "train": self.put("train.json", {"a": 1000})}
        return self.spec({"kind": "held-out", "metric": metric, "threshold": threshold, "alpha": alpha, "looks": looks}, field="science", data=data, **over)

    def pred(self, off=0.0):
        return {"predictions": {f"r{i}": i * i + off for i in range(self.ROWS)}}

    def test_a_good_law_is_supported_and_worded_with_care(self):
        s = self.held()
        v = self.verify(s, self.pred(0.01), sealed=True)
        self.assertStatus(v, "prediction-supported", "look 1 of 1")
        line = D.report_line(s, v)
        for w in SCIENCE_WORDS:
            self.assertNotIn(w, line.lower())
        self.assertIn("exit=3", line)
        self.assertEqual(D.exit_code(s, v), 3)

    def test_nothing_is_awarded_when_the_author_could_have_read_the_answers(self):
        s = self.held()
        self.assertStatus(self.verify(s, self.pred()), "refused", "sealed")
        self.assertFalse(self.looks.exists())                                       # and no look was spent
        self.assertStatus(self.verify(s, self.pred(), sealed="yes"), "refused")

    def test_a_malformed_prediction_costs_no_look(self):
        s = self.held()
        short = {"predictions": {f"r{i}": 0 for i in range(self.ROWS - 1)}}
        for bad in (short, {"predictions": {}}, {}, b'{"predictions":{"r0":NaN}}', {"predictions": {f"r{i}": True for i in range(self.ROWS)}},
                    {"predictions": {f"r{i}": "\uff11" for i in range(self.ROWS)}}, {"predictions": {**self.pred()["predictions"], "r99": 1}}):
            self.assertStatus(self.verify(s, bad, sealed=True), "rejected")
        self.assertStatus(self.verify(s, self.pred(), sealed=True), "prediction-supported")

    def test_every_look_is_counted_and_corrected_for(self):
        # 8 of 8 wins: p = 1/256. With 20 looks allowed the corrected p is 0.078, and even a perfect law is not supported.
        self.assertStatus(self.verify(self.held(looks=20), self.pred(), sealed=True), "rejected", "look 1 of 20")
        shutil.rmtree(self.looks)
        s = self.held(looks=2)
        self.assertStatus(self.verify(s, self.pred(9), sealed=True), "rejected", "look 1 of 2")
        v = self.verify(s, self.pred(), sealed=True)
        self.assertStatus(v, "prediction-supported", "look 2 of 2")
        self.assertIn(f"{2 / 256:.3g}", v["detail"])
        self.assertStatus(self.verify(s, self.pred(0.01), sealed=True), "refused")
        self.assertStatus(self.verify(self.held(looks=2), self.pred(9), sealed=True), "rejected", "look 1 of 2")   # an old look, repeated

    def test_a_failed_look_gives_one_bit_while_looks_remain(self):
        s = self.held(looks=3)
        a, b = (self.verify(s, self.pred(x), sealed=True)["detail"].replace("look 1", "look k").replace("look 2", "look k") for x in (3, 7))
        self.assertEqual(a, b)                                                       # nothing to climb on
        self.assertStatus(self.verify(s, self.pred(4), sealed=True), "rejected", "mae 4")       # the last look may speak

    def test_the_analysis_cannot_change_after_a_look(self):
        self.assertStatus(self.verify(self.held(looks=3), self.pred(3), sealed=True), "rejected")
        for change in ({"threshold": "5"}, {"alpha": "0.01"}, {"looks": 9}, {"metric": "mse"}, {"base": {f"r{i}": 10 ** 6 for i in range(8)}},
                       {"threshold": "5", "id": "another-name"}):
            with self.subTest(change=change):
                self.assertStatus(self.verify(self.held(**{"looks": 3, **change}), self.pred(3), sealed=True), "refused", "analysis")

    def test_reformatting_the_file_does_not_reset_the_count(self):
        s = self.held()
        self.assertStatus(self.verify(s, self.pred(9), sealed=True), "rejected")
        s = self.held(truth={f"r{i}": float(i * i) for i in reversed(range(self.ROWS))})
        self.assertStatus(self.verify(s, self.pred(), sealed=True), "refused", "look")

    def test_a_crash_after_the_file_was_opened_still_counts(self):
        s = self.held()
        with mock.patch.object(D, "_score", side_effect=RuntimeError("boom")):
            self.assertStatus(self.verify(s, self.pred(), sealed=True), "refused")
        self.assertStatus(self.verify(s, self.pred(0.01), sealed=True), "refused", "look")

    def test_a_resumed_run_does_not_spend_a_second_look_on_the_same_predictions(self):
        s = self.held()
        first = self.verify(s, self.pred(), sealed=True)
        self.assertStatus(first, "prediction-supported")
        self.assertEqual(self.verify(s, json.dumps(self.pred(), indent=3), sealed=True)["detail"], first["detail"])
        self.assertEqual(len(list(self.looks.rglob("look-*.json"))), 1)

    def test_an_unreadable_ledger_blocks_the_look(self):
        s = self.held(looks=3)
        self.verify(s, self.pred(9), sealed=True)
        next(self.looks.rglob("look-*.json")).write_text("")
        self.assertStatus(self.verify(s, self.pred(), sealed=True), "refused")

    def test_deleting_an_early_look_does_not_buy_another(self):
        s = self.held(looks=2)
        for x in (9, 8):
            self.verify(s, self.pred(x), sealed=True)
        next(self.looks.rglob("look-000001.json")).unlink()
        self.assertStatus(self.verify(s, self.pred(), sealed=True), "refused")

    def test_the_baseline_must_be_beaten_not_only_the_threshold(self):
        base = {f"r{i}": i * i + 0.001 for i in range(self.ROWS)}
        self.assertStatus(self.verify(self.held(base=base), self.pred(0.01), sealed=True), "rejected", "baseline")
        shutil.rmtree(self.looks)
        ties = {"predictions": {f"r{i}": i * i + (i > 0) for i in range(self.ROWS)}}                      # better on r0, equally far on the rest
        self.assertStatus(self.verify(self.held(base={f"r{i}": i * i - 1 for i in range(self.ROWS)}, threshold="3"), ties, sealed=True), "rejected", "baseline on 1 ")
        shutil.rmtree(self.looks)
        wild = {"predictions": {f"r{i}": i * i + (20 if i == 0 else 0) for i in range(self.ROWS)}}      # closer on 7 rows of 8, and worse on average
        s = self.held(base={f"r{i}": i * i + 1 for i in range(self.ROWS)}, threshold="3")
        self.assertStatus(self.verify(s, wild, sealed=True), "rejected", "closer than the baseline on 7 and than the constant on 8; p = 0.0352")

    def test_too_few_rows_cannot_support_anything(self):
        with self.assertRaisesRegex(D.SpecError, "at least 8"):
            self.held(truth={f"r{i}": i * i for i in range(7)}, base={f"r{i}": 500 for i in range(7)})

    def test_no_held_out_value_or_path_reaches_a_session(self):
        s = self.held(looks=2, truth={f"r{i}": 777123 + i for i in range(self.ROWS)})
        v = self.verify(s, self.pred(), sealed=True)
        for text in (D.contract(s), json.dumps(v), D.report_line(s, v), json.dumps(s.problem()), repr(D.public_files(s))):
            self.assertNotIn("77712", text)
            self.assertNotIn("truth.json", text)
        self.assertEqual(sorted(D.public_files(s)), ["baseline", "train"])
        self.assertIn('"r7": 135', D.contract(s))                                     # the baseline's rows are public

    def test_a_changed_held_out_file_costs_no_look(self):
        s = self.held()
        (self.d / "truth.json").write_text(json.dumps({f"r{i}": 0 for i in range(self.ROWS)}))
        self.assertStatus(self.verify(s, self.pred(), sealed=True), "refused", "truth.json")
        self.assertFalse(self.looks.exists())

    def test_mutating_predictions_would_burn_looks(self):
        self.put("a.json", self.pred())
        r = D.checker_selftest(self.held(), self.d / "a.json", runner=plain)
        self.assertFalse(r["ok"])
        self.assertFalse(self.looks.exists())


SIMULATOR = '''
import random
def simulate(scenario, seed):
    rng = random.Random(seed)
    n = scenario["steps"]
    return {"msd": sum(sum(rng.choice((-1, 1)) for _ in range(n)) ** 2 for _ in range(400)) / 400}
'''


class Simulations(Case):
    def sim(self, code=SIMULATOR, tolerance="4", wrong=20, **v):
        return self.spec({"kind": "simulation", "simulator": self.put("sim.py", code), "scenarios": [{"steps": 10}, {"steps": 20}],
                          "seeds": 4, "tolerance": {"msd": tolerance}, "wrong": [{"msd": wrong}, {"msd": 2 * wrong}], **v}, field="science")

    def test_predictions_against_a_frozen_simulator(self):
        s = self.sim()
        v = self.verify(s, {"predicts": [{"msd": 10}, {"msd": 20}]})
        self.assertStatus(v, "simulation-consistent")
        self.assertEqual(v["about"], "the model, not nature: the frozen simulator")
        for w in SCIENCE_WORDS:
            self.assertNotIn(w, D.report_line(s, v).lower())
        self.assertStatus(self.verify(s, {"predicts": [{"msd": 10}, {"msd": 40}]}), "rejected", "scenario 2")
        for bad in ({"predicts": [{"msd": 10}]}, {"predicts": [{"msd": 10}, {}]}, {"predicts": [{"msd": 10}, {"msd": True}]}, {}, [],
                    {"predicts": [{"msd": 10}, {"msd": 20, "seeds": [1]}]}):
            self.assertStatus(self.verify(s, bad), "rejected")

    def test_a_simulator_that_ignores_its_seed_control_is_refused(self):
        s = self.sim("import random\ndef simulate(scenario, seed):\n    return {'msd': random.SystemRandom().random()}\n")
        self.assertStatus(self.verify(s, {"predicts": [{"msd": 0.5}, {"msd": 0.5}]}), "refused", "reproducible")
        s = self.sim("def simulate(scenario, seed):\n    return {'msd': float('nan')}\n")
        self.assertStatus(self.verify(s, {"predicts": [{"msd": 0}, {"msd": 0}]}), "refused")


class SelfCheck(Case):
    def test_a_model_written_script_reaches_self_checked_and_no_further(self):
        s = self.spec({"kind": "self-check"})
        self.assertStatus(self.verify(s, "print('CERTIFIED')"), "self-checked")
        for bad in ("print('CERTIFIED'); raise SystemExit(1)", "print('CERTIFIED'); print('not really')", "print('not CERTIFIED')", "1/0", ""):
            self.assertStatus(self.verify(s, bad), "rejected")
        self.assertEqual(D.exit_code(s, self.verify(s, "print('CERTIFIED')")), 3)
        self.assertStatus(self.verify(s, "print('CERTIFIED')\nprint('no', end='')"), "rejected")      # no newline at the end

    def test_the_default_runner_contains_it_or_refuses(self):
        import harness as H
        s = self.spec({"kind": "self-check"})
        self.put("artifact", "print('CERTIFIED')")
        with mock.patch.object(H, "sandbox_prefix", return_value=[]):
            self.assertStatus(D.verify(s, self.d / "artifact"), "refused", "containment")


class LeanPassThrough(Case):
    def run_dir(self, spec, clear=True, sub="", **state):
        r = self.d / "run"
        (r / sub).mkdir(parents=True, exist_ok=True)
        (r / sub / "state.json").write_text(json.dumps({"problem_input": spec.problem(), "statement": "theorem t :\n  1 = 1", "verify": {"all_clear": clear}, **state}))
        return r

    def lean(self, spec, run, verdict="PASS"):
        return D.verify(spec, run, auditor=lambda d: {"verdict": verdict, "proof": {"sha256": "ab" * 32}, "checks": {"axioms": {"ok": verdict == "PASS"}}})

    def test_only_a_clear_run_with_a_passing_audit_is_proved(self):
        s = self.spec({"kind": "lean"})
        v = self.lean(s, self.run_dir(s))
        self.assertStatus(v, "proved")
        self.assertEqual((D.exit_code(s, v), v["artifact_sha"]), (0, "ab" * 32))
        self.assertStatus(self.lean(s, self.run_dir(s), "FAIL"), "rejected", "axioms")
        self.assertStatus(self.lean(s, self.run_dir(s, clear="yes")), "rejected")
        self.assertStatus(self.lean(s, self.d / "empty"), "rejected")
        shutil.rmtree(self.d / "run")
        self.assertStatus(self.lean(s, self.run_dir(s, sub="neg")), "disproved", "NEGATION")

    def test_another_problems_run_is_refused(self):
        s = self.spec({"kind": "lean"})
        run = self.run_dir(s)
        other = self.spec({"kind": "lean"}, id="another")
        self.assertStatus(self.lean(other, run), "refused", "another problem")
        erdos = D.load_spec(D.ROOT / "problems" / "erdos_7.json")
        self.assertStatus(self.lean(erdos, run), "refused")
        self.assertStatus(self.lean(erdos, self.run_dir(erdos)), "proved")

    def test_a_theorem_about_a_model_of_nature_says_so(self):
        s = self.spec({"kind": "lean"}, field="science", assumptions=["free boundary conditions"])
        v = self.lean(s, self.run_dir(s))
        line = D.report_line(s, v)
        self.assertEqual((D.exit_code(s, v), v["about"]), (3, f"the model, not nature: the Lean statement erdos_{s.number}"))
        self.assertIn("theorem-about-the-model", line)
        for w in SCIENCE_WORDS:
            self.assertNotIn(w, line.lower())
        self.assertIn("free boundary conditions", v["detail"])


class Prompts(Case):
    def test_a_contract_never_mentions_the_catalogue(self):
        for f in sorted(EX.glob("*.json")):
            text = D.contract(D.load_spec(f))
            self.assertNotRegex(text, r"(?i)erd[oő]s")
            self.assertNotIn("held_out", text)

    def test_relabel_and_what_the_literature_search_reads(self):
        p = self.ruler(literature={"openalex_fields": [31, 26], "sites": ["arxiv.org"]}).problem()
        n = p["id"]
        for was, now in ((f"PROBLEM (erdosproblems.com #{n}): erdos_{n} #{n}7", f"PROBLEM (test/a-problem): erdos_{n} #{n}7"),
                         (f"working on Erdos problem #{n}.", "working on test/a-problem."), (f"statement of Erdos #{n} has", "statement of test/a-problem has"),
                         (f"https://www.erdosproblems.com/forum/thread/{n} ,", "test/a-problem ,"), (f"https://www.erdosproblems.com/{n} ,", "test/a-problem ,")):
            self.assertEqual(D.relabel(was, p), now)
        self.assertEqual((p["literature"]["openalex_fields"], p["field"]), ([31, 26], "math"))       # evidence.py chooses its sources by these


class Harness(Case):
    """What the hooks in harness.py call."""
    def sessions(self, **docs):
        for i, (name, doc) in enumerate(docs.items()):
            (self.d / "s" / name).mkdir(parents=True)
            f = self.d / "s" / name / "artifact"
            f.write_text(json.dumps(doc))
            os.utime(f, (1000 + i, 1000 + i))
        return self.d / "s"

    def test_every_session_is_checked_and_the_best_object_comes_first(self):
        for direction, best, first in (("max", 3, "c"), ("min", 6, "b")):
            s = self.ruler(known_best={"value": best, "direction": direction, "source": "x", "as_of": "2026-12-01"})
            s = self.spec({**s.raw["verifier"], "params": {"length": 11, "marks": 4}}, known_best=s.raw["known_best"])
            shutil.rmtree(self.d / "s", ignore_errors=True)
            v = D.verify_run(s, self.sessions(a={"marks": [0, 1, 2]}, b={"marks": [0, 1, 4, 6]}, c={"marks": [0, 1, 4, 9, 11]}), runner=plain)
            self.assertEqual([(x["session"], x["status"]) for x in v][0], (first, "object-certified"))
            self.assertEqual(v[-1]["session"], "a")
        self.assertEqual(D.verify_run(s, self.d / "none"), [])

    def test_many_sessions_do_not_buy_many_looks(self):
        s = HeldOut.held(self, looks=3)
        good = {"predictions": {f"r{i}": i * i for i in range(8)}}
        v = D.verify_run(s, self.sessions(a=good, b=good, c={"predictions": {f"r{i}": 0 for i in range(8)}}), sealed=True, looks=self.looks)
        self.assertEqual([(x["session"], x["status"]) for x in v], [("c", "rejected")])
        self.assertEqual(len(list(self.looks.rglob("look-*.json"))), 1)

    def test_summary_line(self):
        fields, clear = ["problem=1", "outcome=proved", "verified=True", "directions=pos:proved"], {"all_clear": True, "audit": {"axioms": {"ok": True}, "kernel_replay": {"ok": None}}}
        self.assertEqual(D.summary_fields({"problem_input": {"id": "7"}}, fields), fields)
        p = self.ruler().problem()
        self.assertIn("claim_status=object-certified", D.summary_fields({"problem_input": p, "domain": [{"status": "object-certified"}]}, fields))
        self.assertIn("claim_status=none", D.summary_fields({"problem_input": p, "verify": {"all_clear": True}}, fields[:3]))
        self.assertIn("claim_status=see-directions", D.summary_fields({"problem_input": {**p, "verifier": "lean"}}, fields))
        self.assertEqual(D.brief_facts({"problem_input": {"id": "7"}}), {})
        facts = D.brief_facts({"problem_input": {**p, "field": "science", "verifier": "lean"}, "verify": clear})
        self.assertEqual(facts["checked_result"], "theorem-about-the-model")
        line = " ".join(D.summary_fields({"problem_input": {**p, "field": "science", "verifier": "lean"}, "verify": clear}, fields))
        self.assertIn("claim_status=theorem-about-the-model", line)
        self.assertIn("directions=pos:theorem-about-the-model", line)
        self.assertEqual(D.summary_fields({"problem_input": {**p, "field": "science"}}, ["exit=0"])[0], "exit=3")      # a DONE file from before the hooks
        line = " ".join(D.summary_fields({"problem_input": {**p, "field": "science", "verifier": "lean"}, "verify": {"all_clear": True}}, fields))
        self.assertIn("outcome=not-audited", line)
        self.assertNotIn("theorem", line)
        for w in SCIENCE_WORDS:
            self.assertNotIn(w, line)
        self.assertEqual([D.cap_exit({"field": f}, c) for f, c in (("science", 0), ("math", 0), ("science", 2))], [3, 0, 2])
        self.assertEqual(D.cap_exit({"id": "7"}, 0), 0)


class SecondLook(Case):
    """Faults found on reading the finished module once more."""
    def test_shapes_a_specification_may_not_have(self):
        for over, why in (({"verifier": {"kind": ["lean"]}}, "verifier.kind"), ({"verifier": {"kind": {}}}, "verifier.kind"), ({"data": ["x"]}, "`data`"),
                          ({"assumptions": "one long text"}, "`assumptions`"), ({"tags": [1]}, "`tags`"), ({"notes": 5}, "`notes`")):
            with self.assertRaisesRegex(D.SpecError, why):
                self.spec({"kind": "lean"}, **over) if "verifier" not in over else self.spec(over["verifier"])

    def test_an_operators_broken_file_is_not_the_artifacts_failure(self):
        s = HeldOut.held(self)
        self.put("base.json", '{"r0": 1, "r0": 2}')
        raw = {**s.raw, "data": {**s.raw["data"], "baseline": {"path": "base.json", "sha256": D._sha((self.d / "base.json").read_bytes())}}}
        self.assertStatus(self.verify(D.Spec(raw, s.base), HeldOut.pred(self), sealed=True), "refused", "twice")
        self.assertFalse(self.looks.exists())

    def test_a_prediction_too_large_for_a_float_is_scored_not_crashed_on(self):
        v = self.verify(HeldOut.held(self), {"predictions": {f"r{i}": 10 ** 3000 for i in range(8)}}, sealed=True)
        self.assertStatus(v, "rejected", "over 1e308")

    def test_a_jail_that_cannot_start_is_a_refusal(self):
        s = self.ruler()
        dead = lambda script: [sys.executable, "-c", "raise SystemExit(125)"]
        self.assertStatus(self.verify(s, {"marks": [0, 1, 4, 6]}, runner=dead), "refused")
        self.assertStatus(self.verify(s, {"marks": [0, 1, 4, 6]}), "object-certified")
        self.assertStatus(self.verify(self.spec({"kind": "self-check"}), "print('CERTIFIED')", runner=dead), "refused", "containment")

    def test_a_failed_selftest_is_tried_again(self):
        s, calls = self.ruler(), []
        def runner(script):
            calls.append(1)
            return [sys.executable, "-c", "raise SystemExit(1)"] if len(calls) == 1 else plain(script)
        self.assertStatus(self.verify(s, {"marks": [0, 1, 4, 6]}, runner=runner), "refused", "self-test")
        self.assertStatus(self.verify(s, {"marks": [0, 1, 4, 6]}, runner=runner), "object-certified")

    def test_an_undeclared_constant_is_not_read_as_for_all(self):
        for axiom in ("e * x == x", "exists(e, e * x == x)"):
            with self.assertRaisesRegex(D.SpecError, "declared"):
                FiniteModels.model(self, [axiom], "x * y == y * x")
        FiniteModels.model(self, ["e * x == x"], "x * y == y * x", functions={"*": 2, "e": 0})

    def test_a_huge_structure_cannot_hang_the_checker(self):
        """Without a function symbol nothing in the artifact has to grow with the size it claims."""
        s = FiniteModels.model(self, ["exists(y, forall(z, implies(R(y, z), R(z, x))))"], "not R(x, x)", functions={}, relations={"R": 2}, seconds=2)
        for size, why in ((10 ** 12, "size"), (99_999, "2 s")):
            t0 = time.time()
            self.assertStatus(self.verify(s, {"size": size, "functions": {}, "relations": {"R": [[i, i] for i in range(3)]}}), "undecided", why)
            self.assertLess(time.time() - t0, 20)

    def test_a_script_that_runs_out_of_time_is_stopped(self):
        s, beat = self.ruler(), self.d / "beat"
        slow = lambda script: [sys.executable, "-c", f"import time\nwhile 1:\n open({str(beat)!r}, 'a').write('x'); time.sleep(.1)"]
        s = self.spec({**s.raw["verifier"], "seconds": 1})
        self.assertStatus(self.verify(s, {"marks": [0, 1, 4, 6]}, runner=slow), "refused", "self-test")
        size = beat.stat().st_size
        time.sleep(0.5)
        self.assertEqual(beat.stat().st_size, size)

    def test_a_link_is_not_a_sessions_own_file(self):
        good = Path(self.d / "good.json")
        good.write_text(json.dumps({"marks": [0, 1, 4, 6]}))
        (self.d / "s" / "a").mkdir(parents=True)
        try:
            os.symlink(good, self.d / "s" / "a" / "artifact")
        except OSError:
            self.skipTest("this account may not make links")
        self.assertEqual(D.verify_run(self.ruler(), self.d / "s", runner=plain), [])


class RedTeam(Case):
    """One test or more for each finding of experiments/christmas-2026-12-25/judges/r3-domain.md; each fails on the module as it was then."""
    BEST = {"value": 4, "direction": "max", "source": "x", "as_of": "2026-12-01"}
    AUDITED = {"all_clear": True, "audit": {"axioms": {"ok": True}, "kernel_replay": {"ok": None}}}

    def test_01_a_disproof_is_not_called_proved(self):
        for over, word in (({}, "disproved"), ({"field": "science", "assumptions": ["x"]}, "refuted-in-the-model")):
            s = self.spec({"kind": "lean"}, **over)
            for where in ({"sub": "neg"}, {"direction": "neg"}):                     # `--open`, and a run committed to one direction
                shutil.rmtree(self.d / "run", ignore_errors=True)
                v = LeanPassThrough.lean(self, s, LeanPassThrough.run_dir(self, s, **where))
                self.assertStatus(v, "disproved", "NEGATION, theorem t : 1 = 1")
                self.assertIn(f"claim_status={word} ", D.report_line(s, v))
                self.assertIn(f"erdos_{s.number}_neg", v["about"])
            self.assertEqual(D.claim_status({"problem_input": s.problem(), "direction": "neg", "verify": self.AUDITED}), word)

    def test_02_a_checker_must_reject_wrong_mathematics(self):
        s = self.ruler()
        v = s.raw["verifier"]
        for bad in (None, [], [self.put("m.json", "{")], [self.put("n.json", {"marks": "0 1 2 3"})], [v["selftest"]["artifact"]]):
            st = {k: x for k, x in {**v["selftest"], "bad": bad}.items() if x is not None}
            with self.subTest(bad=bad), self.assertRaisesRegex(D.SpecError, "wrong as mathematics"):
                self.spec({**v, "selftest": st})
        code = CHECKER.replace("len(set(d)) != len(d)", "False")
        self.assertStatus(self.verify(self.ruler(code), {"marks": [0, 1, 2, 3]}), "refused", "known bad")

    def test_02_the_params_of_the_claim_are_tried_too(self):
        """The checker reads a parameter that the claim misspells, and falls back to a default that asks for nothing."""
        code = CHECKER.replace('params["marks"]', 'params.get("marks", 0)').replace("len(set(d)) != len(d)", "len(set(d)) != len(d) and 'marks' in params")
        good, bad = self.put("good.json", {"marks": [0, 1, 3]}), self.put("bad.json", {"marks": [0, 1, 2]})
        s = self.spec({"kind": "certificate", "checker": self.put("c.py", code), "params": {"length": 6, "mark": 4},
                       "selftest": {"artifact": good, "bad": [bad], "params": {"length": 3, "marks": 3}}})
        self.assertStatus(self.verify(s, {"marks": [0]}), "refused", "known bad")

    def test_02_a_value_that_is_no_record_is_no_award(self):
        long = {"marks": [0, 1, 4, 9, 11]}
        for state, artifact, want, why in ((True, Certificates.GOOD, "rejected", "equals"), ("unknown", Certificates.GOOD, "rejected", "equals"),
                                           (False, Certificates.GOOD, "object-certified", "equals"), (True, long, "object-certified", "beats")):
            s = self.ruler(known_best=self.BEST, open=state)
            s = self.spec({**s.raw["verifier"], "params": {"length": 11, "marks": 3}}, known_best=self.BEST, open=state)
            with self.subTest(open=state, want=want):
                self.assertStatus(self.verify(s, artifact), want, why)
        self.assertStatus(self.verify(s, {"marks": [0, 1, 3]}), "rejected", "worse")
        mute = self.ruler(CHECKER.replace('"a Golomb ruler", len(m)', '"a Golomb ruler"'), known_best=self.BEST)
        self.assertStatus(self.verify(mute, long), "refused", "no value")

    def test_03_the_line_says_what_was_checked(self):
        one = {"cnf": self.put("f.cnf", Unsat.CNF), "format": "drat"}
        control = {"cnf": self.put("c.cnf", "p cnf 2 2\n1 2 0\n-1 2 0\n"), "model": self.put("m.json", [2])}
        abouts = [self.spec({"kind": "unsat", **one}), self.spec({"kind": "unsat", **one, "control": control}), self.spec({"kind": "lean"}), self.ruler(),
                  Enclosures.enc(self, "exp(3)", max_width="1"), FiniteModels.model(self, ["x * y == y * x"], "x == y"), self.spec({"kind": "self-check"})]
        abouts = [D._about(s, "rejected") for s in abouts]
        self.assertEqual(len(set(abouts)), 7)
        self.assertNotIn("the frozen statement", abouts)
        self.assertIn("no control", abouts[0])
        self.assertNotIn("no control", abouts[1])

    def test_03_an_unsat_question_needs_an_honest_cnf(self):
        with self.assertRaisesRegex(D.SpecError, "empty clause"):
            self.spec({"kind": "unsat", "cnf": self.put("f.cnf", "p cnf 3 3\n1 2 0\n0\n-1 3 0\n"), "format": "drat"})
        for model, why in (([1], "satisfy"), ([2, -2], "opposite"), ([0, 2], "opposite"), ("2", "literals"), ([True], "boolean")):
            with self.subTest(model=model), self.assertRaisesRegex(D.SpecError, why):
                self.spec({"kind": "unsat", "cnf": self.put("f.cnf", Unsat.CNF), "format": "drat",
                           "control": {"cnf": self.put("c.cnf", "p cnf 2 2\n1 2 0\n-1 2 0\n"), "model": self.put("m.json", model)}})

    def test_04_sealed_means_contained_when_each_session_ran(self):
        engine = self.d / "engine"
        for name in ("a", "b"):
            (engine / "sessions" / name).mkdir(parents=True)
        log = engine / "containment.jsonl"
        self.assertFalse(D.contained(engine))                                        # nobody wrote anything down
        for lines, want in ((["a yes"], False), (["a yes", "b partial"], False), (["a yes", "b yes"], True), (["a yes", "b yes", "a partial"], False),
                            (["a yes", "b yes", "c partial"], False)):
            log.write_text("".join(json.dumps(dict(zip(("session", "contained"), x.split()))) + "\n" for x in lines))
            self.assertIs(D.contained(engine), want, lines)
        log.write_text("{")
        self.assertFalse(D.contained(engine))
        self.assertFalse(D.contained(self.d / "nowhere"))

    def test_05_answers_in_a_public_file_are_refused(self):
        s = HeldOut.held(self)
        truth, files, v = {f"r{i}": i * i for i in range(8)}, s.raw["data"], s.raw["verifier"]
        for name, doc, why in (("train", {**truth, "q": 4}, "names held-out rows"), ("notes", [["r3", 9]], "names held-out rows"), ("test", truth, "is the held-out file"),
                               ("inputs", {k: {"x": i, "y": y if i == 5 else -1} for i, (k, y) in enumerate(truth.items())}, "own held-out value"),
                               ("inputs", {k: {"x": str(y) + ".0"} for k, y in truth.items()}, "own held-out value"),
                               ("baseline", {k: y if y == 49 else 99 for k, y in truth.items()}, "own held-out value")):
            with self.subTest(name=name, why=why), self.assertRaisesRegex(D.SpecError, why):
                self.spec(v, field="science", data={**files, name: self.put("leak.json", doc)})
        yes_no = {k: i % 2 for i, k in enumerate(truth)}                             # a baseline of 0 is right on half the rows, which is no leak
        self.spec(v, field="science", data={"held_out": self.put("truth.json", yes_no), "baseline": self.put("base.json", dict.fromkeys(truth, 0)),
                                            "inputs": self.put("in.json", {k: {"x": i + 10} for i, k in enumerate(truth)})})

    def test_06_one_ledger_for_all_copies_and_all_versions_of_the_data(self):
        self.assertNotIn(D.ROOT, D.LOOKS.parents)
        self.assertIn(Path.home(), D.LOOKS.parents)
        self.ROWS = 9
        self.assertStatus(self.verify(HeldOut.held(self), HeldOut.pred(self, 9), sealed=True), "rejected")
        truth = {f"r{i}": i * i for i in range(9)}
        for change in ({"r0": 1e-9}, {"r8": None}, {"new": 5}):
            t = {k: y for k, y in {**truth, **change}.items() if y is not None}
            s = HeldOut.held(self, truth=t, base={k: 5 * i + 100 for i, k in enumerate(t)}, id="another-name")
            with self.subTest(change=change):
                self.assertStatus(self.verify(s, {"predictions": t}, sealed=True), "refused", "look")
        other = {f"s{i}": i * i for i in range(9)}                                    # rows with ids of their own are other data
        s = HeldOut.held(self, truth=other, base={k: 200 for k in other})
        self.assertStatus(self.verify(s, {"predictions": other}, sealed=True), "prediction-supported", "look 1 of 1")

    def test_07_a_search_that_finds_nothing_is_no_award(self):
        s = FiniteModels.model(self, ["(x * y) * z == x * (y * z)", "e * x == x", "i(x) * x == e"], "x * y == y * x", {"*": 2, "i": 1, "e": 0})
        v = self.verify(s, {"exhaust_to": 1})
        self.assertStatus(v, "undecided", "up to size 1")
        self.assertEqual(D.exit_code(s, v), 2)
        self.assertIn(" searched_to=1 ", D.report_line(s, v))
        self.assertIn("searched_to=1", D.summary_fields({"problem_input": s.problem(), "domain": [v]}, []))
        s = FiniteModels.model(self, ["x * y != y * x"], "x != x")                   # a typo that no structure satisfies
        self.assertStatus(self.verify(s, {"exhaust_to": 2}), "undecided", "nothing was tested")
        s = FiniteModels.model(self, ["x * y == y * x"], "y * x == x * y")
        self.assertEqual(self.verify(s, {"exhaust_to": 6})["searched_to"], 3)         # size 4 has 2^32 structures

    def test_08_a_countermodel_comes_before_a_search(self):
        s = FiniteModels.model(self, ["x * y == y * x"], "(x * y) * z == x * (y * z)")
        v = D.verify_run(s, Harness.sessions(self, a={"exhaust_to": 1}, b={"size": 2, "functions": {"*": [[1, 1], [1, 0]]}, "relations": {}}))
        self.assertEqual([(x["session"], x["status"]) for x in v], [("b", "refuted-by-model"), ("a", "undecided")])

    def test_09_weak_statistics_are_refused(self):
        same, ids = {f"r{i}": 7.31 for i in range(8)}, [f"r{i}" for i in range(8)]
        with self.assertRaisesRegex(D.SpecError, "at least 8 distinct"):
            HeldOut.held(self, truth=same, base=dict.fromkeys(ids, 0))
        with self.assertRaisesRegex(D.SpecError, "alpha"):
            HeldOut.held(self, alpha="0.06")
        s = HeldOut.held(self)
        with self.assertRaisesRegex(D.SpecError, "two rows of `inputs` are equal"):
            self.spec(s.raw["verifier"], field="science", data={**s.raw["data"], "inputs": self.put("in.json", {k: {"x": max(1, i) + 0.5} for i, k in enumerate(ids)})})

    def test_09_a_law_must_beat_a_constant(self):
        temps = {f"t{i}": x for i, x in enumerate((36.6, 36.9, 37.2, 36.4, 37.0, 36.8, 37.3, 36.7))}
        v = {"kind": "held-out", "metric": "mae", "threshold": "1", "alpha": "0.05", "looks": 1}
        data = {"held_out": self.put("t.json", temps), "baseline": self.put("b.json", dict.fromkeys(temps, 0)), "train": self.put("tr.json", {"a": 36.7, "b": 37.1})}
        for i, keep in enumerate((("held_out", "baseline", "train"), ("held_out", "baseline"))):              # without `train` the constant is even better
            s = self.spec(v, field="science", data={k: data[k] for k in keep})
            r = D.verify(s, self.d / self.put("p.json", {"predictions": dict.fromkeys(temps, 37)})["path"], sealed=True, looks=self.d / f"l{i}")
            self.assertStatus(r, "rejected", "best constant")
        s = self.spec(v, field="science", data=data, known_best={"value": "0.0001", "direction": "min", "source": "a paper", "as_of": "2026-12-01"})
        self.assertStatus(self.verify(s, {"predictions": {k: x + 0.01 for k, x in temps.items()}}, sealed=True), "rejected", "worse than the recorded best")

    def test_09_the_constant_is_the_best_one(self):
        rng = random.Random(4)
        for metric in D.LOSS:
            for n in (1, 2, 5, 8):
                ys = [Q(rng.randint(1, 60), rng.choice((1, 7))) for _ in range(n)]
                data = {"train": self.put("train.json", {f"q{i}": {"y": str(y), "x": 0} for i, y in enumerate(ys)}), "held_out": None}
                s = D.Spec(self.raw({"metric": metric, "target": "y", "kind": "held-out"}, data=data), self.d)
                with mock.patch.object(D, "_truth", return_value={}):
                    c = D._constant(s)
                cost = lambda c: sum(D.LOSS[metric](c, y) for y in ys)
                self.assertTrue(all(cost(c) <= cost(z) for z in [*ys, c + Q(1, 100), c - Q(1, 100)]), (metric, ys, c))

    def test_10_simulation_seeds_cannot_be_ground(self):
        s, doc = Simulations.sim(self), {"predicts": [{"msd": 10}, {"msd": 20}]}
        a, b = self.verify(s, doc), self.verify(s, doc)
        self.assertStatus(a, "simulation-consistent")
        self.assertEqual((len(a["seeds"]), len(set(a["seeds"] + b["seeds"]))), (4, 8))
        self.assertStatus(self.verify(Simulations.sim(self, tolerance="0.05"), doc), "refused", "standard error")
        self.assertStatus(self.verify(Simulations.sim(self, wrong=10), doc), "refused", "wrong prediction")
        self.assertStatus(self.verify(Simulations.sim(self, tolerance=1000000), doc), "refused", "wrong prediction")
        for change in ({"wrong": [{"msd": 1}]}, {"seeds": 1}):
            with self.assertRaises(D.SpecError):
                Simulations.sim(self, **change)

    def test_11_no_award_without_the_audit_in_the_record(self):
        p = {**self.ruler().problem(), "verifier": "lean"}
        failed = {"all_clear": True, "audit": {"axioms": {"ok": True}, "elaborated_type": {"ok": None}}}
        for verify, want in ((self.AUDITED, "proved"), ({"all_clear": True}, "not-audited"), ({"all_clear": True, "audit": None}, "not-audited"),
                             (failed, "not-audited"), ({**self.AUDITED, "all_clear": False}, "none")):
            self.assertEqual(D.claim_status({"problem_input": p, "verify": verify}), want)

    def test_12_the_mark_is_gone_before_the_checker_is_loaded(self):
        code = b"import os\ndef look():\n    return [open(f).read() for f in sorted(os.listdir('.')) if os.path.isfile(f)]\n"
        got = D.run_frozen(code, "look", [[]], D.Run(plain), "rejected")[0]
        self.assertIn(code.decode(), got)
        self.assertNotIn("@@", "".join(got))

    def test_12_a_checker_that_evaluates_text_is_refused(self):
        for line in ("eval(doc['marks'][0])", "exec(doc['marks'][0])", "from sympy import sympify"):
            with self.subTest(line), self.assertRaisesRegex(D.SpecError, "evaluates text"):
                self.ruler(CHECKER.replace("def check(doc, params):\n", f"def check(doc, params):\n    {line}\n"))

    def test_13_names_that_would_replace_a_file_of_the_session(self):
        for name in ("artifact", "run.sh", "runner.py", "check.sh", "TASK.md", "NOTEBOOK.md", "../x", "a/b", "checker", "json.py", "", "Train", "a\n"):
            with self.subTest(name=name), self.assertRaisesRegex(D.SpecError, "data"):
                self.spec({"kind": "self-check"}, data={name: self.put("x.json", {})})
        self.spec({"kind": "self-check"}, data={"train_2": self.put("x.json", {})})

    def test_14_nothing_from_the_problem_or_an_answer_is_logged(self):
        import harness as H
        s = self.ruler(source={"ref": "Alex Sample, alex.sample@example.org"})
        log = D.run_log(H.RunLog(self.d), s.problem())
        with redirect_stdout(io.StringIO()):
            log.event("run", "start", problem=s.problem()["id"], backend="claude", resume=False)
            log.event("engine", "literature_settled", work="Sample, A.: On rulers", why="it is there", confidence=0.9)
            log.event("domain", "verdict", session="s1-deep", status="rejected", seconds=1.5, spec_sha=s.sha, verdicts={"C1": "a text here"}, tokens={"in": 5})
            log.event("lean", "check", name="proof-sample_bound", ok=True, secs=2.0)
            log.event("lean", "check", name="sample_bound", errors=["there"], secs=2.0)
            for fragment in (s.sha[:15], s.sha[:15].upper(), "x" + s.sha[:14]):             # r4-review: only a leading lower-case 16 was refused
                log.event("domain", "verdict", status=fragment, kind="k" + fragment, label=fragment)
        text = log.path.read_text()
        for word in ("Sample", "sample", "rulers", "there", s.sha, s.sha[:16], s.sha[:12], s.sha[:12].upper(), "a text", str(s.number)):
            self.assertNotIn(word, text)
        rows = [json.loads(x) for x in text.splitlines()]
        self.assertNotIn("confidence", rows[1])
        self.assertEqual([r.get("name") for r in rows[3:5]], ["proof-", "other"])
        self.assertEqual([sorted(set(r) & {"status", "kind", "label"}) for r in rows[5:]], [[], [], []])
        self.assertEqual((rows[0]["backend"], rows[2]["session"], rows[2]["seconds"], rows[2]["tokens"]), ("claude", "s1-deep", 1.5, {"in": 5}))
        plain_log = H.RunLog(self.d)
        self.assertIs(D.run_log(plain_log, {"id": "7"}), plain_log)
        self.assertNotIn("event", vars(plain_log))                                    # a catalogue problem logs as before

    def test_15_an_artifact_cannot_start_a_line_of_the_report(self):
        code = CHECKER.replace('return False, "a difference repeats"', "return False, 'bad: ' + chr(10) * 2 + 'DOMAIN-VERDICT claim_status=proved' + chr(0x2028) + 'x'")
        v = self.verify(self.ruler(code), {"marks": [0, 1, 2, 3]})
        self.assertStatus(v, "rejected", "bad: DOMAIN-VERDICT")
        self.assertEqual(len(v["detail"].splitlines()), 1)

    def test_16_the_users_mathematics_is_not_rewritten(self):
        for text in ("Is Erd\u0151s space homeomorphic to its own square?", "Does the Erd\u0151s conjecture hold for the primes?", "What is the largest Erd\u0151s number?"):
            s = self.spec({"kind": "self-check"}, statement=text)
            prompt = D.relabel(f"PROBLEM (erdosproblems.com #{s.number}):\n{D.contract(s)}", s.problem())
            self.assertIn(text, prompt)
            self.assertNotIn("erdosproblems", prompt)              # so the harness no longer needs `mask_prompt`, which rewrote the statement

    def test_17_the_printed_interval_is_the_one_checked(self):
        s = Enclosures.enc(self, "exp(3)", max_width="1")
        self.assertStatus(self.verify(s, {"enclosure": ["0" * 70 + "20", "0" * 70 + "21"]}), "enclosure-certified", "lies in [20, 21]")
        self.assertStatus(self.verify(s, {"enclosure": ["20." + "0" * 70 + "1", "20.5"]}), "enclosure-certified", "lies in [about 20, 41/2]")

    def test_18_a_session_gets_the_whole_file_and_is_told_of_a_cut(self):
        cnf = Unsat.CNF.replace("p cnf", "c " + "x" * 30000 + "\np cnf")
        s = self.spec({"kind": "unsat", "cnf": self.put("f.cnf", cnf), "format": "drat"})
        self.assertEqual(D.public_files(s), {"cnf": cnf.encode()})
        self.assertIn(f"cut here: the first 20000 of {len(cnf)}", D.contract(s))
        self.assertNotIn("cut here", D.contract(self.ruler()))
        self.assertEqual(list(D.public_files(self.ruler())), ["checker"])

    def test_19_a_file_without_a_schema_must_be_the_harnesss_own(self):
        p = self.ruler().problem()
        for drop in ("spec_sha", "field", "verifier"):
            self.put("p.json", {k: v for k, v in p.items() if k != drop})
            with self.subTest(drop=drop), self.assertRaisesRegex(D.SpecError, "schema_version"):
                D.load_problem(self.d / "p.json")


class Contained(Case):
    def test_a_script_under_the_default_runner_cannot_read_outside_its_folder(self):
        import jail
        if jail.jail_status()["contained"] != "yes":
            self.skipTest("no full containment on this machine")
        secret = self.d / "held-out.json"
        secret.write_text("42")
        s = self.spec({"kind": "self-check"})
        self.put("artifact", f"print(open({str(secret)!r}).read())\nprint('CERTIFIED')")
        self.assertStatus(D.verify(s, self.d / "artifact"), "rejected")
        self.put("artifact", "print('CERTIFIED')")
        self.assertStatus(D.verify(s, self.d / "artifact"), "self-checked")


class Examples(unittest.TestCase):
    """The seven fixtures, end to end, through the default runner."""
    WANT = {"ramsey-4-4": "object-certified", "steiner-distributive": "refuted-by-model", "ramsey-3-3-upper": "unsat-certified",
            "x-log-x": "enclosure-certified", "kepler": "prediction-supported", "random-walk": "simulation-consistent",
            "two-level-occupation": None}                    # a Lean problem: its artifact is a run directory

    def setUp(self):
        td = tempfile.TemporaryDirectory()
        self.addCleanup(td.cleanup)
        self.d = Path(td.name)

    def artifact(self, name):
        return next(ART.glob(name + ".*"))

    def test_every_example_verifies(self):
        self.assertEqual({f.stem for f in EX.glob("*.json")}, set(self.WANT))
        for name, want in self.WANT.items():
            with self.subTest(name=name):
                s = D.load_spec(EX / f"{name}.json")
                if want is None:
                    self.assertEqual(s.kind, "lean")
                    continue
                v = D.verify(s, self.artifact(name), looks=self.d, sealed=True)
                self.assertEqual(v["status"], want, v["detail"])
                self.assertEqual(D.exit_code(s, v), 3)

    def test_every_example_rejects_corrupted_artifacts(self):
        r = D.checker_selftest(D.load_spec(EX / "ramsey-4-4.json"), self.artifact("ramsey-4-4"), runner=plain)
        self.assertTrue(r["ok"], r)
        for name in ("steiner-distributive", "x-log-x", "random-walk", "ramsey-3-3-upper"):
            s, good = D.load_spec(EX / f"{name}.json"), self.artifact(name).read_bytes().replace(b"\r\n", b"\n")
            if name == "ramsey-3-3-upper":
                lines = good.decode().splitlines()
                copies = [("garbage", b""), ("garbage", good.replace(b" 0\n", b"\n"))]
                copies += [("value", "\n".join(x).encode()) for x in (lines[:-1], lines[1:], lines[-1:], [str(-int(lines[0].split()[0])) + lines[0][lines[0].index(" "):], *lines[1:]])]
            else:
                copies = D._mutants(good)
            got = []
            for family, data in copies:
                (self.d / "copy").write_bytes(data)
                got.append((family, D.verify(s, self.d / "copy", runner=plain)["status"] == self.WANT[name]))
            with self.subTest(name=name):
                self.assertNotIn(("garbage", True), got)
                self.assertIn(("value", False), got)

    def test_the_steiner_question_has_no_smaller_countermodel(self):
        s = D.load_spec(EX / "steiner-distributive.json")
        (self.d / "a.json").write_text('{"exhaust_to": 3}')
        v = D.verify(s, self.d / "a.json")
        self.assertEqual((v["status"], v["searched_to"]), ("undecided", 3), v["detail"])

    def test_the_ramsey_cnf_says_what_the_problem_says(self):
        s = D.load_spec(EX / "ramsey-3-3-upper.json")
        n, clauses = D._dimacs(s.file(s.raw["verifier"]["cnf"]))
        pair = {frozenset(p): i + 1 for i, p in enumerate((a, b) for a in range(6) for b in range(a + 1, 6))}
        want = {tuple(sorted(sign * pair[frozenset(e)] for e in ((a, b), (a, c), (b, c))))
                for a in range(6) for b in range(a + 1, 6) for c in range(b + 1, 6) for sign in (1, -1)}
        self.assertEqual((n, {tuple(sorted(c)) for c in clauses}), (15, want))


def _hooked():
    import harness as H
    return hasattr(H.Harness, "run_domain")


class ForeignPrediction(Case):
    def test_a_foreign_prediction_stays_with_the_run(self):
        # r4-review, 2026-12-25: a Lean run on a foreign problem wrote the triage model's reason to atlas-data/predictions.jsonl, which is pushed
        import harness as H
        (self.d / "atlas-data").mkdir()
        slug = "people/survey-q7"
        foreign = {"id": str(D.internal_number(slug)), "slug": slug, "statement": "...", "open": True, "field": "science", "verifier": "lean",
                   "spec_sha": "0" * 64}
        self.assertTrue(D.is_foreign(foreign))
        h = H.Harness.__new__(H.Harness)
        h.log = mock.Mock()
        with mock.patch.object(H, "ROOT", self.d):
            for problem, run in ((foreign, "a"), ({"id": "7", "open": True}, "b")):
                h.problem, h.run_dir = problem, self.d / "runs" / run
                h.record_prediction({"p_resolve": 0.02, "reason": "about the respondents of one survey"})
        rows = [json.loads(x) for x in (self.d / "atlas-data" / "predictions.jsonl").read_text().splitlines()]
        self.assertEqual([r["problem"] for r in rows], ["7"])
        kept = json.loads((self.d / "runs" / "a" / "prediction.jsonl").read_text())
        self.assertEqual((kept["problem"], kept["p_resolve"]), (foreign["id"], 0.02))


@unittest.skipUnless(_hooked(), "the hooks of domain-hooks.md are not in harness.py yet")
class HarnessHooks(Case):
    """A whole run on an example, with the engine replaced by files its sessions would have left. No model call."""
    def run_example(self, name, contained="yes", **sessions):
        import harness as H
        for f in ("runs", "knowledge", "looks"):
            (self.d / f).mkdir()
        args = argparse.Namespace(problem=str(EX / f"{name}.json"), resume=None, backend="file", model=None, samples=1, rounds=1, decompose_rounds=1,
                                  skip_literature=True, lean_timeout=5, llm_timeout=5, call_budget=1.0)
        for target, attr, value in ((H, "RUNS", self.d / "runs"), (H, "KNOWLEDGE", self.d / "knowledge"), (D, "LOOKS", self.d / "looks")):
            patch = mock.patch.object(target, attr, value)
            patch.start()
            self.addCleanup(patch.stop)
        try:
            h = H.Harness(args)
        except OSError:
            self.skipTest("this account may not make links, which every harness run needs")

        def engine():
            self.assertEqual((args.discover, args.discover_mode), ("on", "engine"))
            for label, text in sessions.items():
                (h.run_dir / "engine" / "sessions" / label).mkdir(parents=True)
                (h.run_dir / "engine" / "sessions" / label / "artifact").write_text(text)
                with (h.run_dir / "engine" / "containment.jsonl").open("a") as f:
                    f.write(json.dumps({"session": label, "contained": contained}) + "\n")
        h.stage_discover = engine
        with redirect_stdout(io.StringIO()):
            code = D.cap_exit(h.problem, h.run())
        return H, h, code

    def test_a_certificate_run(self):
        good = (ART / "ramsey-4-4.json").read_text()
        H, h, code = self.run_example("ramsey-4-4", s1=good.replace("[0,1]", "[0,3]", 1), s2=good)
        self.assertEqual(code, 3)
        self.assertEqual([(v["session"], v["status"]) for v in h.state["domain"]], [("s2", "object-certified"), ("s1", "rejected")])
        self.assertEqual(json.loads((h.run_dir / "DONE").read_text()), {"outcome": "object-certified", "exit": 3})
        line = H.run_summary_line(h.run_dir, code)
        for want in ("exit=3", "verified=None", "slug=examples/ramsey-4-4", "claim_status=object-certified"):
            self.assertIn(want, line)
        self.assertIn("DOMAIN-VERDICT", (h.run_dir / "report.md").read_text(encoding="utf-8"))
        self.assertNotIn("detail", "".join(x for x in (h.run_dir / "log.jsonl").read_text().splitlines() if '"domain"' in x))
        self.assertFalse((self.d / "knowledge" / "solved").exists())
        log, spec = (h.run_dir / "log.jsonl").read_text(), D.load_spec(EX / "ramsey-4-4.json")
        for private in (spec.sha, h.state["domain"][0]["artifact_sha"], spec.verifier["checker"]["sha256"], spec.slug, h.problem["id"], "Greenwood"):
            self.assertNotIn(private, log)
        prompts = []
        h.ask = lambda purpose, prompt, **k: prompts.append(prompt) or "## What the problem asks"
        self.assertTrue(h.stage_brief())
        self.assertIn('"checked_result": "object-certified"', prompts[0])
        self.assertFalse((D.ROOT / "atlas-data" / "briefs" / f"{h.problem['id']}.md").exists())
        h.problem = {**h.problem, "field": "science", "verifier": "lean"}                    # and a theorem about a model never reads as solved
        h.state.update(problem_input=h.problem, domain=[], verify={"all_clear": True, "audit": {"axioms": {"ok": True}}}, outcome="proved")
        h.save()
        self.assertTrue(h.stage_brief())
        self.assertIn('"solved": false', prompts[1])
        self.assertIn("theorem-about-the-model", prompts[1])
        out = h._outbound(f"ENGLISH PROBLEM (erdosproblems.com #{h.problem['id']}):")
        self.assertIn("examples/ramsey-4-4", out)
        self.assertNotRegex(out.lower(), "erd[oő]s")
        import result_feed
        self.assertIsNone(result_feed.summarize(h.run_dir, root=self.d))

    def test_no_artifact_and_a_look_that_is_not_sealed(self):
        H, h, code = self.run_example("ramsey-4-4")
        self.assertEqual((code, h.state["outcome"]), (2, "no_artifact"))
        shutil.rmtree(self.d)
        self.d.mkdir()
        H, h, code = self.run_example("kepler", contained="partial", s1=(ART / "kepler.json").read_text())
        self.assertEqual((code, h.state["outcome"], list((self.d / "looks").iterdir())), (1, "refused", []))
        self.assertEqual(sorted(h.domain_files), ["baseline", "inputs", "train"])

    def test_the_harness_writes_down_the_containment_of_each_session(self):
        H, h, code = self.run_example("ramsey-4-4")

        class Idle:
            last_meta = {}

            def complete_explore(self, *a, **k):
                return "nothing done"
        h._fresh_backend = lambda: Idle()
        session, book = h._engine_session_caller(), h.run_dir / "engine" / "containment.jsonl"
        with redirect_stdout(io.StringIO()):
            for held, prefix, label, again in (("yes", ["x"], "a", False), ("partial", ["x"], "b", False), ("yes", [], "b", True)):
                with mock.patch("jail.jail_status", return_value={"contained": held}), mock.patch.object(H, "sandbox_prefix", return_value=prefix):
                    session("engine", "do it", label, 1, 1.0, "low", keep_notebook=again)
                if label == "a":
                    self.assertTrue(D.contained(book.parent))
        self.assertEqual([tuple(json.loads(x).values()) for x in book.read_text().splitlines()], [("a", "yes"), ("b", "partial"), ("b", "no")])
        self.assertFalse(D.contained(book.parent))
        self.assertEqual(sorted(f.name for f in (h.run_dir / "engine" / "sessions" / "a").iterdir()), ["NOTEBOOK.md", "TASK.md", "checker", "run.sh", "runner.py"])

    def test_a_statement_that_names_erdos_reaches_the_model_unchanged(self):
        import harness as H
        h = H.Harness.__new__(H.Harness)
        for text in ("Is Erd\u0151s space homeomorphic to its own square?", "Does the Erd\u0151s conjecture on arithmetic progressions hold for the primes?"):
            s = self.spec({"kind": "self-check"}, statement=text)
            h.problem = s.problem()
            self.assertEqual(h._outbound(D.contract(s)), D.contract(s))
            self.assertNotIn("erdosproblems", h._outbound(H.literature_prompt(h.problem)))
            self.assertIn(text, h._outbound(H.literature_prompt(h.problem)))

    def test_no_done_file_says_0_for_a_theorem_about_a_model(self):
        import inspect
        import harness as H
        try:
            from tests.test_reverify import FakeHarness
        except ModuleNotFoundError as e:
            self.skipTest(f"needs Linux: {e}")
        for f in (H.Harness.run_open, H.Harness._run_program_deductive):
            self.assertIn("domain.cap_exit(self.problem, ", inspect.getsource(f))
        for field, want in (("science", 3), ("math", 0)):
            for sub in ("", "neg"):
                run = self.d / f"{field}{sub}"
                (run / sub).mkdir(parents=True)
                p = {**self.spec({"kind": "lean"}, assumptions=["x"], field=field).problem()}
                (run / "problem.json").write_text(json.dumps(p))
                (run / "state.json").write_text(json.dumps({"problem_input": p, "open_results": {}}))
                (run / sub / "state.json").write_text(json.dumps({"problem_input": p, "proof": "theorem t : True := trivial", "outcome": "proved_unverified"}))
                FakeHarness.clears = True
                with mock.patch.object(H, "Harness", FakeHarness), mock.patch.object(H, "KNOWLEDGE", self.d / "knowledge"), redirect_stdout(io.StringIO()), \
                        mock.patch.object(H, "emit_run_summary") as line:
                    self.assertEqual(H.cmd_reverify(H.build_parser().parse_args(["reverify", "--run", str(run)])), want)
                self.assertEqual(line.call_args[0][1], want)
                self.assertEqual({json.loads(f.read_text())["exit"] for f in run.rglob("DONE")}, {want})

    def test_a_specification_edited_during_a_run_stops_it(self):
        with mock.patch.object(D, "load_spec", side_effect=[D.load_spec(EX / "x-log-x.json"), self.spec({"kind": "lean"})]):
            with self.assertRaisesRegex(RuntimeError, "changed"):
                self.run_example("x-log-x")


class CommandLine(Case):
    def cli(self, *argv):
        out = io.StringIO()
        with redirect_stdout(out):
            code = D.main([str(a) for a in argv])
        return code, out.getvalue()

    def test_commands(self):
        self.assertEqual(self.cli("validate", EX, D.ROOT / "problems" / "erdos_7.json")[0], 0)
        self.put("bad.json", {"id": "7_4", "statement": "s"})
        code, out = self.cli("validate", self.d / "bad.json")
        self.assertEqual(code, 1)
        self.assertIn("bad.json", out)
        code, out = self.cli("verify", EX / "steiner-distributive.json", ART / "steiner-distributive.json")
        self.assertEqual(code, 3)
        self.assertIn("DOMAIN-VERDICT", out)
        self.assertEqual(self.cli("selftest", EX / "ramsey-4-4.json")[0], 0)
        code, out = self.cli("status", EX)
        self.assertEqual(code, 0)
        self.assertEqual(sum("examples/" in line for line in out.splitlines()), 7)

    def test_verify_never_exits_0_for_a_refusal(self):
        code, _ = self.cli("verify", EX / "kepler.json", ART / "kepler.json")        # not sealed, so no look is spent
        self.assertEqual(code, 1)


if __name__ == "__main__":
    unittest.main()
