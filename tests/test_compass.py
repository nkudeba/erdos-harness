"""compass.py: an idea is measured by a frozen ruler, the ruler is tested first, and held-out readings never reach a proposer."""
import json
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import compass as C
import harness as H
from test_engine import FRONTIER, LEAN, judge, notebook

# A toy: find a proper divisor. A quarter of the instances each have 2, 3, 5 and 7 as their only small prime; past the twelfth
# instance of a draw some have only 11, which nobody sees before a stress test.
RULER = '''
import random


def instances(size, seed, k):
    rng, out = random.Random(seed), []
    for i in range(k):
        p = 11 if i % 16 == 15 else [2, 3, 5, 7][i % 4]
        out.append({"n": p * (2310 * rng.randrange(size, 2 * size) + 13)})
    return out


def check(x, d):
    if type(d) is not int:
        return 0
    return 1 if 1 < d < x["n"] and x["n"] % d == 0 else 0


def decoys(size, seed, k):
    return [{"n": p} for p in [101, 103, 107, 109, 113, 127][:k]]
'''


def tries(*ps, extra="None"):
    return f"def solve(x):\n    for p in {list(ps)}:\n        if x['n'] % p == 0:\n            return p\n    return {extra}\n"


KNOWN = [{"name": "even", "code": tries(2), "about": "even numbers"}, {"name": "two-three", "code": tries(2, 3), "about": "2 and 3"}]
TASK = {"title": "divisor", "statement": "Every such number has a proper divisor.", "output": "Return a proper divisor of x['n'].",
        "train": [10 ** 4, 10 ** 5, 10 ** 6], "held": [10 ** 8, 10 ** 11], "k": 12, "seconds": 1.0}
FIVE, ALL = tries(2, 3, 5), tries(2, 3, 5, 7)
SMALL = ("def solve(x):\n    n = x['n']\n    if n > 4 * 10 ** 8:\n        return None\n    d = 2\n    while n % d:\n        d += 1\n"
         "    return d if d < n else None\n")
REWORDED = "def solve(x):\n    q = x['n'] // 2\n    return q if 2 * q == x['n'] else (3 if x['n'] % 3 == 0 else None)\n"


def known():
    return [dict(m) for m in KNOWN]


def fresh(**task):
    c = C.gate(RULER, known(), {**TASK, **task})
    assert c["ok"], c["problems"]
    return c


def idea(code, mechanism="Try one more prime.", theorem="Every such number has one."):
    return f"Some thinking.\n=== IDEA\nMECHANISM: {mechanism}\nTHEOREM: {theorem}\nWEAK POINT: larger primes.\n```python\n{code}```\n"


def ruler_text(ruler=RULER, ks=KNOWN):
    task = {k: v for k, v in TASK.items() if k != "statement"}
    return (f"=== TASK\n{json.dumps(task)}\n=== RULER\n```python\n{ruler}```\n"
            + "".join(f"=== KNOWN {m['name']}\n```python\n\"\"\"{m['about']}\"\"\"\n{m['code']}```\n" for m in ks))


@unittest.skipIf(sys.platform == "win32", "the sandbox does not hide files on Windows")
class Measured(unittest.TestCase):
    def test_a_sound_ruler_passes_and_its_ideas_get_one_word_each(self):
        c = fresh()
        word = lambda code: C.submit(c, code)["train"]["word"]
        self.assertEqual(word(REWORDED), "same wall")
        self.assertEqual(c["ideas"][-1]["train"]["wall"], "two-three")
        self.assertEqual(word(SMALL), "fades")
        self.assertEqual(word("def solve(x):\n    return 4\n"), "cold")
        self.assertEqual(word(FIVE), "warmer")
        self.assertEqual(word(ALL), "settles all")
        self.assertEqual(set(C.leftover(c, "held").values()), {0.0})

    def test_the_same_idea_twice_gains_nothing(self):
        c = fresh()
        self.assertEqual(C.submit(c, FIVE)["train"]["new"], 9)
        again = C.submit(c, "def solve(x):\n    return next((q for q in (5, 3, 2) if x['n'] % q == 0), None)\n")
        self.assertEqual((again["train"]["new"], again["train"]["word"]), (0, "cold"))
        self.assertIn("same program as i1", C.submit(c, FIVE + "\n\n")["why"])

    def test_a_ruler_that_cannot_be_trusted_is_refused(self):
        lax = RULER.replace("return 1 if 1 < d < x[\"n\"] and x[\"n\"] % d == 0 else 0", "return 1 if d > 1 else 0")
        pays = RULER.replace("        return 0\n", "        return 0.5\n", 1)
        blind = RULER.replace("return 1 if 1 < d < x[\"n\"] and x[\"n\"] % d == 0 else 0", "return 1 if x[\"n\"] % 5 else 0")
        easy = [KNOWN[0], {"name": "everything", "code": ALL, "about": ""}]
        for ruler, ks, words in ((lax, known(), "corrupted copies"), (pays, known(), "pays for garbage"), (blind, known(), "garbage"),
                                 (RULER, known()[::-1], "order is wrong"), (RULER, easy, "almost everything"),
                                 (RULER, known()[:1], "at least two known"), (RULER.replace("random.Random(seed)", "random.Random()"),
                                                                              known(), "same seed"),
                                 (RULER, [KNOWN[0], {"name": "idle", "code": "def solve(x):\n    return None\n", "about": ""}], "settles nothing")):
            c = C.gate(ruler, [dict(k) for k in ks], TASK)
            self.assertFalse(c["ok"], words)
            self.assertTrue(any(words in p for p in c["problems"]), (words, c["problems"]))

    def test_a_certificate_for_a_decoy_condemns_the_ruler(self):
        bad = RULER.replace("[101, 103, 107, 109, 113, 127]", "[102, 103, 107, 109, 113, 127]")     # 102 is even
        self.assertTrue(any("decoy" in p for p in C.gate(bad, known(), TASK)["problems"]))

    def test_an_idea_cannot_mark_itself(self):
        c = fresh()
        for code in ("def solve(x):\n    return True\n", "def solve(x):\n    return float('nan')\n", "def solve(x):\n    return [1] * 5\n",
                     "def solve(x):\n    print('{\"i\": 0, \"out\": 1}')\n    return 1\n", "def solve(x):\n    return x['n'] / 0\n"):
            self.assertEqual(C.submit(c, code)["train"]["coverage"], 0, code)
        self.assertIn("ZeroDivisionError", C.line(c["ideas"][-1]))
        self.assertIn("why", C.submit(c, "import os\ndef solve(x):\n    return os.getpid()\n"))
        slow = C.submit(fresh(seconds=0.2, k=8), "def solve(x):\n    while True:\n        pass\n")
        self.assertEqual((slow["train"]["coverage"], slow["late"]), (0, 24))

    def test_a_stress_test_finds_what_the_sample_missed(self):
        c = fresh()
        C.submit(c, ALL)
        rec = C.stress(c)
        self.assertEqual((rec["unsettled"], c["ideas"][0]["train"]["word"]), (15, "warmer"))
        self.assertGreater(sum(C.leftover(c, "train").values()), 0)
        self.assertIn("fresh instances defeat everything", C.board(c))
        self.assertEqual({len(m["marks"]["train"]) for m in c["known"] + c["ideas"]}, {len(c["train"]["xs"])})
        self.assertEqual(C.submit(c, tries(11))["train"]["word"], "warmer")

    def test_no_proposer_sees_a_held_out_reading_or_instance(self):
        c = fresh()
        reply = C.submit(c, FIVE, "five")
        shown = json.dumps(reply) + C.prompt(c, C.LENSES[0], C.pick_parents(c)) + C.note(c)
        for x in c["held"]["xs"]:
            self.assertNotIn(str(x["n"]), shown)
        self.assertNotIn("held", json.dumps(reply))
        with tempfile.TemporaryDirectory() as td:
            d = Path(td) / "toy"
            C.save(d, c)
            front = (d / "compass.json").read_text(encoding="utf-8")
            for x in c["held"]["xs"]:
                self.assertNotIn(str(x["n"]), front)
            self.assertNotIn(str(TASK["held"][0]), front)
            back = C.load(d)
            self.assertEqual((back["held"], C.board(back, "held")), (c["held"], C.board(c, "held")))
            (d / "compass.json").write_text(front.replace("1 < d", "0 < d"), encoding="utf-8")
            with self.assertRaises(SystemExit):
                C.load(d)

    def test_search_shows_what_is_left_and_stops_when_dry(self):
        c, seen = fresh(), []

        def call(purpose, prompt, effort, budget):
            seen.append(prompt)
            return idea({0: FIVE, 1: REWORDED}.get(len(seen) - 1, ALL if "A PROGRAM TO IMPROVE" in prompt else REWORDED)), 0.1
        cost = C.search(c, call, generations=4, width=2, workers=1)
        self.assertAlmostEqual(cost, 0.1 * len(seen))
        self.assertIn("i1: WARMER", seen[2])
        self.assertIn(FIVE.strip(), seen[2])
        self.assertNotIn("A PROGRAM TO IMPROVE", seen[3])                # every second proposer starts afresh
        self.assertEqual(c["generations"][1]["stress"]["unsettled"], 15)     # the winner was tested, and the search went on
        self.assertGreater(len(c["generations"]), 2)
        self.assertEqual(C.ranked(c)[0]["code"].strip(), ALL.strip() if C.ranked(c)[0]["held"]["word"] == "settles all" else FIVE.strip())

    def test_an_outage_is_not_a_dry_generation(self):
        c = fresh()

        def down(*_):
            raise H.DiscoveryCallFailed("usage limit", 0.0)
        C.search(c, down, generations=2, width=2)
        self.assertEqual((c["generations"], c["ideas"]), ([], []))

    def test_make_sends_a_bad_ruler_back_once_and_takes_no_for_an_answer(self):
        prompts, answers = [], ["nothing useful", ruler_text(ks=KNOWN[::-1]), ruler_text()]

        def call(purpose, prompt, effort, budget):
            prompts.append(prompt)
            return answers[len(prompts) - 1], 1.0
        r = C.make(call, "S", LEAN, "K")
        self.assertEqual((r["status"], r["cost"], len(r["tries"])), ("ready", 3.0, 2))
        self.assertIn("order is wrong", prompts[2])
        self.assertEqual(r["c"]["task"]["statement"], "S")
        no = C.make(lambda *a: ("=== NO RULER: nothing finite to test", 0.5), "S", LEAN, "K")
        self.assertEqual((no["status"], no["why"]), ("none", "nothing finite to test"))


class Texts(unittest.TestCase):
    def test_ideas_are_read_whole_and_a_story_without_a_program_is_not_one(self):
        two = C.parse_ideas(idea(FIVE, "A.\nMore of A.") + idea(ALL, "**B**") + "=== IDEA\nMECHANISM: only words\n")
        self.assertEqual([x["mechanism"] for x in two], ["A. More of A.", "**B**"])
        self.assertEqual((two[0]["theorem"], two[0]["weak"]), ("Every such number has one.", "larger primes."))
        self.assertEqual(two[0]["code"], FIVE)

    def test_a_ruler_answer_that_cannot_be_read_says_why(self):
        self.assertIn("no `=== TASK`", C.parse_ruler("hello")["error"])
        self.assertIn("not readable", C.parse_ruler(ruler_text().replace('"train"', '"trian"'))["error"])
        r = C.parse_ruler(ruler_text())
        self.assertEqual(([m["name"] for m in r["known"]], r["known"][0]["about"], r["task"]["k"]), (["even", "two-three"], "even numbers", 12))

    def test_every_prompt_renders(self):
        p = C.RULER_PROMPT.format(statement="S", lean="L", known="K", modules="math", again="")
        self.assertIn('{"title"', p)
        self.assertIsNone(re.search(r"\{\w+\}", p))


@unittest.skipIf(sys.platform == "win32", "the sandbox does not hide files on Windows")
class InTheEngine(unittest.TestCase):
    def run_engine(self, settings, ck=None, ruler=None):
        calls, sessions = [], []

        def call(purpose, prompt, effort=None, budget=None):
            calls.append((purpose, prompt))
            if purpose == "engine-frontier":
                return FRONTIER, 0.1
            if purpose == "compass-ruler":
                return ruler or ruler_text(), 0.1
            if purpose == "compass-idea":
                return idea(FIVE, "Use the prime five."), 0.1
            if purpose == "engine-meta":
                return "=== STATE\nfine\n=== NEXT\n1. go on\n", 0.1
            return judge(purpose), 0.1

        def session(purpose, prompt, label, turns, budget, effort, **kw):
            sessions.append((label, prompt))
            return "done", notebook(("PROVED", "SPECIAL", f"claim {label}")) + f"## Recipe\n```python\n{ALL}```\n", 0.5
        ck = {} if ck is None else ck
        res = H.engine_run(call, session, "PROBLEM", LEAN, settings, workers=1, checkpoint=ck, save=lambda c: json.dumps(c))
        return res, calls, sessions, ck

    def test_the_warmest_idea_leads_round_one_and_a_sessions_recipe_is_measured(self):
        s = H.EngineSettings(sessions=2, rounds=2, total_budget=60, compass_ideas=1, compass_generations=1)
        res, calls, sessions, ck = self.run_engine(s)
        self.assertIn("Use the prime five.", sessions[0][1])
        self.assertIn("THE COMPASS", sessions[0][1])
        self.assertIn("i1: WARMER", sessions[0][1])
        meta = next(p for w, p in calls if w == "engine-meta")
        self.assertIn("i2: SETTLES ALL", meta)
        self.assertIn("SETTLES ALL", res["rounds"][0]["sessions"][0]["compass"])
        self.assertEqual(res["compass"]["status"], "ready")
        self.assertIn("STILL UNSETTLED", res["compass"]["held"])
        self.assertNotIn("marks", json.dumps(res["compass"]["ideas"]))
        self.assertIn("## The compass", H.engine_report(res, "t"))
        for _, p in calls + sessions:
            for x in ck["compass"]["c"]["held"]["xs"]:
                self.assertNotIn(str(x["n"]), p)
        _, again, more, _ = self.run_engine(s, json.loads(json.dumps(ck)))                 # a resume buys nothing twice
        self.assertEqual(([w for w, _ in again if w.startswith("compass")], more), ([], []))

    def test_no_ruler_and_the_default_leave_the_engine_as_it_was(self):
        plain = H.EngineSettings(sessions=2, rounds=1, total_budget=60)
        off, calls, sess, _ = self.run_engine(plain)
        self.assertFalse([w for w, _ in calls if w.startswith("compass")])
        self.assertIsNone(off["compass"])
        on = H.EngineSettings(sessions=2, rounds=1, total_budget=60, compass_ideas=2)
        res, _, sess2, _ = self.run_engine(on, ruler="=== NO RULER: purely asymptotic")
        self.assertEqual(sess, sess2)
        self.assertEqual((res["compass"]["status"], res["compass"]["why"]), ("none", "purely asymptotic"))
        with patch("evolve.check_platform", side_effect=SystemExit("nothing contains programs here")):
            res, calls, _, _ = self.run_engine(on)
        self.assertIn("nothing contains", res["compass"]["why"])
        self.assertFalse([w for w, _ in calls if w.startswith("compass")])


if __name__ == "__main__":
    unittest.main()
