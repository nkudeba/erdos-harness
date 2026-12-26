"""evolve.py: a program is scored where it cannot touch the scorer, and held-out sizes never leak to a proposer."""
import json
import random
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import evolve as E

FROZEN = Path(E.__file__).resolve().parent / "experiments" / "christmas-2026-12-25" / "evolve"
SCORE = '''
def score(n, out):
    """out must be distinct integers in [1, n] with no two summing to n + 1; the score is the density."""
    if not isinstance(out, list) or any(not isinstance(x, int) or x < 1 or x > n for x in out) or len(set(out)) != len(out):
        return None
    s = set(out)
    if any((n + 1 - x) in s for x in s):
        return None
    return len(out) / n
'''
NUMBER = "def score(n, out):\n    return float(out)\n"
HALF = "def build(n):\n    return list(range(1, n // 2 + 1))\n"
THIRD = "def build(n):\n    return list(range(1, n // 3 + 1))\n"


def const(v, extra=""):
    return f"def build(n):\n    {extra or 'pass'}\n    return {v}\n"


class Base(unittest.TestCase):
    def task(self, score, seeds=None, **extra):
        td = tempfile.TemporaryDirectory()
        self.addCleanup(td.cleanup)
        d = Path(td.name) / "task"
        (d / "seeds").mkdir(parents=True)
        (d / "task.json").write_text(json.dumps({"title": "half", "statement": "s", "train": [10, 20, 40], "held": [77, 1001], "seconds": 5,
                                                 "islands": 2, "arms": ["evolve", "oneshot"], **extra}), encoding="utf-8")
        (d / "score.py").write_text(score, encoding="utf-8")
        for name, code in (seeds or {}).items():
            (d / "seeds" / f"{name}.py").write_text(code, encoding="utf-8")
        E.init(d)
        return d


class Anywhere(Base):
    """What needs no sandbox, on Windows too."""

    def test_nothing_is_scored_on_windows(self):
        # there `random._os` read score.py, and a random walk was reported as a law of 5 bits
        d = self.task(NUMBER)
        with patch.object(sys, "platform", "win32"):
            with self.assertRaises(SystemExit) as e:
                E.submit(d, const(1.0), 0)
            with self.assertRaises(SystemExit):
                E.run_candidate(const(1.0), E.load_task(d), [10])
        self.assertIn("WSL", str(e.exception))
        self.assertIn("reading the held-out", str(e.exception))
        self.assertEqual(E.archive(d), [])

    def test_a_proposers_directory_and_brief_hold_nothing_held_out(self):
        d = self.task(NUMBER)
        self.assertEqual(sorted(p.name for p in d.rglob("*") if p.is_file()), ["task.json"])
        text = (d / "task.json").read_text(encoding="utf-8") + E.brief(d, 0) + E.brief(d, 0, arm="oneshot") + E.board(d)
        for word in ("1001", "77", "held", "score.py"):
            self.assertNotIn(word, text)
        self.assertIn("some LARGER sizes", text)
        self.assertEqual(E.load_task(d)["held"], [77, 1001])
        with self.assertRaises(SystemExit):
            E.init(d)

    def test_hidden_training_inputs_are_not_named(self):
        d = self.task(NUMBER, train=[313, 717], hide_train=True)
        self.assertNotRegex(E.brief(d, 0) + (d / "task.json").read_text(encoding="utf-8"), "313|717")
        row = {"arm": "evolve", "island": 0, "mechanism": "m", "scores": {"313": 1.0, "717": 2.0}, "aggregate": 1.5, "id": "p1"}
        E._append(E.hidden(d) / "archive.jsonl", row)
        (d / "programs").mkdir()
        (d / "programs" / "p1.py").write_text(const(1.0))
        text = E.brief(d, 0) + E.board(d)
        self.assertIn("1.5", text)
        self.assertNotRegex(text, "313|717")

    def test_arms_are_fixed_in_the_task(self):
        d = self.task(NUMBER)
        with patch.object(E, "check_platform", lambda: None):
            for f in (lambda: E.submit(d, const(1.0), 0, arm="third try"), lambda: E.brief(d, 0, arm="third try"), lambda: E.migrate(d, "x")):
                with self.assertRaises(SystemExit) as e:
                    f()
                self.assertIn("arms are fixed", str(e.exception))

    def test_an_arm_does_not_see_another_arms_programs(self):
        d = self.task(NUMBER)
        (d / "programs").mkdir()
        for i, (arm, v) in enumerate((("seed", 0.5), ("evolve", 1.0), ("oneshot", 5.0)), 1):
            E._append(E.hidden(d) / "archive.jsonl", {"id": f"p{i}", "arm": arm, "island": -1 if arm == "seed" else 0, "mechanism": f"BET OF {arm}",
                                                      "scores": {"10": v}, "aggregate": v})
            (d / "programs" / f"p{i}.py").write_text(const(v))
        text = E.brief(d, 0, rng=random.Random(0)) + E.board(d, "evolve")
        self.assertIn("BET OF evolve", text)
        self.assertIn("BET OF seed", text)
        self.assertNotIn("BET OF oneshot", text)
        self.assertIn("BET OF oneshot", E.board(d))

    def test_an_island_keeps_its_best_parent_when_another_island_has_one_like_it(self):
        rows = [{"id": i, "scores": {"10": v}, "aggregate": v, **more}
                for i, v, more in (("p2", 1.0, {}), ("p3", 9.0, {"behaves_like": "p1"}), ("p4", 9.0, {"behaves_like": "p1"}))]
        self.assertEqual([r["id"] for r in E.pick_parents(rows, random.Random(0))], ["p3", "p2"])

    @unittest.skipUnless(FROZEN.exists(), "the experiment is not in this copy")
    def test_a_task_frozen_before_the_second_directory_still_loads(self):
        with tempfile.TemporaryDirectory() as td:
            d = Path(td) / "thomson"
            shutil.copytree(FROZEN / "thomson", d)
            E.check_frozen(d)
            self.assertEqual((E.hidden(d), E.load_task(d)["held"], len(E.archive(d))), (d, [7001, 12289, 20011], 32))
            text = E.brief(d, 0, rng=random.Random(0))
            self.assertTrue("PROGRAM p32" in text and "12289" not in text)


@unittest.skipIf(sys.platform == "win32", "evolve scores nothing on Windows; run these in WSL")
class Evolve(Base):
    def setUp(self):
        self.d = self.task(SCORE, {"third": THIRD})

    def test_a_better_rule_wins_and_the_held_out_sizes_stay_hidden(self):
        r = E.submit(self.d, HALF, 0, "the lower half")
        self.assertEqual((r["aggregate"], r["rank"], r["of"]), (0.5, 1, 2))
        for text in (json.dumps(r), E.board(self.d), E.brief(self.d, 0, rng=random.Random(1)), E.brief(self.d, 0, arm="oneshot"),
                     *(p.read_text() for p in self.d.rglob("*") if p.is_file())):
            self.assertNotIn("1001", text)
            self.assertNotIn("77", text)
            self.assertNotIn("held", text)
        got = E.reveal(self.d)
        self.assertEqual(got["arms"]["evolve"]["winner"], r["id"])
        self.assertAlmostEqual(got["arms"]["evolve"]["held"], (38 / 77 + 500 / 1001) / 2)
        self.assertEqual((got["earlier_reveals"], got["held_out_data"]), (0, "not seen before"))
        again = E.reveal(self.d)
        self.assertEqual((again["earlier_reveals"], again["held_out_data"]), (1, "already used: 1 earlier reveal(s)"))

    def test_a_program_cannot_read_the_answers(self):
        # both pass the line-by-line screen; the second names no module at all
        path = str(E.hidden(self.d) / "score.py")
        a = f"import random\ndef build(n):\n    o = random._os\n    return o.__dict__['op' + 'en']({path!r}, 0)\n"
        self.assertIn("FileNotFoundError", E.submit(self.d, a, 0)["why"])
        b = f"def build(n):\n    if 1: import io as w\n    return w.FileIO({path!r}).readall()\n"
        self.assertIn("not allowed", E.submit(self.d, b, 0)["why"])

    def test_a_table_scores_on_training_sizes_and_fails_held_out(self):
        code = "T = {10: 5, 20: 10, 40: 20}\ndef build(n):\n    return list(range(1, T[n] + 1))\n"
        r = E.submit(self.d, code, 0, "a table")
        self.assertEqual(r["aggregate"], 0.5)
        self.assertIsNone(E.reveal(self.d)["arms"]["evolve"]["held"])
        self.assertIn("table", E.table_warning("T = " + repr(list(range(60))) + "\n"))

    def test_the_scorer_is_out_of_reach(self):
        fake = ("def build(n):\n    print('SCORES:{\"scores\": {}, \"aggregate\": 99}')\n    return [n + 5]\n")
        r = E.submit(self.d, fake, 0)
        self.assertIsNone(r["aggregate"])
        self.assertIn("invalid output", r["why"])
        self.assertIn("not allowed", E.submit(self.d, "import os\ndef build(n):\n    return []\n", 0)["why"])
        self.assertIn("not allowed", E.submit(self.d, "def build(n):\n    return open('score.py').read()\n", 0)["why"])

    def test_a_changed_scorer_or_task_refuses_to_run(self):
        for f in (E.hidden(self.d) / "score.py", E.hidden(self.d) / "sizes.json", self.d / "task.json"):
            old = f.read_text(encoding="utf-8")
            f.write_text(old + " ", encoding="utf-8")
            with self.assertRaises(SystemExit):
                E.submit(self.d, HALF, 0)
            f.write_text(old, encoding="utf-8")
        E.check_frozen(self.d)

    def test_failures_are_counted_and_named(self):
        self.assertIn("no top-level", E.submit(self.d, "x = 1\n", 0)["why"])
        self.assertIn("ZeroDivisionError", E.submit(self.d, "def build(n):\n    return [1 // 0]\n", 0)["why"])
        slow = "import time\ndef build(n):\n    t = time.time()\n    while time.time() - t < 6:\n        pass\n    return [1]\n"
        self.assertIn("over 5 s", E.submit(self.d, slow, 0)["why"])
        self.assertEqual(len(E.archive(self.d)), 4)

    def test_twins_do_not_fill_the_parents(self):
        a = E.submit(self.d, HALF, 0, "a")
        self.assertIn("same program", E.submit(self.d, "# comment\n" + HALF, 0, "b")["why"])
        b = E.submit(self.d, "def build(n):\n    m = n // 2\n    return [i + 1 for i in range(m)]\n", 0, "c")
        self.assertEqual(b["behaves_like"], a["id"])
        ids = {r["id"] for r in E.pick_parents(E.island_rows(self.d, 0), random.Random(3))}
        self.assertEqual(ids, {a["id"], "p1"})

    def test_islands_are_separate_until_a_migration(self):
        a = E.submit(self.d, HALF, 0, "only on island 0")
        self.assertNotIn("only on island 0", E.brief(self.d, 1))
        self.assertEqual(E.migrate(self.d)["to"], 1)
        self.assertIn(a["id"], E.brief(self.d, 1))

    def test_islands_submitting_at_once_get_their_own_ids(self):
        progs = [f"def build(n):\n    return list(range(1, n // {k} + 1))\n" for k in (2, 4, 5, 6, 7, 8)]
        with ThreadPoolExecutor(2) as pool:
            got = list(pool.map(lambda c: E.submit(self.d, c, 0, "at once"), progs))
        self.assertEqual({r["id"] for r in got}, {f"p{i}" for i in range(2, 8)})
        self.assertEqual({r["id"] for r in E._rows(E.hidden(self.d) / "held.jsonl")}, {f"p{i}" for i in range(1, 8)})


@unittest.skipIf(sys.platform == "win32", "evolve scores nothing on Windows; run these in WSL")
class Records(Base):
    """What is written down when a run is cut off, a scorer fails, or a program misbehaves."""

    def test_a_lost_held_out_score_is_filled_in_at_the_reveal(self):
        # a submit killed after its training row: the program could not be sent again, and `reveal` read "no law"
        d = self.task(NUMBER)
        with patch.object(E, "score_held", lambda *a: None):
            E.submit(d, const(2.0), 0)
        self.assertEqual(E._rows(E.hidden(d) / "held.jsonl"), [])
        self.assertEqual(E.reveal(d)["arms"]["evolve"]["held"], 2.0)
        self.assertEqual(len(E._rows(E.hidden(d) / "held.jsonl")), 1)

    def test_a_scorer_that_fails_on_a_held_out_size_tells_the_operator_only(self):
        d = self.task(NUMBER + "def aggregate(s):\n    return sum(s.values()) / (77 not in s)\n")
        r = E.submit(d, const(1.0), 0)
        self.assertEqual(r["aggregate"], 3.0)
        self.assertNotRegex(json.dumps(r), "Traceback|error|scorer")
        a = E.reveal(d)["arms"]["evolve"]
        self.assertIsNone(a["held"])
        self.assertRegex(a["held_why"], "(?s)not scored, the scorer failed.*ZeroDivisionError")

    def test_a_scorers_failure_is_recorded_and_the_program_may_come_again(self):
        d = self.task(NUMBER + "def aggregate(s):\n    return 1 / 0\n")
        for _ in range(2):
            r = E.submit(d, const(1.0), 0)
            self.assertIn("the scorer failed", r["why"])
            self.assertNotIn("Traceback", json.dumps(r))
        self.assertEqual(len(E.archive(d)), 2)

    def test_two_arms_may_find_the_same_program(self):
        d = self.task(NUMBER)
        E.submit(d, const(9.0), 0, arm="evolve")
        E.submit(d, const(1.0), 0, arm="oneshot")
        self.assertEqual(E.submit(d, const(9.0), 0, arm="oneshot")["aggregate"], 9.0)
        self.assertEqual({k: v["held"] for k, v in E.reveal(d)["arms"].items()}, {"evolve": 9.0, "oneshot": 9.0})

    def test_the_same_program_sent_twice_at_once_counts_once(self):
        d = self.task(NUMBER)
        with ThreadPoolExecutor(2) as pool:
            got = list(pool.map(lambda i: E.submit(d, const(3.0, "sum(range(10 ** 7))"), i), range(2)))
        self.assertEqual(sorted(str(r["aggregate"]) for r in got), ["3.0", "None"])
        self.assertEqual(len(E.archive(d)), 2)

    def test_a_program_cannot_stop_the_clock(self):
        d = self.task(NUMBER, train=[10, 20], seconds=1)
        slow = "import time\nreal = time.perf_counter\ntime.time = time.perf_counter = lambda: 0.0\n" + const(1.0, "t = real()\n    while real() - t < 2: pass")
        self.assertIn("over 1 s", E.submit(d, slow, 0)["why"])

    def test_every_odd_submission_is_recorded(self):
        d = self.task(NUMBER)
        forged = "def build(n):\n    print('@@x:{\"n\": 10, \"out\": 1.0, \"s\": \"x\"}')\n    print('@@x:{\"n\": [1]}')\n    print('@@x:[1]')\n    return 1.0\n"
        with patch.object(E.secrets, "token_hex", lambda k: "x"):
            self.assertEqual(E.submit(d, forged, 0)["aggregate"], 1.0)
        for code in (const("-" * 5000 + "1.0"), const("(" * 250 + "1.0" + ")" * 250), const("1.0\0")):
            self.assertIsNone(E.submit(d, code, 0)["aggregate"])
        for v in ("float('inf')", "float('nan')"):
            self.assertIn("invalid output", E.submit(d, const(v), 0)["why"])
        self.assertEqual(len(E.archive(d)), 6)

    def test_a_reply_does_not_name_hidden_training_inputs(self):
        d = self.task(NUMBER, train=[313, 717], hide_train=True)
        for code in (const(1.0), const("{}[n]"), const("float('inf') if n > 500 else 1.0")):
            self.assertNotRegex(json.dumps(E.submit(d, code, 0)), "313|717")
        self.assertIn("KeyError", E.archive(d)[1]["why"])

    def test_a_killed_run_leaves_no_lock(self):
        d = self.task(NUMBER)
        code = "import os, sys; sys.path.insert(0, sys.argv[1]); import evolve as E; from pathlib import Path\nwith E._locked(Path(sys.argv[2])): os._exit(9)"
        self.assertEqual(subprocess.run([sys.executable, "-c", code, str(E.ROOT), str(d)]).returncode, 9)
        t = time.time()
        with E._locked(d):
            self.assertLess(time.time() - t, 5)


if __name__ == "__main__":
    unittest.main()
