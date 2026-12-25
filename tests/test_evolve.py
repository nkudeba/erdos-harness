"""evolve.py: a program is scored where it cannot touch the scorer, and held-out sizes never leak to a proposer."""
import json
import random
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import evolve as E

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
HALF = "def build(n):\n    return list(range(1, n // 2 + 1))\n"
THIRD = "def build(n):\n    return list(range(1, n // 3 + 1))\n"


class Evolve(unittest.TestCase):
    def setUp(self):
        self.td = tempfile.TemporaryDirectory()
        self.d = Path(self.td.name) / "task"
        (self.d / "seeds").mkdir(parents=True)
        (self.d / "task.json").write_text(json.dumps({"title": "half", "statement": "s", "train": [10, 20, 40], "held": [77, 1001],
                                                      "seconds": 5, "islands": 2}), encoding="utf-8")
        (self.d / "score.py").write_text(SCORE, encoding="utf-8")
        (self.d / "seeds" / "third.py").write_text(THIRD, encoding="utf-8")
        E.init(self.d)

    def tearDown(self):
        self.td.cleanup()

    def test_a_better_rule_wins_and_the_held_out_sizes_stay_hidden(self):
        r = E.submit(self.d, HALF, 0, "the lower half")
        self.assertEqual((r["aggregate"], r["rank"], r["of"]), (0.5, 1, 2))
        for text in (json.dumps(r), E.board(self.d), E.brief(self.d, 0, rng=random.Random(1)), E.brief(self.d, 0, arm="oneshot")):
            self.assertNotIn("1001", text)
            self.assertNotIn("77", text)
            self.assertNotIn("held", text)
        got = E.reveal(self.d)
        self.assertEqual(got["arms"]["evolve"]["winner"], r["id"])
        self.assertAlmostEqual(got["arms"]["evolve"]["held"], (38 / 77 + 500 / 1001) / 2)
        self.assertEqual((got["earlier_reveals"], E.reveal(self.d)["earlier_reveals"]), (0, 1))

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
        (self.d / "score.py").write_text(SCORE.replace("/ n", "* n"), encoding="utf-8")
        with self.assertRaises(SystemExit):
            E.submit(self.d, HALF, 0)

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
        with ThreadPoolExecutor(6) as pool:
            got = list(pool.map(lambda c: E.submit(self.d, c, 0, "at once"), progs))
        self.assertEqual({r["id"] for r in got}, {f"p{i}" for i in range(2, 8)})
        self.assertEqual({r["id"] for r in E._rows(self.d / "held.jsonl")}, {f"p{i}" for i in range(1, 8)})
        self.assertFalse((self.d / "archive.lock").exists())


if __name__ == "__main__":
    unittest.main()
