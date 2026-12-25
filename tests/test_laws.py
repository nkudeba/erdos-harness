"""laws.py: a law must predict beyond its data and beat the dull fits; data with no law in it must come back as such."""
import json
import math
import random
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import evolve as E
import laws as L


class Laws(unittest.TestCase):
    def task(self, f, xs, **extra):
        td = tempfile.TemporaryDirectory()
        self.addCleanup(td.cleanup)
        d = Path(td.name)
        (d / "data.json").write_text(json.dumps({"title": "t", "what": "w", "points": [[x, f(x)] for x in xs], **extra}), encoding="utf-8")
        L.init(d)
        return d

    def test_the_true_mechanism_is_reported_and_a_smooth_fit_is_not(self):
        parts = lambda x: float(sum(1 for a in range(x // 3 + 1) if (x - 3 * a) % 2 == 0))       # partitions into 2s and 3s
        d = self.task(parts, range(10, 60))
        text = E.brief(d, 0)
        self.assertNotIn("59", text.split("x  y")[1])
        E.submit(d, "def law(x):\n    x = int(x)\n    return sum(1 for a in range(x // 3 + 1) if (x - 3 * a) % 2 == 0)\n", 0, "2s and 3s")
        E.submit(d, "def law(x):\n    return x / 6 + 0.5\n", 0, "linear", arm="line")
        v = L.verdict(d)["arms"]
        self.assertTrue(v["evolve"]["law"], v)
        self.assertGreater(v["evolve"]["bits"], 10)
        self.assertFalse(v["line"]["law"], v)

    def test_a_power_law_is_no_news_and_a_wiggly_overfit_loses(self):
        rng = random.Random(5)
        d = self.task(lambda x: 3 * x ** 1.5 * (1 + rng.gauss(0, 0.01)), range(5, 45), noise=0.01)
        E.submit(d, "def law(x):\n    return 3 * x ** 1.5\n", 0, "x^1.5")
        self.assertFalse(L.verdict(d)["arms"]["evolve"]["law"])
        pts = json.loads((d / "data.json").read_text())["points"][:24]
        E.submit(d, f"T = {dict((float(x), y) for x, y in pts)}\ndef law(x):\n    return T.get(float(x), 0.0)\n", 0, "a table", arm="table")
        self.assertFalse(L.verdict(d)["arms"]["table"]["law"])

    def test_nulls_never_see_the_held_out_points(self):
        xs = [float(x) for x in range(1, 21)]
        a = L.nulls([(x, x * x) for x in xs[:12]], xs)
        self.assertAlmostEqual(a["power"][20.0], 400, places=4)
        self.assertAlmostEqual(a["polynomial 2"][20.0], 400, places=3)
        self.assertAlmostEqual(a["recurrence"][20.0], 400, places=1)          # x^2 has constant second differences
        self.assertAlmostEqual(L.nulls([(x, math.exp(x / 4)) for x in xs[:12]], xs)["exponential"][20.0], math.exp(5), places=3)

    def test_a_law_must_win_at_most_points_not_only_on_average(self):
        self.assertEqual(L.judge({"1": 20, "2": 20, "3": -1, "4": -1})[0], False)
        self.assertEqual(L.judge({"1": 3, "2": 3, "3": 3, "4": 3, "5": -1})[0], True)
        self.assertEqual(L.judge({"1": 3, "2": None})[0], False)
        self.assertEqual(L.judge(None)[0], False)

    def test_too_little_held_out_data_is_refused(self):
        with self.assertRaises(SystemExit):
            self.task(lambda x: x, range(1, 8))


if __name__ == "__main__":
    unittest.main()
