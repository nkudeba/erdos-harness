"""laws.py: a law must predict beyond its data and beat the dull fits; data with no law in it must come back as such."""
import json
import math
import random
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import evolve as E
import laws as L

FROZEN = Path(E.__file__).resolve().parent / "experiments" / "christmas-2026-12-25" / "evolve" / "laws"
XS = range(1, 41)
YEARS = range(1980, 2020)


class Base(unittest.TestCase):
    def task(self, f, xs, **extra):
        td = tempfile.TemporaryDirectory()
        self.addCleanup(td.cleanup)
        d = Path(td.name) / "law"
        d.mkdir()
        (d / "data.json").write_text(json.dumps({"title": "t", "what": "w", "points": [[x, f(x)] for x in xs], **extra}), encoding="utf-8")
        L.init(d)
        return d

    def judged(self, d, law):
        """(law reported, bits, wins), and the evidence, for a law run in this process: these tests need no sandbox."""
        ns: dict = {}
        exec((E.hidden(d) / "score.py").read_text(encoding="utf-8"), ns)
        scores = {str(x): ns["score"](x, law(x)) for x in E.load_task(d)["held"]}
        return L.judge(scores), L.evidence(json.loads((E.hidden(d) / "nulls.json").read_text(encoding="utf-8")), scores)


class Nulls(Base):
    def test_nulls_never_see_the_held_out_points(self):
        xs = [float(x) for x in range(1, 21)]
        a = L.nulls([(x, x * x + 0.5) for x in xs[:12]], xs)
        self.assertAlmostEqual(a["polynomial 2"][20.0], 400.5, places=6)
        self.assertAlmostEqual(a["recurrence"][20.0], 400.5, places=1)          # x^2 has constant second differences
        self.assertAlmostEqual(a["last value"][20.0], 144.5)
        self.assertAlmostEqual(L.nulls([(x, x * x) for x in xs[:12]], xs)["power"][20.0], 400, places=4)
        self.assertAlmostEqual(L.nulls([(x, math.exp(x / 4)) for x in xs[:12]], xs)["exponential"][20.0], math.exp(5), places=3)

    def test_each_dull_curve_has_its_null(self):
        xs = [float(x) for x in XS]
        for name, f in (("log", lambda x: 20 + 5 * math.log(x)), ("power with offset", lambda x: 7 + 2 * x ** 0.537),
                        ("polynomial 4", lambda x: 3 + (x / 10) ** 4 - x), ("polynomial 6", lambda x: 90 + (x / 20 - 1) ** 6 - x), ("line and one cycle", lambda x: 9 + 2 * x + 4 * math.sin(0.713 * x + 1)),
                        ("power, on y", lambda x: 3 * x ** 1.234), ("exponential, on y", lambda x: 5 * math.exp(-x / 30))):
            pred = L.nulls([(x, f(x)) for x in xs[:24]], xs)[name]
            self.assertLess(max(abs(pred[x] - f(x)) / abs(f(x)) for x in xs), 1e-7, name)

    def test_dull_curves_are_not_laws(self):
        rng = random.Random(4)
        u = lambda x: (x - 1980) / 40
        for name, f, xs, noise in (
                ("quadratic in the year", lambda x: 40 + 12 * u(x) - 9 * u(x) ** 2, YEARS, 0),              # 100% before
                ("power law in the year", lambda x: 3 * (x / 2000) ** 21.5, YEARS, 0),
                ("logarithm", lambda x: 20 + 5 * math.log(x), XS, 0.02),                                    # 98% before
                ("power with offset", lambda x: 7 + 2 * x ** 0.537, XS, 0),
                ("line and cycle", lambda x: 9 + 2 * x + 4 * math.sin(0.713 * x + 1), XS, 0)):
            noisy = {x: f(x) + (rng.gauss(0, noise) if noise else 0) for x in xs}
            self.assertFalse(self.judged(self.task(noisy.get, xs, noise=noise), f)[0][0], name)

    def test_rounding_a_null_is_no_law(self):
        # through the real commands, 8 of 12 constants and 11 of 12 rounded lines used to be reported
        for seed in range(100, 106):
            rng = random.Random(seed)
            count = {x: round(20 + rng.gauss(0, 0.35)) for x in XS}
            line = {x: round(12.3 + 4.56 * x + rng.gauss(0, 0.2)) for x in XS}
            self.assertFalse(self.judged(self.task(count.get, XS), lambda x: 20)[0][0], seed)
            self.assertFalse(self.judged(self.task(line.get, XS), lambda x: round(12.3 + 4.56 * x))[0][0], seed)


class Verdicts(Base):
    def test_a_law_must_win_at_most_points_not_only_on_average(self):
        self.assertEqual(L.judge({"1": 20, "2": 20, "3": -1, "4": -1})[0], False)
        self.assertEqual(L.judge({"1": 3, "2": 3, "3": 3, "4": 3, "5": -1})[0], True)
        self.assertEqual(L.judge({"1": 3, "2": None})[0], False)
        self.assertEqual(L.judge(None)[0], False)

    def test_ties_neither_win_nor_lose(self):
        hits = {str(i): 20.0 for i in range(4)}
        self.assertEqual(L.judge({**hits, "5": 0.0, "6": 0.01, "7": -0.01}), (True, 11.43, 1.0))
        self.assertEqual(L.judge({"1": 20.0, "2": 20.0, "3": 20.0, "4": 0.0})[0], False)          # three points decide nothing

    def test_the_table_the_choosing_part_and_the_verdict_part_are_three(self):
        d = self.task(lambda x: x ** 1.5 + math.sin(x), XS, noise=0.1)
        t = E.load_task(d)
        self.assertEqual((t["train"], t["held"]), ([float(x) for x in range(25, 33)], [float(x) for x in range(33, 41)]))
        text = E.brief(d, 0) + (d / "task.json").read_text(encoding="utf-8")
        self.assertEqual([int(r.split()[0]) for r in E.load_task(d)["statement"].split("x  y\n")[1].split("\n\n")[0].splitlines()], list(range(1, 25)))
        for x in (25, 32, 33, 40):
            self.assertNotRegex(text, rf"\b{x}(\.0)?\b(?!\d*\.)")
        self.assertEqual([p.name for p in d.rglob("*")], ["task.json"])              # data.json is not left behind
        with self.assertRaises(SystemExit):                                          # a frozen task is not written again
            L.init(d)

    def test_too_little_held_out_data_is_refused(self):
        for n in (8, 16):
            with self.assertRaises(SystemExit):
                self.task(lambda x: x, range(1, n))
        self.task(lambda x: x, range(1, 18))

    def test_a_small_effect_well_supported_by_the_data_is_the_second_outcome(self):
        rng = random.Random(1)
        cycle = lambda x: 5 + 0.1 * x + 3 * (1 if int(x) % 7 < 3 else -1)                          # 3 times the noise
        y = {x: cycle(x) + rng.gauss(0, 1) for x in range(1, 201)}
        d = self.task(y.get, y, noise=1.0)
        (law, bits, _), ev = self.judged(d, cycle)
        self.assertEqual((law, ev["passes"]), (False, True))
        self.assertLess(bits, L.MIN_BITS)
        self.assertGreater(ev["bits"], L.MIN_EVIDENCE)
        for wrong in (lambda x: 5 + 0.1 * x, lambda x: cycle(x) + 1):              # a null; better than the nulls, but not a fit
            self.assertFalse(self.judged(d, wrong)[1]["passes"])
        self.assertIsNone(self.judged(self.task(y.get, y), cycle)[1])                              # no noise given, no such outcome

    def verdict(self, scores, why=None, earlier=0, d=None):
        d = d or self.task(lambda x: x ** 1.5, XS, noise=0.1)
        got = {"submissions": 3, "earlier_reveals": earlier, "held_out_data": "?",
               "arms": {"evolve": {"held_scores": scores, "held_why": why, "winner": "p1", "mechanism": "m"}}}
        with patch.object(E, "reveal", lambda d: got):
            return L.verdict(d)["arms"]["evolve"]

    def test_not_scored_is_not_no_law(self):
        v = self.verdict({}, "not scored, the scorer failed: x")
        self.assertIsNone(v["law"])
        self.assertTrue(v["reads"].startswith("not scored"), v)
        self.assertEqual(self.verdict({str(float(x)): 0.0 for x in range(33, 41)})["reads"], "no law beyond the null")

    def test_a_second_look_says_so(self):
        scores = {str(float(x)): 5.0 for x in range(33, 41)}
        self.assertEqual(self.verdict(scores)["reads"], "EMPIRICAL law: predicts beyond its data")
        self.assertIn("already used", self.verdict(scores, earlier=2)["reads"])

    @unittest.skipUnless(FROZEN.exists(), "the experiment is not in this copy")
    def test_the_frozen_blind_test_loads_and_keeps_its_verdicts(self):
        with tempfile.TemporaryDirectory() as td:
            laws = []
            for i in range(1, 11):
                d = Path(td) / f"t{i:02d}"
                shutil.copytree(FROZEN / d.name, d)
                laws.append(L.verdict(d)["arms"]["evolve"]["law"])
                with self.assertRaises(SystemExit):                       # and `init` does not write over it
                    L.init(d)
                self.assertEqual(E.check_frozen(d), None)
        self.assertEqual([i for i, law in enumerate(laws, 1) if law], [2, 4, 6, 7, 8, 10])

    @unittest.skipUnless(FROZEN.exists(), "the experiment is not in this copy")
    def test_the_laws_of_the_blind_test_are_found_under_the_new_rules(self):
        found = []
        for i in range(1, 11):
            b, ns = FROZEN / f"t{i:02d}", {}
            spec = json.loads((b / "data.json").read_text(encoding="utf-8"))
            exec((b / "programs" / "p1.py").read_text(encoding="utf-8"), ns)
            data = dict(map(tuple, spec["points"]))
            d = self.task(data.get, data, noise=spec.get("noise") or 0, fit=spec.get("fit", 0.6))
            if self.judged(d, ns["law"])[0][0]:
                found.append(i)
        self.assertEqual(found, [2, 4, 5, 6, 7, 8, 10])                    # the six it found, and the one it missed


@unittest.skipIf(sys.platform == "win32", "evolve scores nothing on Windows; run these in WSL")
class Laws(Base):
    def test_the_true_mechanism_is_reported_and_a_smooth_fit_is_not(self):
        law = "def law(x):\n    x = int(x)\n    return sum(x % i == 0 for i in range(1, x + 1))\n"                 # number of divisors
        d = self.task(lambda x: sum(x % i == 0 for i in range(1, x + 1)), range(1, 61), arms=["evolve", "line"])
        r = E.submit(d, law, 0, "divisors")
        self.assertNotIn("scores", r)                                      # a score at each input would give the data away
        E.submit(d, "def law(x):\n    return x / 20 + 2\n", 0, "linear", arm="line")
        v = L.verdict(d)["arms"]
        self.assertTrue(v["evolve"]["law"], v)
        self.assertGreater(v["evolve"]["bits"], 10)
        self.assertFalse(v["line"]["law"], v)

    def test_a_power_law_is_no_news_and_a_wiggly_overfit_loses(self):
        rng = random.Random(5)
        data = {x: 3 * x ** 1.5 * (1 + rng.gauss(0, 0.01)) for x in range(5, 45)}
        d = self.task(data.get, data, noise=0.01, arms=["evolve", "table"])
        E.submit(d, "def law(x):\n    return 3 * x ** 1.5\n", 0, "x^1.5")
        table = f"T = {dict((float(x), data[x]) for x in range(5, 29))}\ndef law(x):\n    return T.get(float(x), 0.0)\n"
        E.submit(d, table, 0, "a table", arm="table")
        v = L.verdict(d)["arms"]
        self.assertEqual((v["evolve"]["law"], v["table"]["law"]), (False, False))

    def test_a_memorised_table_does_not_hide_the_true_law(self):
        # chosen on the points the proposer had seen, the table won (1.73 bits against 1.03) and the verdict was "no law"
        rng = random.Random(4)
        planck = "import math\ndef law(x):\n    return 7.3 * (x / 2) ** 3 / (math.exp(x / 3.8) - 1)\n"
        data = {x: 7.3 * (x / 2) ** 3 / (math.exp(x / 3.8) - 1) + rng.gauss(0, 0.1) for x in XS}
        d = self.task(data.get, data, noise=0.1)
        good = E.submit(d, planck, 0, "Planck")
        table = E.submit(d, f"T = {dict((float(x), data[x]) for x in range(1, 25))}\ndef law(x):\n    return T.get(x, 0.0)\n", 0, "the table")
        self.assertGreater(good["aggregate"], table["aggregate"])
        v = L.verdict(d)["arms"]["evolve"]
        self.assertEqual((v["winner"], v["law"]), (good["id"], True), v)


if __name__ == "__main__":
    unittest.main()
