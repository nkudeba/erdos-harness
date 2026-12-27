"""The time limit the solver note promises model-written scripts, and the proof it asks for (2026-12-27).

A covering-arrays agent limited CaDiCaL with a threading.Timer calling `interrupt()`. pysat's CaDiCaL has no interrupt: the call
raises inside the timer's thread, nobody sees it, and the solve ran on until the outer timeout killed the job with nothing printed.
Conflict-budget slices stop on time, and the proof they leave passes domain.py's own RUP check."""
import sys
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

try:
    from pysat.solvers import Solver
except ImportError:                    # Windows without python-sat: WSL and the full suite run these
    Solver = None


def php(p, h):
    """p pigeons in h holes: unsatisfiable when p > h, and hard for resolution."""
    v = lambda i, j: i * h + j + 1
    return ([[v(i, j) for j in range(h)] for i in range(p)]
            + [[-v(i, j), -v(k, j)] for j in range(h) for i in range(p) for k in range(i + 1, p)])


def sliced(clauses, seconds, name="cadical153"):
    """The recipe of harness.SOLVER_LINE."""
    s = Solver(name=name, bootstrap_with=clauses, with_proof=True)
    end = time.time() + seconds
    while True:
        s.conf_budget(2000)
        r = s.solve_limited()
        if r is not None or time.time() >= end:
            break
    out = (r, s.get_proof() if r is False else None)
    s.delete()
    return out


class Note(unittest.TestCase):
    def test_the_note_gives_the_recipe_and_the_warning(self):
        import harness as H
        if not H.SOLVER_AVAILABLE:
            self.skipTest("no solver here, so the note says so instead")
        for words in ("conf_budget", "solve_limited", "no `interrupt()`", "with_proof=True", "many short random restarts",
                      "Keep the solver for UNSAT"):
            self.assertIn(words, H.SOLVER_LINE)


@unittest.skipIf(Solver is None, "python-sat is not installed here")
class Slices(unittest.TestCase):
    def test_interrupt_is_not_there_to_call(self):
        s = Solver(name="cadical153", bootstrap_with=php(4, 3))
        with self.assertRaises(NotImplementedError):
            s.interrupt()
        s.delete()

    def test_a_hard_case_stops_on_time(self):
        t = time.time()
        r, proof = sliced(php(12, 11), 1.0)
        self.assertIsNone(r)
        self.assertLess(time.time() - t, 10.0)

    def test_the_proof_of_a_sliced_solve_passes_the_rup_check(self):
        import domain as D
        clauses = php(7, 6)
        r, proof = sliced(clauses, 60.0)
        self.assertIs(r, False)
        steps = D._steps("\n".join(proof).encode(), False)
        D._check_rup([tuple(c) for c in clauses], steps, D.Run())
        with self.assertRaises(D.Stop):                     # the same proof for a weaker formula is refused
            D._check_rup([tuple(c) for c in clauses[1:]], steps, D.Run())


if __name__ == "__main__":
    unittest.main()
