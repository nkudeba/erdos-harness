"""The ranker's proof-claim signal reads today's claims pages, not the banner (2026-12-29)."""
import importlib.util
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("rank_problems", ROOT / "atlas-data" / "rank_problems.py")
rank = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rank)

BANNER = "This problem cannot be resolved with a finite computation. Inclusion here is not an endorsement of the correctness of any claims."


class ClaimSignal(unittest.TestCase):
    def test_banner_alone_is_not_a_claim(self):
        self.assertFalse(rank.has_claim(BANNER + " Proof claims (0) No proof claims have been submitted yet"))

    def test_recent_developments_wording_is_a_claim(self):
        for kind in ("project", "paper", "formalisation", "formalization"):
            self.assertTrue(rank.has_claim(f"{BANNER} Recent developments This {kind} claims a proof that there exists such a function."))

    def test_submitted_claim_count_is_a_claim(self):
        self.assertTrue(rank.has_claim(BANNER + " Proof claims (1)"))
        self.assertTrue(rank.has_claim("Proof claims (12)"))
        self.assertFalse(rank.has_claim("Proof claims (0)"))

    def test_old_wordings_still_count(self):
        self.assertTrue(rank.has_claim("A full proof is given in the attached note."))
        self.assertTrue(rank.has_claim("This resolves the problem."))

    def test_empty_page(self):
        self.assertFalse(rank.has_claim("   "))


def entry(theorems, status="registered", kernels=("nanoda",), read=True, eid="PALOMAR-2026-12-09-000058"):
    return {"id": eid, "read": read, "status": status, "kernels": list(kernels), "theorems": list(theorems)}


class LeanRegistered(unittest.TestCase):
    """2026-12-30: five of ten triaged open problems had kernel-checked Lean proofs on the Palomar registry."""

    def test_the_formal_statement_itself_is_a_resolution(self):
        self.assertEqual(rank.lean_registered(911, [entry(["Erdos911.erdos_911"])])[0], "resolution")
        self.assertEqual(rank.lean_registered(885, [entry(["Erdos885.not_erdos_885"])])[0], "resolution")

    def test_another_theorem_is_a_partial_result(self):
        self.assertEqual(rank.lean_registered(1017, [entry(["Erdos1017.uniform_asymptotic"])])[0], "partial")
        self.assertEqual(rank.lean_registered(91, [entry(["Erdos911.erdos_911"])])[0], "partial")   # another problem's number

    def test_unread_unregistered_or_unchecked_records_count_for_nothing(self):
        for e in (entry(["Erdos911.erdos_911"], read=False), entry(["Erdos911.erdos_911"], status="withdrawn"),
                  entry(["Erdos911.erdos_911"], kernels=())):
            self.assertEqual(rank.lean_registered(911, [e]), (None, []))
        self.assertEqual(rank.lean_registered(911, None), (None, []))


if __name__ == "__main__":
    unittest.main()
