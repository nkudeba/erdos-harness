"""Claim-status bookkeeping must never promote a claim that no judge accepted in its final form.

Found by the 2026-12-25 audit of the judges (experiments/christmas-2026-12-25/judges/r1-judges.md, F1-F5, F9, F10, F13).
Every case here was reproduced on the real functions before it was fixed."""
import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import harness as H


def C(cid, st, proof, vstat=None, status="PROVED", session="deep", **kw):
    c = {"id": cid, "session": session, "status": status, "type": "QUANT", "statement": st, "proof": proof, "beyond": "", **kw}
    if vstat:
        c["validation"] = {"status": vstat}
    return c


def block(d):
    return "```json\n" + (d if isinstance(d, str) else json.dumps(d)) + "\n```"


class Call:
    """A scripted model: `script(purpose, prompt)` returns the reply."""
    def __init__(self, script):
        self.script, self.log = script, []

    def __call__(self, purpose, prompt, *a, **k):
        self.log.append((purpose, prompt))
        return self.script(purpose, prompt), 0.01

    def prompts(self, purpose):
        return [p for q, p in self.log if q == purpose]


def accept(purpose, prompt=""):
    if purpose == "engine-referee":
        return block({"valid": True, "first_error": None, "fixable": False})
    if purpose == "engine-adversary":
        return block({"broken": False, "how": None, "severity": "none"})
    return block({"verdict": "routine", "significance": 0, "cite": None, "why": "w"})


class Refutations(unittest.TestCase):
    def test_a_valid_refutation_never_validates_what_cites_the_lemma(self):
        # the gap phase sets `repaired_from` on a refutation too, and that made it a version of the lemma it refutes
        led = [C("C5", "every X is Y", "x", "broken"), C("C9", "THEOREM", "By C5.", "valid-restatement"),
               C("C5g1", "every X is Y", "a counterexample", "valid-routine", "REFUTED", repaired_from="deep/C5", refutes="C5")]
        H.engine_resolve(led)
        self.assertEqual(led[1]["validation"]["status"], "conditional")
        self.assertEqual(led[1]["validation"]["refuted_lemmas"], ["deep/C5"])
        self.assertIsNone(H.engine_complete({"ledger": led}))
        self.assertEqual(led[2]["validation"]["status"], "valid-routine")          # it names C5 without resting on it
        self.assertIn("FALSE", H.engine_lemmas(led[1], led)[0]["statement"])
        self.assertNotIn("corrected version", H.engine_chain_text(led[1], led))

    def test_a_refutation_beats_a_version_judged_valid(self):
        led = [C("C5", "every X is Y", "x", "valid-routine"), C("C9", "THEOREM", "By C5.", "validated-new"),
               C("C5g1", "every X is Y", "n = 5", "valid-routine", "REFUTED", repaired_from="deep/C5", refutes="C5")]
        H.engine_resolve(led)
        self.assertEqual(led[1]["validation"]["status"], "conditional")

    def test_a_cited_refuted_claim_is_shown_as_false(self):
        led = [C("C2", "every maximal set has even size", "n=5", "valid-routine", "REFUTED"), C("C1", "main", "By C2.", "validated-new")]
        text = H.lemma_context(H.engine_lemmas(led[1], led))
        self.assertIn("is FALSE", text)
        H.engine_resolve(led)
        self.assertEqual(led[1]["validation"]["status"], "conditional")            # its judge was told C2 holds


class ChangedLemmas(unittest.TestCase):
    def test_a_narrowed_repair_does_not_lift_what_used_the_stronger_lemma(self):
        led = [C("C5", "for all n >= 1, P(n)", "x", "broken"), C("C9", "THEOREM", "By C5 with n = 1.", "validated-new"),
               C("C5r", "for all n >= 10^6, P(n)", "y", "valid-routine", repaired_from="deep/C5")]
        H.engine_resolve(led)
        self.assertEqual(led[1]["validation"]["status"], "conditional")
        self.assertEqual(led[1]["validation"]["changed_lemmas"], ["deep/C5"])

    def test_a_repair_that_keeps_the_statement_lifts_it(self):
        led = [C("C5", "for all n,  P(n)", "x", "broken"), C("C9", "THEOREM", "By C5.", "validated-new"),
               C("C5r", "for all n, P(n)", "y", "valid-routine", repaired_from="deep/C5")]
        H.engine_resolve(led)
        self.assertEqual(led[1]["validation"]["status"], "validated-new")

    def test_the_verdict_records_what_its_judges_saw_and_a_rejudge_clears_the_flag(self):
        led = [C("C5", "for all n >= 1, P(n)", "x", "broken"), C("C9", "THEOREM", "By C5."),
               C("C5r", "for all n >= 10^6, P(n)", "y", "valid-routine", repaired_from="deep/C5")]
        s, spend, call = H.EngineSettings(), H._DiscoverySpend(10), Call(accept)
        led[1]["validation"] = H.engine_validate(call, s, "P", "K", led[1], spend, lemmas=[{"id": "C5", "statement": "for all n >= 1, P(n)"}])
        H.engine_resolve(led)
        self.assertEqual(led[1]["validation"]["status"], "conditional")
        n = H.engine_rejudge_changed(call, s, "P", "K", led, spend)
        self.assertEqual(n, 1)
        self.assertIn("10^6", call.prompts("engine-referee")[-1])
        self.assertEqual(led[1]["validation"]["status"], "valid-routine")
        self.assertEqual(H.engine_rejudge_changed(call, s, "P", "K", led, spend), 0)


class Citations(unittest.TestCase):
    IDS = {"C1", "C2", "C3", "C5", "C9"}

    def cites(self, proof, keys=(), **kw):
        return H.claim_citations(C("C9", "T", proof, **kw), self.IDS, set(keys))

    def test_ranges_and_words(self):
        self.assertEqual(self.cites("By C1-C3"), ["C1", "C2", "C3"])
        self.assertEqual(self.cites("By C1–C3 and C5"), ["C1", "C2", "C3", "C5"])
        self.assertEqual(self.cites("By Claim 2"), ["C2"])
        self.assertEqual(self.cites("claims 1, 2 and 5 give it"), ["C1", "C2", "C5"])

    def test_a_claim_defined_inside_the_proof_is_not_a_citation(self):
        self.assertEqual(self.cites("**Claim 2.** The set is finite. Proof: clear. By Claim 2 we are done."), [])
        self.assertEqual(self.cites("a constant C_2 > 0"), [])

    def test_text_after_an_inner_end_mark_counts(self):
        tail = "Now combine the two estimates: by C2 and C5 the total is at most n. " + "The rest is routine algebra. " * 12
        self.assertEqual(self.cites("Proof of the sub-claim. ∎ " + tail), ["C2", "C5"])
        self.assertEqual(self.cites("Done by C1. ∎\nREMAINING CASE (now CLOSED by C5): " + "words " * 80), ["C1"])

    def test_the_uses_line(self):
        self.assertEqual(self.cites("a direct argument", uses="C3, C5"), ["C3", "C5"])
        got = H.parse_claims("### C1\nSTATEMENT: s\nSTATUS: PROVED\nTYPE: QUANT\nUSES: C2, r1s1/C4\nPROOF: p\n")[0]
        self.assertEqual((got["uses"], got["proof"]), ("C2, r1s1/C4", "p"))

    def test_another_notebooks_claim(self):
        led = [C("C2", "lemma", "x", "broken", session="r1s1"), C("C2", "unrelated", "x", "valid-routine"),
               C("C9", "T", "By r1s1/C2.", "validated-new")]
        H.engine_resolve(led)
        self.assertEqual(led[2]["cites"], ["r1s1/C2"])
        self.assertEqual((led[2]["validation"]["status"], led[2]["validation"]["pending"]), ("conditional", ["r1s1/C2"]))
        led[0]["validation"] = {"status": "valid-routine"}
        H.engine_resolve(led)
        self.assertEqual(led[2]["validation"]["status"], "validated-new")
        self.assertIn("LEMMA r1s1/C2", H.engine_chain_text(led[2], led))


class Verdicts(unittest.TestCase):
    OK = block({"valid": True, "first_error": None, "fixable": False})

    def test_a_latex_backslash_does_not_lose_a_rejection(self):
        bad = block('{"valid": false, "first_error": "\\sum_n 1/n diverges, \\(x\\) and \\underline{y}", "fixable": true}')
        self.assertIs(H.json_tail_any(bad)["valid"], False)
        self.assertIs(H.json_tail_any("Format:\n" + self.OK + "\nVerdict:\n" + bad)["valid"], False)

    def test_never_falls_back_past_a_malformed_last_block(self):
        self.assertEqual(H.json_tail_any("Format:\n" + self.OK + "\nVerdict:\n```json\n{\"valid\": false, oops}\n```"), {})
        self.assertEqual(H.json_tail_any("Format:\n" + self.OK + "\nVerdict:\n```json\n{\"valid\": false, \"first_error\": \"cut o"), {})
        self.assertIs(H.json_tail_any(self.OK + "\n```json\n[1, 2]\n```")["valid"], True)      # an array is not the verdict

    def test_a_self_contradicting_verdict_is_not_an_acceptance(self):
        ok_a = {"broken": False, "how": None, "severity": "none"}
        self.assertEqual(H.engine_status({"referee": {"valid": True, "first_error": "step 3 divides by zero"}, "adversary": ok_a}), "unjudged")
        self.assertEqual(H.engine_status({"referee": {"valid": True, "first_error": None}, "adversary": {"broken": False, "severity": "fatal"}}), "unjudged")
        for harmless in (None, "", "null", "None", "none found", "Minor typo in step 2, harmless"):
            self.assertEqual(H.engine_status({"referee": {"valid": True, "first_error": harmless}, "adversary": ok_a}), "valid-unrated")

    def test_an_unreadable_verdict_is_asked_for_once_more(self):
        n = {"engine-referee": 0}

        def script(purpose, prompt):
            if purpose == "engine-referee":
                n[purpose] += 1
                if n[purpose] == 1:
                    return "```json\n{valid: nope}\n```"
                return block({"valid": False, "first_error": "gap", "fixable": True})
            return accept(purpose)
        v = H.engine_validate(Call(script), H.EngineSettings(), "P", "K", C("C1", "s", "p"), H._DiscoverySpend(10))
        self.assertEqual((n["engine-referee"], v["status"]), (2, "broken"))


class Repairs(unittest.TestCase):
    def test_a_repair_is_written_and_judged_with_its_lemmas(self):
        broken = C("C9", "T", "By C5.", None)
        broken["validation"] = {"referee": {"valid": False, "first_error": "gap", "fixable": True}, "adversary": {"broken": False}, "status": "broken"}
        led = [C("C5", "the sign lemma", "x", "valid-routine"), broken]

        def script(purpose, prompt):
            if purpose == "engine-repair":
                return "=== VERDICT\nREPAIRED\n=== STATEMENT\nT\n=== CHANGES\nfixed\n=== PROOF\nBy C5, twice.\n"
            return accept(purpose)
        call = Call(script)
        r = H.engine_repair(call, H.EngineSettings(), "P", "K", broken, H._DiscoverySpend(10), ledger=led)
        self.assertIn("the sign lemma", call.prompts("engine-repair")[0])
        self.assertIn("the sign lemma", call.prompts("engine-referee")[0])
        self.assertEqual(r["validation"]["lemmas"], ["C5"])

    def test_a_literature_demotion_survives_a_resolve(self):
        c = C("C1", "t", "p", "validated-new")
        H.engine_resolve([c])
        H.literature_demote(c["validation"], {"verdict": "known"})
        H.engine_resolve([c])
        self.assertEqual(c["validation"]["status"], "valid-known")


class Statements(unittest.TestCase):
    def test_relations_and_quantifiers_are_part_of_a_statement(self):
        n = H._norm_statement
        self.assertNotEqual(n("f(n) ≤ 3 for all n"), n("f(n) ≥ 3 for all n"))
        self.assertNotEqual(n("f(n) < 3"), n("f(n) ≤ 3"))
        self.assertNotEqual(n("∀ε ∃N, a_N < ε"), n("∃N ∀ε, a_N < ε"))
        self.assertNotEqual(n("n+1 is prime"), n("n-1 is prime"))
        self.assertEqual(n("f(n) <= 3."), n("f(n)  \\le 3"))
        self.assertEqual(n("P is Multiplicative."), n("p is multiplicative"))


if __name__ == "__main__":
    unittest.main()
