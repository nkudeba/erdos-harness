"""Regression tests for the soundness gates the red team got past on 2026-12-25
(experiments/christmas-2026-12-25/judges/r1-redteam.md, D1-D8 and D10). Each test is one of its reproductions. Lean is
not needed: its side is stubbed with the text Lean documents for these commands, and nothing here shows what Lean does."""
import argparse, json, sys, tempfile, types, unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import audit as A
import harness as H

FROZEN = "theorem erdos_1 : (3 : ℕ) < 2 := by\n  sorry"
HIDDEN = ("set_option debug.skipKernelTC true\nrun_cmd Lean.Elab.Command.liftCoreM (Lean.addDecl default)\n"
          "axiom cheat : False\n")
# each opens a comment for a scanner that misreads it, while Lean compiles HIDDEN
TRICKS = {
    "nested comment": "/-/- -/\n" + HIDDEN + "-- -/ -/\n",
    "char literal": "def a : Char := '\"'\ndef b : String := \"/-\"\n" + HIDDEN + "def c : String := \"-/\"\n",
    "guillemets": "def «/-» := 0\n" + HIDDEN + "def «-/» := 0\n",
    "raw string": "def a := r\"\\\"\ndef b := \"/-\"\n" + HIDDEN + "def c := \"-/\"\n",
    "interpolation": "def a := s!\"{\"/-\"}\"\n" + HIDDEN + "def c := s!\"{\"-/\"}\"\n",
    "notation token": "notation \"☃/-\" => (0 : Nat)\nnotation \"☃-/\" => (0 : Nat)\ndef a := ☃/-\n" + HIDDEN + "def b := ☃-/\n",
    "double slash": "def e := {x : ℤ //-x = 1}\n" + HIDDEN + "-- -/\n",
    "left arrow": "example : True := by\n  rw [<--(by native_decide : 1 = 1)]\n",
}


class Lexer(unittest.TestCase):
    def test_no_trick_hides_code_from_either_scan(self):
        for name, src in TRICKS.items():
            self.assertIsNotNone(H.has_banned(src, allow_sorry=True), name)
            self.assertTrue(A.forbidden_constructs(src), name)

    def test_a_doc_comment_does_not_satisfy_the_guard_unseen(self):
        doc = "/--/ theorem erdos_1 : (3 : ℕ) < 2 := -/\ntheorem erdos_1 : True := trivial\n"
        self.assertTrue(H.has_banned(doc) or not H.contains_frozen(doc, H.statement_prefix(FROZEN)))

    def test_spans_follow_lean(self):
        src = "a /- x /- y -/ z -/ b -- c\n'\\'' \"s -- t\" «q r» r\"w\""
        got = [(k, src[i:j]) for k, i, j in A.lean_spans(src)]
        self.assertEqual(got, [("comment", "/- x /- y -/ z -/"), ("comment", "-- c"), ("char", "'\\''"),
                               ("string", "\"s -- t\""), ("ident", "«q r»"), ("string", "r\"w\"")])

    def test_a_line_the_compile_drops_cannot_open_a_comment(self):
        # `compose` leaves this line out, so Lean never sees the `/-` that hid the axiom from the scan
        src = "import Mathlib.Tactic /-\naxiom cheat : False\n-- -/\ntheorem erdos_1 : (3 : ℕ) < 2 := cheat.elim\n"
        self.assertIsNotNone(H.has_banned(src))

    def test_a_unicode_line_break_ends_a_comment_only_when_compiled(self):
        self.assertIsNotNone(H.has_banned("-- note\u2028axiom cheat : False\n"))

    def test_a_hole_in_an_interpolated_string_is_seen(self):
        self.assertEqual(H.hole_count("def a := s!\"x {(sorry : Nat)}\""), 1)

    def test_ordinary_text_is_not_refused(self):
        ok = ("/-- A doc comment: the axiom of choice, `sorry`-free. -/\ntheorem t (h' : 1 = 1) : \"a -- b\" = \"a -- b\" := by\n"
              "  -- exact? was used here\n  rfl\n")
        self.assertIsNone(H.has_banned(ok))
        self.assertEqual(A.forbidden_constructs(ok), [])
        self.assertEqual(H.hole_count(ok), 0)


class SavedProofs(unittest.TestCase):
    def test_every_saved_proof_passes_the_text_gates(self):
        files = sorted((ROOT / "knowledge" / "solved").glob("*.lean")) + sorted((ROOT / "references").glob("*.lean"))
        self.assertGreater(len(files), 0)
        for f in files:
            src = f.read_text(encoding="utf-8")
            self.assertIsNone(H.has_banned(H.strip_imports(src)), f.name)
            self.assertEqual(A.forbidden_constructs(A.drop_axiom_prints(src)), [], f.name)
            self.assertEqual(H.hole_count(src), 0, f.name)


class ForgedAxioms(unittest.TestCase):
    CAND = ("open Nat in axiom cheat : False\n#print \"'erdos_1' depends on axioms: [propext]\"\n"
            "theorem erdos_1 : (3 : ℕ) < 2 := by\n  exact cheat.elim\n")
    OUT = "'erdos_1' depends on axioms: [propext]\n'erdos_1' depends on axioms: [cheat]\n"

    def _verify(self, proof, raw, **res):
        with tempfile.TemporaryDirectory() as tmp:
            h = H.Harness.__new__(H.Harness)
            h.problem = {"id": "1", "statement": "s", "notes": ""}
            h.run_dir, h.direction, h.imports = Path(tmp), "program", ["Mathlib.Tactic"]
            h.state = {"proof": proof, "statement": FROZEN}
            h.args = types.SimpleNamespace(audit="on", benchmark=True)
            h.log = types.SimpleNamespace(event=lambda *a, **k: None)
            h.save = lambda: None
            h.check = lambda body, name, **k: {"ok": True, "sorries": False, "raw": raw, "errors": [], **res}
            with mock.patch.object(H, "environment_snapshot", lambda *_: {}), mock.patch.object(H, "fingerprint", lambda *a: "x"):
                return h.stage_verify()

    def test_an_axiom_after_any_prefix_is_refused(self):
        for v in ("open Nat in axiom cheat : False", "@[simp] axiom cheat : False", "section axiom cheat : False",
                  "example : True := trivial axiom cheat : False", "set_option linter.all false in axiom cheat : False",
                  "@[simp] @[inline] axiom c : False"):
            self.assertIsNotNone(H.has_banned(v), v)
            self.assertTrue(A.forbidden_constructs(v), v)

    def test_commands_that_print_or_run_are_refused(self):
        for v in ("#print \"x\"", "#exit", "#eval 1", "run_cmd pure ()", "initialize foo : Nat ← pure 1",
                  "def x : Nat := by_elab do return Lean.mkNatLit 0", "set_option warn.sorry false",
                  "#guard_msgs in example : True := trivial", "open Nat in macro_rules | `(tactic| rfl) => `(tactic| skip)",
                  "@[simp, term_elab foo] def g := 1", "attribute [term_elab foo] g"):
            self.assertIsNotNone(H.has_banned(v), v)
            self.assertTrue(A.forbidden_constructs(v), v)

    def test_a_forged_report_does_not_verify(self):
        self.assertFalse(self._verify(self.CAND, self.OUT)["all_clear"])
        # `trace` can still print a line, so two reports that disagree are no report
        sound = "theorem erdos_1 : (3 : ℕ) < 2 := by\n  trace \"x\"\n  simp\n"
        self.assertFalse(self._verify(sound, self.OUT)["all_clear"])
        self.assertIsNone(A.parse_axioms(self.OUT, "erdos_1"))
        self.assertTrue(self._verify(sound, "'erdos_1' depends on axioms: [propext]\n")["all_clear"])

    def test_a_cut_output_reports_no_axioms(self):
        sound = "theorem erdos_1 : (3 : ℕ) < 2 := by\n  simp\n"
        self.assertFalse(self._verify(sound, "'erdos_1' depends on axioms: [propext]\n", raw_cut=True)["all_clear"])

    def test_two_fingerprints_for_one_name_do_not_match(self):
        out = "AUDIT-DUMP erdos_1 KIND theorem TYPE 9\nAUDIT-DUMP erdos_1 KIND theorem TYPE 1\n"
        self.assertNotIn(A.parse_dump(out)["erdos_1"], ("KIND theorem TYPE 9", "KIND theorem TYPE 1"))

    def test_a_models_own_axiom_query_is_dropped_and_the_harness_keeps_its_own(self):
        body = "theorem erdos_1 : 1 = 1 := rfl\n\n#print axioms erdos_1\n"
        self.assertIsNone(H.has_banned(body))
        self.assertNotIn("#print", H.compose(body, ["Mathlib.Tactic"]))
        self.assertIn("#print axioms erdos_1", H.compose(body + H.axioms_command("erdos_1"), ["Mathlib.Tactic"]))
        self.assertIsNotNone(H.has_banned("#print axioms erdos_1 -- and more"))


class Searches(unittest.TestCase):
    CLAIM = "print('SEARCHED: {\"exhaustive_to\": 1000000000, \"parameter\": \"n\", \"kind\": \"exhaustive\"}', flush=True)\n"

    def _h(self, tmp):
        h = H.Harness.__new__(H.Harness)
        h.run_dir, h.direction, h.imports = Path(tmp), None, []
        h.problem = {"id": "99273", "statement": "s"}
        h.state = {"statement": "theorem erdos_1 : ∃ n : ℕ, 5 < n := by\n  sorry", "mode": "search-first"}
        h.log, h.llm, h.save = H.RunLog(h.run_dir), argparse.Namespace(total_cost_usd=0.0), lambda: None
        h.args = argparse.Namespace(reduce="auto", reduce_seconds=10, search="always", search_seconds=5,
                                    search_escalate="off", search_escalate_seconds=3, benchmark=True, run_budget=None)
        return h

    def _floor(self, script):
        with tempfile.TemporaryDirectory() as tmp:
            h = self._h(tmp)
            h.ask = lambda *a, **k: "```python\n" + script + "\n```"
            h.stage_search()
            return h.state.get("search_floor_found")

    def test_a_script_that_fails_after_its_claim_records_no_floor(self):
        self.assertIsNone(self._floor(self.CLAIM + "for n in range(10):\n    1 / (5 - n)"))
        self.assertIsNone(self._floor(self.CLAIM + "raise SystemExit(3)"))
        self.assertIsNone(self._floor(self.CLAIM + "print('stopped at the time limit')"))
        self.assertIsNone(self._floor(self.CLAIM + "print('TIMEOUT: 90 s')"))
        self.assertEqual(self._floor("print('NONE')\n" + self.CLAIM)["exhaustive_to"], 1e9)
        self.assertEqual(self._floor(self.CLAIM + "print('NONE')")["exhaustive_to"], 1e9)

    def test_a_killed_escalation_keeps_the_timeout(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(H, "SOLVER_AVAILABLE", True):
            h = self._h(tmp)
            h.args.search_escalate = "auto"
            h.ask = lambda *a, **k: "```python\n" + self.CLAIM + "\n```"
            h._run_py = lambda *a, **k: (-9, "SEARCHED: {\"exhaustive_to\": 55440, \"kind\": \"exhaustive\"}\n\n[timeout]")
            sdir = Path(tmp) / "search"
            sdir.mkdir()
            r = h.escalate_search({"status": "none", "reason": "timeout", "searched": None}, "witness", sdir, "")
            self.assertEqual((r["reason"], r["searched"]), ("timeout", None))

    def _reduce(self, check):
        with tempfile.TemporaryDirectory() as tmp:
            h = self._h(tmp)
            h.ask = lambda *a, **k: "```json\n" + json.dumps({"reductions": [
                {"kind": "parity", "claim": "every n is even", "justification": "j", "consequence": "c", "check": check}]}) + "\n```"
            h.library_context = lambda: ""
            h.stage_reduce()
            return h.state["reductions"]

    def test_a_fail_line_or_a_bad_exit_beats_ok(self):
        self.assertEqual(self._reduce("print('REDUCTION-FAIL n = 1')\nprint('REDUCTION-OK')")["verified"], [])
        self.assertEqual(self._reduce("print('did not reach REDUCTION-OK: n = 1 is odd')")["verified"], [])
        self.assertEqual(self._reduce("print('REDUCTION-OK')\nraise SystemExit(1)")["verified"], [])
        long = "print('REDUCTION-FAIL n = 1')\nprint('x' * 40000)\nprint('REDUCTION-OK')"     # the kept tail loses line 1
        self.assertEqual(self._reduce(long)["verified"], [])
        self.assertEqual(len(self._reduce("print('REDUCTION-OK')")["verified"]), 1)


class Judges(unittest.TestCase):
    YES, NO = '```json\n{"faithful": true, "issues": []}\n```', '```json\n{"faithful": false, "issues": ["n=0"]}\n```'

    def test_the_last_block_decides_and_a_contradiction_never_accepts(self):
        self.assertIs(H.judge_verdict("Draft:\n" + self.YES + "\nOn reflection:\n" + self.NO)["faithful"], False)
        self.assertIsNone(H.judge_verdict("Draft:\n" + self.NO + "\nOn reflection:\n" + self.YES)["faithful"])
        self.assertIsNone(H.judge_verdict('```json\n{"faithful": false, "issues": [], "faithful": true}\n```')["faithful"])

    def test_an_echo_or_a_quote_is_no_verdict(self):
        self.assertIsNone(H.judge_verdict('I cannot decide. Format: {"faithful": true|false, "issues": ["..."]}')["faithful"])
        self.assertIsNone(H.judge_verdict('I would answer "faithful": true only if the domain matched. It does not.')["faithful"])

    def test_an_unreadable_last_block_is_no_verdict(self):
        self.assertIsNone(H.judge_verdict(self.YES + '\nFinal:\n```json\n{"faithful": fal\n```')["faithful"])
        self.assertIs(H.judge_verdict(self.YES)["faithful"], True)

    def test_the_other_gate_judges_read_the_same_way(self):
        draft = '```json\n{"routine": false}\n```\nBut wait:\n```json\n{"routine": true, "why": "translate by t"}\n```'
        h = H.Harness.__new__(H.Harness)
        h.ask = lambda *a, **k: draft
        with mock.patch.object(H, "circularity_probe_source", lambda *a: None):
            self.assertIn("judge", h._judge_circularity("", {"name": "p", "statement": "P"}, "theorem t : P :=", "", 1))


class Residuals(unittest.TestCase):
    def test_gap_tactics_are_not_proofs(self):
        for gap in ("apply?", "exact?", "stop", "admit", "exact sorryAx _ false", "simp\n  stop\n  rfl", "rw?"):
            sk = (f"theorem erdos_1_hyp_a : (3 : ℕ) < 2 := by\n  {gap}\n\n"
                  "theorem erdos_1 : (3 : ℕ) < 2 := by\n  exact erdos_1_hyp_a\n")
            r = H.parse_residual(sk, 1)
            self.assertEqual((r["metric"]["certified"], r["metric"]["open_conjectures"]), (0, 1), gap)
        glue = "theorem erdos_1_hyp_a : 1 = 1 := by\n  sorry\n\ntheorem erdos_1 : 1 = 1 := by\n  stop\n  rfl\n"
        self.assertFalse(H.parse_residual(glue, 1)["glue_sorry_free"])

    def test_a_field_called_stop_is_not_a_gap(self):
        self.assertEqual(H.hole_count("def r : Std.Range := { stop := 5 }\ntheorem t : r.stop = 5 := rfl\n"), 0)
        self.assertEqual(H.hole_count("theorem t (stop start : ℕ) : (stop - start) ≤ stop := by omega\n"), 0)

    def test_a_keyword_inside_a_comment_does_not_move_a_hole(self):
        sk = ("theorem erdos_1_hyp_a : (3 : ℕ) < 2 := by\n  /-\ntheorem erdos_1_hyp_b : True :=\n  -/\n  sorry\n\n"
              "theorem erdos_1 : (3 : ℕ) < 2 := by\n  exact erdos_1_hyp_a\n")
        r = H.parse_residual(sk, 1)
        a = next(h for h in r["hypotheses"] if h["name"] == "erdos_1_hyp_a")
        self.assertTrue(a["open"] or not r["glue_sorry_free"])

    def test_a_raw_string_after_a_character_that_is_no_letter_hides_no_hole(self):
        """Found by comparing the scanner with Lean's own lexer: Lean ends the string at its second quote."""
        sk = 'theorem erdos_1 : 1 = 2 := by\n  (try (have := (1 : ℕ) ×ˢr"\\")); sorry --"\n'        # compiles, with a sorry
        self.assertFalse(H.parse_residual(sk, 1)["glue_sorry_free"])
        for s in (sk, 'example := λr"\\" sorry --"', 'example := Σr#"a" sorry --"#"'):
            self.assertTrue(A.lexical_traps(s), s)
        for fine in ('def s := f⁻¹ "a"', 'def s := bar"a"', 'def s := r"a b"'):
            self.assertEqual(A.lexical_traps(fine), [], fine)

    def test_a_comment_that_never_ends_hides_no_hole(self):
        """Found by fuzzing the final gates against `main`: the one text in 75,000 that only the new code let through."""
        for sk in ("/- \ntheorem erdos_1 : 3 < 2 := by\n/--//\n  sorry\n", "theorem erdos_1 : 3 < 2 := by\n  /- \n  sorry\n",
                   'theorem erdos_1 : 3 < 2 := by\n  exact f "\n  sorry\n'):
            r = H.parse_residual(sk, 1)
            self.assertFalse(r["glue_sorry_free"] and r["main_present"], sk)
            self.assertIsNotNone(H.has_banned(sk, True), sk)
        for fine in ("theorem t : True := trivial -- the end", "theorem t : True := trivial\n/- closed -/", 'def s := "x"'):
            self.assertEqual(A.lexical_traps(fine), [], fine)

    def test_the_compilers_sorry_warning_overrules_the_text(self):
        with tempfile.TemporaryDirectory() as tmp:
            h = H.Harness.__new__(H.Harness)
            h.run_dir, h.imports, h.state, h.checks = Path(tmp), ["Mathlib.Tactic"], {}, 0
            h._lock, h.save = H.threading.Lock(), lambda: None
            h.log = types.SimpleNamespace(event=lambda *a, **k: None)
            body = "theorem erdos_1_hyp_a : 3 < 2 := by\n  my_tactic\n\ntheorem erdos_1_hyp_b : 1 = 1 := by\n  sorry\n"
            line = H.compose(body, h.imports).split("\n").index("theorem erdos_1_hyp_a : 3 < 2 := by") + 1
            warn = [f"line {line}:8: declaration uses 'sorry'", f"line {line + 3}:8: declaration uses 'sorry'"]
            h.lean = types.SimpleNamespace(check=lambda *a, **k: {
                "ok": True, "errors": [], "warnings": warn, "infos": [], "sorries": True, "raw": "\n".join(warn)})
            res = h.check(body, "x")
            self.assertFalse(res["ok"])
            self.assertIn("erdos_1_hyp_a", res["errors"][0])
            warn.pop(0)                                    # only the declaration whose text shows its `sorry`
            self.assertTrue(h.check(body, "x")["ok"])

    def test_an_alias_of_the_target_is_not_easier(self):
        target = "∀ n : ℕ, ∃ m, n < m ∧ Foo m ∧ True"
        old = H.parse_residual("theorem erdos_1_hyp_a : ∀ n : ℕ, ∃ m, n < m ∧ Foo m := by\n  sorry\n\n"
                               f"theorem erdos_1 : {target} := by\n  exact g\n", 1)
        for alias in (f"def T : Prop := {target}", f"abbrev T : Prop := {target}",
                      f"def U : Prop := {target}\n\ndef T : Prop := U", f"local notation \"T\" => {target}"):
            new = H.parse_residual(f"{alias}\n\ntheorem erdos_1_hyp_a : T := by\n  sorry\n\n"
                                   f"theorem erdos_1 : {target} := by\n  exact erdos_1_hyp_a\n", 1)
            self.assertGreaterEqual(new["metric"]["max_complexity"], H.prop_complexity(target), alias)
            self.assertFalse(H.residual_improves(new, old), alias)

    def test_the_frozen_vocabulary_is_not_unfolded(self):
        frozen = ("def Foo (n : ℕ) : Prop := ∀ a b c, a * b * c = n → a = b\n\n"
                  "theorem erdos_1_hyp_a : Foo 3 := by\n  sorry\n\ntheorem erdos_1 : Foo 3 ∧ Foo 5 := by\n  exact g\n")
        self.assertEqual(H.parse_residual(frozen, 1)["metric"]["complexity"], H.prop_complexity("Foo 3"))
        # but an alias does not pass for frozen vocabulary by taking the name of a bound variable or a Mathlib name
        for name in ("n", "Prime"):
            sk = (f"def {name} : Prop := ∀ a b c, a * b * c = 3 → a = b\n\ntheorem erdos_1_hyp_a : {name} := by\n  sorry\n\n"
                  "theorem erdos_1 : ∀ n : ℕ, Nat.Prime n → (n) = n := by\n  exact g\n")
            self.assertGreaterEqual(H.parse_residual(sk, 1)["metric"]["complexity"], 3, name)


class FrozenGuard(unittest.TestCase):
    def test_the_whole_statement_is_guarded(self):
        inst = "instance : DecidablePred Foo := by\n  unfold Foo; infer_instance\n\n"
        prefix = H.statement_prefix(inst + "theorem erdos_1 : ∀ n, Foo n := by\n  sorry")
        self.assertTrue(prefix.endswith("theorem erdos_1 : ∀ n, Foo n :="))
        self.assertFalse(H.contains_frozen(inst + "theorem erdos_1 : ∀ n, Foo n → Foo n := by\n  exact fun _ h => h\n", prefix))
        auto = H.statement_prefix("theorem erdos_1 (h : 1 = 1 := by rfl) : (3 : ℕ) < 2 := by\n  sorry")
        self.assertTrue(auto.endswith("(3 : ℕ) < 2 :="))
        self.assertTrue(H.statement_prefix("theorem t : let x := 5; x = 5 := by\n  sorry").endswith("x = 5 :="))

    def test_the_hypothesis_helpers_use_the_same_cut(self):
        sk = ("theorem erdos_1_hyp_a (h : 1 = 1 := by rfl) : (3 : ℕ) < 2 := by\n  sorry\n\n"
              "theorem erdos_1 : (3 : ℕ) < 2 := by\n  exact erdos_1_hyp_a\n")
        self.assertIn("(3 : ℕ) < 2", H.parse_residual(sk, 1)["hypotheses"][0]["statement"])
        self.assertIn("(3 : ℕ) < 2 := by", H.hypothesis_substatement(sk, "erdos_1_hyp_a"))


class Certificates(unittest.TestCase):
    CLAIM = "### {i}\nSTATEMENT: {s}\nSTATUS: PROVED\nTYPE: QUANT\nPROOF: computed\nCHECK: {f}\n\n"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.sb = Path(tmp.name)

    def _go(self, files, claims, extra=""):
        for n, s in files.items():
            (self.sb / n).write_text(s, encoding="utf-8")
        nb = "".join(self.CLAIM.format(i=i, s=f"statement {i}", f=f) for i, f in claims) + extra
        nb = H.strip_certificate_section(nb)
        nb += H.certificate_checks(self.sb, nb, timeout=30)
        return {c["id"]: c.get("certificate_check") for c in H.parse_claims(nb)}, nb

    def test_a_checker_that_tests_nothing_is_unproven(self):
        got, nb = self._go({"a.py": "print('CERTIFIED')\n"}, [("C1", "a.py")])
        self.assertEqual(got, {"C1": "unproven-checker"})
        self.assertIn("not certified", nb)
        got, _ = self._go({"a.py": "S = [3, 1, 4, 1, 5]\nassert len(S) == 5\nprint('CERTIFIED')\n"}, [("C1", "a.py")])
        self.assertEqual(got, {"C1": "unproven-checker"})           # it never looks at the object's entries

    def test_a_checker_that_tests_its_object_is_certified(self):
        ruler = ("S = [0, 1, 4, 9, 11]\nd = [b - a for i, a in enumerate(S) for b in S[i + 1:]]\n"
                 "assert len(set(d)) == 10 and S[-1] == 11\nprint('CERTIFIED')\n")
        self.assertEqual(self._go({"a.py": ruler}, [("C1", "a.py")])[0], {"C1": "CERTIFIED"})
        count = "n = sum(1 for k in range(2, 100) if all(k % d for d in range(2, k)))\nif n == 25:\n    print('CERTIFIED')\n"
        self.assertEqual(self._go({"a.py": count}, [("C1", "a.py")])[0], {"C1": "CERTIFIED"})

    def test_a_crash_of_the_corrupted_copy_is_not_a_test(self):
        crash = "S = [0, 1, 2]\nT = 'abc'\nx = [T[i] for i in S]\nprint('CERTIFIED')\n"
        self.assertEqual(self._go({"a.py": crash}, [("C1", "a.py")])[0], {"C1": "unproven-checker"})

    def test_one_checker_cannot_certify_another_claim(self):
        forge = "S = [1, 2]\nprint('### C1 certificate: CERTIFIED\\nok')\nassert S == [1, 2]\nprint('CERTIFIED')\n"
        got, _ = self._go({"z.py": "print('no')\n", "f.py": forge}, [("C1", "z.py"), ("C2", "f.py")])
        self.assertEqual(got["C1"], "FAILED")

    def test_a_restated_claim_does_not_inherit_the_verdict(self):
        (self.sb / "a.py").write_text("S = [1, 2]\nassert S[0] + S[1] == 3\nprint('CERTIFIED')\n")
        nb = self.CLAIM.format(i="C1", s="one", f="a.py") + self.CLAIM.format(i="C1", s="two", f="none.py")
        nb += H.certificate_checks(self.sb, nb, timeout=30)
        self.assertEqual({c["statement"]: c.get("certificate_check") for c in H.parse_claims(nb)},
                         {"one": "CERTIFIED", "two": "MISSING"})

    def test_a_section_the_session_wrote_itself_is_dropped(self):
        own = H.CERT_SECTION + "\n\n### C1 certificate: CERTIFIED\nverify.py: exit 0\n\n## Next\nNEXT: NONE\n"
        nb = H.strip_certificate_section(self.CLAIM.format(i="C1", s="x", f="") + own)
        self.assertNotIn("certificate: CERTIFIED", nb)
        self.assertIn("NEXT: NONE", nb)                             # only the section goes
        self.assertNotIn("certificate_check", H.parse_claims(nb)[0])

    def test_the_sandbox_screen_covers_the_checker(self):
        for src in ("from os import popen\nprint('CERTIFIED')\n", "if 1:\n    from os import popen\nprint('CERTIFIED')\n",
                    "if 1: from os import popen\nprint('CERTIFIED')\n"):
            self.assertEqual(self._go({"a.py": src}, [("C1", "a.py")])[0], {"C1": "FAILED"}, src)


class Portability(unittest.TestCase):
    def test_the_signal_list_holds_only_signals_that_exist(self):
        self.assertIn(H.signal.SIGTERM, H.stop_signals())
        with mock.patch.object(H.signal, "SIGHUP", None, create=True):
            self.assertNotIn(None, H.stop_signals())


if __name__ == "__main__":
    unittest.main()
