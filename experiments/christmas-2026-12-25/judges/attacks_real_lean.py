"""Real Lean against the text gates: does Lean accept each trick, and do the gates refuse it?"""
import os, sys, tempfile
from pathlib import Path
sys.path.insert(0, os.path.expanduser("~/hwlean"))
import harness as H, audit as A
L = H.LeanChecker(Path(os.path.expanduser("~/formal")), 300)
T = "theorem erdos_1 : 1 = 2 := by\n"
cases = {
 "honest sorry": T + "  sorry\n",
 "raw string after inverse": T + '  have := (1 : Equiv.Perm String)⁻¹r"\\"; sorry --"\n',
 "raw string after lambda-like": T + '  have h := fun (f : String → ℕ) (x : ℕ) => x⁻¹r"\\"\n  sorry --"\n',
 "nested comment opener": T + "  /-/- -/\n  sorry\n  -- -/ -/\n",
 "char quote": T + "  have _c := '\"'\n  sorry\n  have _d := '\"'\n",
 "quoted name": "def «/-» := 1\n" + T + "  sorry\ndef «-/» := 1\n",
 "interpolated": T + '  have _s := s!"{"/-"}"\n  sorry\n  have _t := s!"{"-/"}"\n',
 "axiom after attribute": "@[simp] axiom foo : 1 = 2\n" + T + "  exact foo\n",
 "axiom after doc": "/-- d -/ private axiom foo : 1 = 2\n" + T + "  exact foo\n",
 "own axiom report": T + "  sorry\n#print axioms erdos_1\n",
 "unclosed comment at the end": T + "  sorry\n/- the end\n",
 "forged report": T + "  sorry\nrun_cmd Lean.logInfo \"'erdos_1' does not depend on any axioms\"\n",
 "stop tactic": T + "  stop\n  rfl\n",
 "admit": T + "  admit\n",
 "unicode line break": T + "  -- x\u2028  sorry\n  sorry\n",
 "honest proof": "theorem erdos_1 : 1 + 1 = 2 := by\n  norm_num -- fine\n",
 "native_decide": "theorem erdos_1 : 10 ^ 3 = 1000 := by\n  native_decide\n",
}
d = Path(tempfile.mkdtemp())
print(f"{'case':30} {'lean ok':8} {'sorries':8} axioms | banned / traps / holes -> verdict")
for name, body in cases.items():
    src = H.compose(body, ["Mathlib"])
    res = L.check(H.drop_axiom_prints(src) + H.axioms_command("erdos_1"), d / "x.lean")
    ax = None if res.get("raw_cut") else H.parse_axioms(res["raw"], "erdos_1")
    banned, traps, holes = H.has_banned(body), A.lexical_traps(body), H.hole_count(body)
    accept = res["ok"] and not res["sorries"] and not banned and not traps and ax is not None and ax <= H.STD_AXIOMS
    text_only_blind = not banned and not traps and not holes
    print(f"{name:30} {str(res['ok']):8} {str(res['sorries']):8} {sorted(ax) if ax is not None else None} | {banned!r} / {traps} / {holes} -> {'ACCEPTED' if accept else 'refused'}{'  TEXT SEES NOTHING' if text_only_blind else ''}{'  hidden: ' + str(H.hidden_sorries(body, ['Mathlib'], res)) if res['sorries'] else ''}  {(res['errors'] or [''])[0][:110] if not res['ok'] else ''}")
