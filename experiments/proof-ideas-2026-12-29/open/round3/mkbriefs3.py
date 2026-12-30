import json, re
from pathlib import Path
LENS = {
 1: ("AVOID THE CROWD", "Many strong AI-assisted researchers attacked this problem in December 2026, and independent attempts keep "
     "finding the same first idea. Before you start, write down in ANSWER.md the three most natural approaches; all of them are "
     "probably taken (see below). Then deliberately work on a different approach, one a crowd would not try first."),
 2: ("IMPORT A TOOL", "Import a tool from another field (for example ergodic theory, additive combinatorics, algebraic geometry, "
     "Galois or class field theory, sieve theory, probability, model theory, linear algebra over finite fields) and make it do "
     "real work here. Say in KEY IDEA which tool and why it bites."),
 3: ("BUILD THE MISSING INGREDIENT", "The barrier theorems below say what any proof must contain. Identify the exact missing "
     "ingredient they demand, and either build it (a proof), build it under the weakest hypothesis you can, or prove that it "
     "cannot exist in the form people would try."),
}
TARGETS = {
 "1060": "Targets, any one of which is real progress: (a) prove sup_n f(n) = infinity unconditionally, if you cannot find that "
         "it is already known in the material below (we found no public unconditional proof); (b) an unconditional disproof of "
         "f(n) <= n^{o(1/log log n)}; (c) f(n) <= 1 for every odd n; (d) a sharper barrier: rule out a wider class of constructions.",
 "1056": "Targets, any one of which is real progress: (a) infinitely many pentads unconditionally, e.g. a prime dividing two "
         "seeds (q1! - 1 and q2! - 1, or two values of (2d-1)!! - 2^d) infinitely often in the right shape; (b) K(p) >= 5 for "
         "infinitely many p at ANY common value; (c) unboundedness of K(p); (d) a sharper barrier: what two relations can force.",
}
for n in ("1060", "1056"):
    base = Path(f"open/{n}-1/brief.md").read_text(encoding="utf-8")
    head, rules = base[:base.index("## Rules")], base[base.index("## Rules"):]
    nov = Path(f"open-ref/{n}-novelty.md").read_text(encoding="utf-8")
    nov = nov[:nov.find("## Sources and queries")] if "## Sources and queries" in nov else nov
    refs = []
    for f in sorted(Path("open-ref").glob(f"{n}*/ref.json")):
        d = json.loads(f.read_text(encoding="utf-8"))
        items = [d] if "verdict" in d else [v for v in d.values() if isinstance(v, dict)]
        refs += [i["strongest_proved"] for i in items if i.get("verdict") == "sound"]
    known2 = "\n".join(f"- {r}" for r in refs)
    for k, (lname, ltext) in LENS.items():
        d = Path(f"open3/{n}-{k}"); d.mkdir(parents=True, exist_ok=True)
        (d / "brief.md").write_text(head.rstrip() + f"""

## Proved by an earlier round of attempts (refereed; KNOWN, do not re-prove)

{known2}

## What a literature check then found already public (KNOWN; this is the frontier)

{nov.strip()}

## Your lens: {lname}

{ltext}

{TARGETS[n]}

A result already listed anywhere above does not count. A barrier (a proof that a class of approaches cannot work) counts if
it is sharper than the ones above.

""" + rules, encoding="utf-8")
    print(n, len((d / "brief.md").read_text(encoding="utf-8")))
