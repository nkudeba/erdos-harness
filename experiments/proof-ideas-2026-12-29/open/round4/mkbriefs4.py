import json, re
from pathlib import Path
CON = {
 "1060": [
  ("UNBOUNDEDNESS BY PIGEONHOLE", "Prove sup_n f(n) = infinity UNCONDITIONALLY (we found no public proof: Kominers' f >= 52 is one example, and the Mersenne star needs infinitely many Mersenne primes). The barriers above say polynomial families need a Landau-type prime-values theorem, so use a NON-polynomial route: pigeonhole or counting over many k built from primes with smooth shifts (Baker-Harman type shifted smooth primes are unconditional), the reduction lemma (many pairwise coprime gadgets with one common ratio give f >= C(m, m/2)), or its smooth-ratio pigeonhole version."),
  ("UNBOUNDEDNESS BY GADGET SUPPLY", "Prove sup_n f(n) = infinity UNCONDITIONALLY by producing, for every m, m pairwise coprime collision gadgets (a_i, b_i) with the same ratio a_i sigma(a_i) / (b_i sigma(b_i)), or near-gadgets whose ratios are smooth enough for a pigeonhole. Explicit families with infinitely many members built from KNOWN unconditional inputs (Dirichlet, Chen, Baker-Harman, sieve lower bounds for almost-primes) are the way; check that no barrier above excludes your family."),
  ("ANY CONSTRUCTIVE ROUTE", "Make constructive progress: sup f = infinity unconditionally, or an unconditional disproof, or an explicit unconditional lower bound f(n) >= g(n) along an infinite sequence with g -> infinity. No barrier results this time: a barrier does not count."),
 ],
 "1056": [
  ("DUPLICATION CHAINS", "A formal model found that Legendre duplication, (2j)! = 4^j j! T_j with T_j = (2j-1)!!/2^j, makes chains F_x = F_2x = F_4x = ... possible when 4^x and T_x satisfy suitable congruences, and that such chains grow forced classes like 3r rather than 2r. Turn this into a theorem about ACTUAL primes: infinitely many p with K(p) >= 5 (any common value), or >= 6, or unbounded K(p). Use unconditional inputs only (e.g. primes dividing 4^x - 1, 2^x + 1 or other cyclotomic values, which exist unconditionally by Zsigmondy)."),
  ("COUNTING OVER PRIMES", "Prove that K(p) >= 5 (or larger) for infinitely many p by counting: lower-bound the number of primes p <= X and coincidences n! = m! mod p via character sums, moments, or the divisors of the numbers (b!/a!) - 1, rather than by an explicit family. An average or positive-proportion statement counts."),
  ("ANY CONSTRUCTIVE ROUTE", "Make constructive progress: infinitely many p with K(p) >= 5 at any common value, or >= 6, or unboundedness. No barrier results this time: a barrier does not count."),
 ],
}
for n in ("1060", "1056"):
    b3 = Path(f"open3/{n}-1/brief.md").read_text(encoding="utf-8")
    head = b3[:b3.index("## Your lens:")]
    rules = b3[b3.index("## Rules"):]
    d3 = json.loads(Path(f"open-ref3/{n}/ref.json").read_text(encoding="utf-8"))
    r3 = "\n".join(f"- {v['strongest_proved']}" for v in d3.values() if isinstance(v, dict) and v.get("verdict") == "sound")
    for k, (lname, ltext) in enumerate(CON[n], 1):
        d = Path(f"open4/{n}-{k}"); d.mkdir(parents=True, exist_ok=True)
        (d / "brief.md").write_text(head.rstrip() + f"""

## Proved by a third round of attempts (refereed; KNOWN, do not re-prove)

{r3}

## Your task: {lname}

{ltext}

Anything already listed above does not count, and this round a barrier (a proof that some approach fails) does not count
either. If you cannot get the full target, prove the strongest constructive statement you can toward it, and say exactly
which unconditional inputs you use.

""" + rules, encoding="utf-8")
    print(n, len((d / "brief.md").read_text(encoding="utf-8")))
