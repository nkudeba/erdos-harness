# Fresh open questions: discrete mathematics (scouted 2026-12-25)

Area: math.CO, math.NT, math.MG, math.GR, math.RT, posted Nov–Dec 2026. Work files are in
`C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\fresh-discrete` (`bins/`, `tm/`, `stern/`, `uam/`).
Two sessions: 04:13–04:35, then 17:00–17:30 (the session was down in between).

**Outcome.** Two of the three questions I tested most were already answered elsewhere: one has a Lean-verified claim of
a solution, and the other already follows from a 2021 paper. Only one candidate survives, with a low probability.
Nothing was settled.

## How I searched

- arXiv advanced search over abstracts, Nov 1 to Dec 25 2026, with these phrases: "open problems", "we conjecture",
  "remains open", "open questions", "exhaustive search", "conjecture computer", OEIS, "small cases", "smallest open",
  "first open case" / "cases remain", "computational evidence", SAT/integer programming, and "we ask" / "we pose".
  The searches covered about 250 abstracts.
- For every shortlisted question, prior art: arXiv full-text and later versions, the OEIS entry, GitHub issue search
  (which covers Physics Commons, open_quantum_problems, trureturing and similar registries), web search, and the
  paper's own reference list. zbMATH and MathOverflow were not checked, for lack of time.

---

## Candidate 1 (the only survivor): a(24) of OEIS A013927, Winkler's "sorting pairs in bins"

**1. Question.** Source: arXiv:2612.11309v1 (M. Strehler, 7 Dec 2026), Section 5 and the abstract. The paper
calls n = 24 "the smallest open case".

- **Setup.** There are n bins, each holding two balls. Bin i starts with two balls labelled n+1−i, and the goal is to
  have both balls labelled i in bin i.
- **Moves.** A move exchanges one ball of bin i with one ball of bin i+1.
- **The value.** a(n) is the minimum number of moves.
- **Known bounds.** Winkler's potential argument gives a(n) ≥ ⌈n(2n−1)/3⌉, which is 376 for n = 24 and 442 for
  n = 26. The bound is attained for every n ≤ 23 except n = 6, and for n = 25 and 27.
- **What the author asks.** Determine a(24) and a(26). The paper gives no solution of length 376 or 442 and no
  improved lower bound for either.
- **Shape of a tight solution.** Since 24 ≢ 1 (mod 3), a 376-move solution exists iff there is a sequence in which
  every bin is opened exactly once and closed exactly once, and every other move is "perfect" (y < z < x and
  y < w < x). This is Corollary 5 of the paper.

**2. What an answer looks like, and how it is checked.**

- **Yes (most likely):** a list of 376 boundary indices. A 20-line simulator checks it: the start and target
  configurations, adjacency of every move, and the count. The paper's own `verify.py` is a second, independent check.
- **No:** a proof that 376 is impossible, which would make a(24) ≥ 377. That needs an exhaustive search over tight
  sequences with heavy pruning. It is SAT-encodable (pysat is now installed): 376 time steps × 23 boundaries, plus the
  card state. Size is roughly 10^5 variables, and I have not tried it.

**3. Prior art, checked now.**

- **OEIS A013927:** data go to n = 23. A comment gives a(25) and a(27) (Strehler, 8 Dec 2026). The entry still has
  keyword "more" and no a(24).
- **arXiv:** a full-text search on "pairs in bins" / Winkler piles finds only 2612.11309. It has one version, with no
  citing papers.
- **GitHub issues:** zero hits for "A013927" and for "sorting pairs in bins".
- **Other sources:** web search finds only the background (Ito–Teruyama–Yoshida 2012, Nagao–Seto–Teruyama 2015,
  West's REGS page).
- **Verdict:** nobody has posted a(24).

**4. First experiment (run).** I wrote a beam search over single moves, restricted to the tight move set: perfect
moves, plus one opening and one closing per bin.

- **Easy cases:** it solves the bound exactly for n = 5, 8, 9, 11 and 12 in under 7 s, and for n = 15 in 5 s.
- **n = 17:** it solves about 20 of 70 seeded runs in 100 s (beam 2000, score = mobility + noise).
- **n = 18, 20, 24, 26: it fails.**

| n | target | best depth reached |
|---|---|---|
| 18 | 210 | 204 (best of 45 tries, 100 s) |
| 20 | 260 | 252 |
| 24 | 376 | 360 (beam 4000, about 9 min) |
| 26 | 442 | 427 |

- **Other variants did no better.** A wave-level beam (`wave.c`, whole waves as steps, as in the paper) was weaker:
  best 122/126 at n = 14 in 25 s, no solution. A palindromic half-search (reach a σ-symmetric middle state in
  ⌈D/2⌉ moves) hit its depth target at n = 6 and 8 but produced nothing usable.
- **Two n = 18/20 runs at beam 6000** were stopped before they printed their summary, so they say nothing either way.
- **Conclusion:** my search is currently weaker than Strehler's wave DFS. It does not reproduce his n = 18 or n = 20.

**5. Probability.**

- **Settle a(24) in 3 hours: 15%.** This means finding a 376-move solution; I put a(24) = 376 itself at about 85%,
  since the bound holds for every n from 7 to 27 that has been done. **Improve knowledge at all: 20%,** which includes
  an upper bound of 377 or 378, which nobody has published either.
- **Why the author stopped:** his DFS, which works on whole waves and has no learned guidance, ran out at n = 24 and 26.
  The search space grows sharply. Plausible ideas the paper does not use:
  - a SAT encoding of the tight-move constraints with symmetry σ (time reversal, Lemma 9 of the paper);
  - meet-in-the-middle on a σ-symmetric middle state;
  - seeding from the n = 23 and 25 solutions as templates.
- **Risk:** it could need hours of solver time, or a(24) could be 377. Proving 377 is a much larger task.

**6. Interest.** Winkler's €1000 puzzle; puzzle and OEIS readers, and Strehler, would care. It is a modest result: one
new term.

---

## Candidate 2 (weak): Han's shifted Hankel determinants of Stern's sequence

**1. Question.** Source: arXiv:2612.26228v3 (G.-N. Han, 21 Dec 2026), Conjectures 5.1 and 5.2.

- **Conjecture 5.1:** for Stern's diatomic s(n), det[s(i+j+1)]_{0≤i,j<n} ≠ 0 for every n ≠ 4.
- **Conjecture 5.2:** the same with shift 2^a: det[s(i+j+2^a)] = 0 iff n = 3·2^a + 1.
- **What is known:** the n ≡ 2, 3 (mod 4) cases fall to reduction mod 2. The remaining cases, n ≡ 0, 1 (mod 4), have
  irregular 2-adic valuation, and the paper's lifting method fails there.

**2. Check.** Only a proof settles it, and a finite check cannot. A counterexample would be a single n with
determinant 0, checked by exact integer arithmetic.

**3. Prior art.** Han checked a ≤ 4 and n ≤ 1000. Nothing else found.

**4. First experiment (run).** I computed the exact 2-adic valuation of the determinant for n ≤ 84, as the excess
v₂ − (n−2) over n − 2:

- for n ≡ 0, 1 (mod 4) the excess runs from 1 to 8, irregularly (for example n = 49 gives 7, n = 61 gives 8);
- n = 4 is the only zero.

This agrees with the paper and adds nothing new.

**5. Probability.** Settle: 3%. Advance at all: 10%. A proof needs a working mod-2^k lifting, which the author, an
expert in exactly this method, could not do.

**6. Interest.** Specialists in Hankel continued fractions.

---

## Dropped after a prior-art check (do not attack)

**A. Uniform average mixing on paths** (arXiv:2612.12347, Viren, Conjecture 1.5: P_{q−1} has uniform average mixing
iff there is no parity collision).

- **Claimed solved:** `jpbruneton/open_quantum_problems` issue #147 (B. Kuprel, 16–17 Dec 2026) claims both directions
  for all q in Lean 4 + Mathlib, with no sorry and standard axioms only.
  - The maintainer rated it "Claimed solved", but did not rebuild the Lean code.
  - Three other claimed proofs are listed there, and about ten trureturing issues cover sub-cases.
- **My experiment:** I first found an exact certificate supported on finite torsion points of the frequency torus
  (q = 9, uniform weights 1/6 and 1/12 on 3-torsion points). I then checked, with exact arithmetic, an
  "F_p-affine-random" construction for q = 9, 25, 27, 49, 81, 121 and 125 (`uam/pp.py`). That is very likely a
  re-derivation of the claimed work.

**B. The Thue–Morse 2-adic complexity half-law** (arXiv:2612.30385, Winterhof, Table 2 and Problem 5.4).

- **The survey's position:** it lists λ(T,N) ≥ N/5 as proved and the half-law λ = N/2 + o(N) as "conjectured".
- **This is already a consequence of known work:** Bugeaud–Yao (arXiv:2110.01855, Rev. Mat. Iberoam.) prove that
  Σ t_n p^n has irrationality exponent 2 for every prime p. For p = 2 that gives λ(T,N) ≥ N/2 − o(N), with the upper
  bound N/2 + O(1) as usual. The survey does not cite it.
- **Worth relaying to the author.** This is a literature finding, not new mathematics.
- **What stays open:** Problem 5.4's λ = N/2 + O(log N). It would need a 2-adic analogue of Badziahin–Zorin's
  quantitative bound, which is far beyond 3 hours.
- **My experiment (`tm/tm2adic.py`):** exact lattice minima for N ≤ 8192 give λ − N/2 ∈ [−7.1, 6.6], against
  [−7.2, 6.3] for random digits. The minima recur at N = 15·2^k.

**C. Glanced at and not pursued:**
- the induced-connected-sets conjecture of arXiv:2612.00029: it is a proof question, and the authors already checked
  n ≤ 12;
- the Lee–Yang covering conjecture of arXiv:2612.02542: a 183-page paper, where the first open cases need three-sheeted
  covers of graphs with cycle rank at least 5;
- 0-rotatable spiders with leg length 5 (arXiv:2611.29448): this needs a general construction, not a finite check;
- the unique-multiset-sum conjectures (arXiv:2612.19109): n = 8 and 9 are already verified (Sitjar), so a finite
  extension is not new.

## Lessons for this scouting task

- **Registries first.** Two of the three questions I tested hardest had already been worked on in GitHub registries
  within 1–3 weeks of posting. The GitHub issue search should be the first step, before any experiment.
- **Pick computational targets with an author-stated "smallest open case".** These, like A013927, survive best,
  because the obvious proof ideas tend to be collected quickly.
