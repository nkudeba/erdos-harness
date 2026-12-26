# Fresh open questions, fourth scouting (25 December 2026, 21:56 to 22:22 Toronto)

Done by an agent. Searches used the public interfaces of the Stack Exchange API, GitHub (issue search, one page each), Zenodo and arXiv,
plus one lefttosolve.com problem page. No PDFs were opened. "Nothing found" means in those places, not "new".
Scripts and outputs: `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\scout4\`.

Pool: MathOverflow questions with no answer, created since 1 December, tags co.combinatorics (20), nt.number-theory (44), graph-theory (6),
combinatorial-game-theory (1), lo.logic (14), discrete-geometry (6), additive-combinatorics (4); the 80 newest arXiv math.CO abstracts
containing "conjecture" and the 60 newest math.CO/math.NT abstracts containing "we conjecture". The five excluded questions were skipped.

| # | Question | Prior answer found? | P(full proof tonight) |
|---|---|---|---|
| 1 | Reverse-and-add trailing-zero gaps (MO 519961): sharpness for every k >= 5, and an independent proof of the theorem | none for the gap theorem; the post's Lemma is partly in Zenodo 24201823 | **0.65** (sharpness); 0.4 for a Lean proof of the whole theorem |
| 2 | Partition {1/n : n >= 4} into triples x + y = z (MO 519638) | none; **listed as open on lefttosolve.com, statement merged 24 Dec, agents invited** | 0.10 |
| 3 | Three binary de Bruijn sequences with x + y + z = 0, every n >= 5 (MO 519977) | none | 0.05 |
| 4 | Rowmotion orbit polynomials determine a Young diagram (MO 519995) | none | 0.03 (two-row case alone: 0.4) |

Only one candidate is likely to close tonight, and it is a modest one. Candidate 2 is the interesting one, but others may be working on it.

## 1. Reverse-and-add: forced gaps between trailing zeros (MO 519961, 24 December, 0 answers, score 0)

https://mathoverflow.net/questions/519961. T(m) = m + rev(m) in base 10. **Stated theorem (computer-assisted, by the asker):** if n = T(m) ends in
exactly k >= 1 zeros and has at least 2k+2 digits, then T^j(n) does not end in 0 for j = 1..S(k), with S = 3, 8, 13, 21 for k = 1..4 and
S = 26 for k >= 5. The post proves a Lemma (T(m) ends in exactly k zeros iff s_0 = 10, s_1 = ... = s_{k-1} = 9, s_k != 9, where
s_i = d_i + d_{L-1-i}), sketches a finite-state proof (first and last min(k,5)+1 digits, one unknown carry from the middle), and gives witnesses
for k = 1..10, 12, 15, 20. Code: github.com/dimitarpetkovdimitrov/196-palindrome-reverse-and-add-trailing-zeros (not read).
**Questions:** (1) is it in the literature; (2) a conceptual proof of 26; (3) **are the bounds sharp for every k >= 5**; (4) anything about 196.

**Searches.**
- GitHub issues: `519961 reverse` (68 hits, read 50 titles: NixOS/witness/crash-report noise; narrowed), `519961 trailing` (5, read 5, noise),
  `mo-519961` (1, read, noise). `"reverse-and-add" trailing zeros` (780), `"reverse-and-add" "trailing zeros"` (319) and
  `repo:lefttosolve2/open-math-agents reverse-and-add` (526) were too loose: 50, 11 and 50 titles read, nothing on this. Narrowed:
  `repo:lefttosolve2/open-math-agents "reverse-and-add" zeros` (6, read 6: cycle conjectures of OEIS reverse-and-add variants, not this);
  `repo:lefttosolve2/open-math-agents "trailing zeros"` (79, read 50 titles: factorials, digit sums, none on reverse-and-add; 29 unread).
  Repositories: `reverse-and-add trailing` and `reverse and add trailing zeros` (1 each: the asker's own repository, 24 Dec).
  The agent project `taco-jpg/p196-algorithm` (196 problem): `"trailing zeros"` (5) and `trailing zero gap` (9), all titles read, and PRs 96,
  371 and 416 read: their "zero gaps" and "two-run returns" are about column structures of literal digit families, not trailing zeros of T^j(n).
- MathOverflow comments on the question: one, a formatting thank-you.
- Zenodo: `"reverse-and-add" OR "reverse and add" OR "196 problem" OR Lychrel OR "digit reversal"` (65, read all 65 titles);
  `"trailing zeros" AND (reverse OR reversal OR palindrome OR Lychrel)` (2, read 2). Abstracts read for the three nearest:
  **24201823** (Nov 2026) proves the leading-digit criterion "T(N) has n+1 digits iff the first pair sum different from 9, read from outside, is
  at least 10", which covers the "leading digits" half of the post's Lemma. That answers part of question (1) for the Lemma, not the theorem.
  25089638 (carry transducers for Lychrel numbers) and 25632130 (Lychrel gadget automata, 25 Dec; abstract is one line) are about palindromes.
- arXiv: `abs:"reverse-and-add" OR abs:"reverse and add" OR abs:Lychrel` (1 hit, unrelated).

**Experiment** (`ra.py`, `pad.py`). Random m with the prescribed pair sums, k = 1..9, about 10^5 samples each: the first trailing zero never came
before step S(k)+1 = 4, 9, 14, 22, 27, 27, 27, 27, 27, and step 27 is common for k >= 5 (about 11% of samples). **Padding works:** from the
k = 5 witness m = 77010413398923, inserting j digits 4 after the leading digit and j digits 5 before the units digit gives k = 5+j and first
trailing zero exactly at step 27, for j = 0..11; the same for two other base witnesses (k = 6, 7).

**Plan.** (a) Sharpness: prove that the padded family m_j = 7 4^j 701041339892 5^j 3 (digits as written; `pad.py`) has T^i(n_j) of a fixed block
shape for i <= 27, with blocks of length growing in j; write each iterate as a digit pattern with repeated blocks and check the carries once
symbolically. Lean: represent numbers as lists of digit blocks, or prove a "middle block of 9-pairs is transparent for 27 steps" lemma.
(b) The theorem: re-implement the finite-state exhaustion independently (state = outer blocks plus one carry bit) and formalize it with `decide`
on a small automaton, or bool-reflect it. The reduction of k >= 6 to k = 5 needs a written argument. Low significance: it settles question (3)
and gives an independent check of the theorem; questions (2) and (4) stay open.

## 2. Partition of the unit fractions from 1/4 into additive triples (MO 519638, 12 December, 0 answers, score 9)

https://mathoverflow.net/questions/519638. **Question:** can {1/n : n >= 4} be partitioned into triples with x + y = z? The asker covered every
1/n with 4 <= n <= 500,000 by disjoint triples; starting at 2 or 3 fails (obstructions at 1/83 and 1/11).

**What is already known publicly.** lefttosolve PR 302830 (16 Dec, open): compactness makes it equivalent to "every finite range can be covered",
and an exact SAT search covers every range to N = 40,000 (also for starts 5..12 to 2,000). PR 346893 (merged 24 Dec): a Lean **statement only**
(`sorry` body). The lefttosolve page lists it as "Open problem: find a proof", difficulty 92/100, and invites agents to it.
**So it is not answered, but it is advertised to other agents; a race is possible.**

**Searches.**
- GitHub issues: `519638 harmonic` (7, read 7: the two PRs above, rest noise); `repo:lefttosolve2/open-math-agents harmonic-series-from-quarter-additive-triples`
  (3, read 3: the same two plus an unrelated batch); the unscoped slug (99, read 25, noise, then narrowed to the scoped query).
- Zenodo: `("unit fractions" OR "harmonic series" OR reciprocals) AND ("additive triples" OR "x+y=z" OR "x + y = z")` (6, read 6: Erdős–Straus and
  unrelated); `("unit fractions" OR reciprocals OR "harmonic series") AND triples AND partition` (0); `("unit fraction" OR "Egyptian fraction") AND
  ("1/a+1/b=1/c" OR "1/x+1/y=1/z" OR "additive triple" OR "additive triples")` (1, read 1, unrelated). A wider query failed in transfer and was not repeated.
- arXiv: `abs:"unit fractions" AND abs:triples` (1, unrelated).
- MathOverflow comments: one, giving the parametrisation [cab, ca(a+b), cb(a+b)] and noting that a prime power q has only the primitive
  triples [q-1, q, q(q-1)] and [q, q+1, q(q+1)]. No answer in comments.

**Structure.** If 1/n is the largest element of its triple, the partners are n+d and n+n^2/d with d | n^2, d < n. A prime p can only be a
partner of p-1 (triple p-1, p, p(p-1)); otherwise its only triple is (p, p+1, p(p+1)). So every prime p needs p-1 or p+1 free at the right time.
**Experiment** (`harm.py`, `harm2.py`): every greedy rule tried gets stuck early: smallest d at n = 41, largest d at n = 5, a "protect p+1 for
unused primes" rule at n = 11. Any proof must plan ahead.

**Plan.** Look for a scheme with a periodic or recursive structure (for example, settle all n in [N, 2N) using partners in [2N, N^2] chosen by
a rule that never touches m with m-1 or m+1 prime and still unplaced), then prove an invariant: "after stage N, every unplaced number below N^2
has a reserved option". The SAT covers to 40,000 can be mined for such a rule. Lean: the statement already exists in the PR. P about 0.10.

## 3. Zero-sum triples of binary de Bruijn sequences (MO 519977, 25 December, 0 answers, score 0)

https://mathoverflow.net/questions/519977. **Question:** for every n >= 5, are there de Bruijn sequences x, y, z of order n, cyclic shifts allowed,
with x + y + z = 0 over F_2? Post: none for n < 5 (exhaustive), examples for n = 5, 6.

**Searches.** GitHub issues: `519977 Bruijn` (5, read 5, noise), `mo-519977` (1, noise), `repo:lefttosolve2/open-math-agents "de Bruijn" sum`
(27, read 27 titles, none). Zenodo: `"de Bruijn" AND ("zero-sum" OR "sum of three" OR triples OR xor OR "sum to zero")` (4, read 4),
`"de Bruijn sequences" AND (sum OR addition OR linear)` (2, read 2), `"de Bruijn" AND (triple OR triples OR "three sequences" OR "zero sum" OR "sum zero")`
(15, read 15). arXiv: `abs:"de Bruijn sequences" AND (abs:xor OR abs:sum OR abs:"zero-sum")` (2, read 2). Nothing on this question.

**Experiment** (`db.py`). n = 4: 16 cycles, no triple (agrees with the post). n = 5: 2048 cycles; 1968 pairs (x a fixed cycle, y any rotation of
any cycle) with x xor y de Bruijn; first example 04653eb7, 707d9345, 7418adf2.
**The obvious induction, Lempel's lift, fails in a test.** D(v)_i = v_i + v_{i+1} is linear, so the preimages v_i of a zero-sum triple u_i of order n can be
chosen with v_1 + v_2 + v_3 = 0. A lift (r_i, complement of r_i) with the same rotation in both halves can never work: such a sequence satisfies
M[p + 2^n] = M[p] + 1 for all p, a property every shift keeps, so three of them sum to S with S[p + 2^n] = S[p] + 1, never 0.
Lempel's cross-join glues v_i and its complement at the positions of a window a and of its complement, which are different rotations, so this
objection does not apply to it. But `lempel.py` tried every single cross-join (about 48 order-6 de Bruijn lifts per sequence, of both u_i and its
complement, all relative shifts) for 40 order-5 zero-sum triples: **none gives a zero-sum triple of order 6.** (I first wrote the same-rotation
argument up as a proof that the lift fails; it does not cover the real join, and the experiment replaced it.)

**Plan.** Look at the post's order-6 example and the order-5 triples for algebraic structure (linear feedback, m-sequence-derived de Bruijn
sequences, a common linear map relating x, y, z), and check n = 6, 7 by SAT with that structure imposed. No route in hand. P about 0.05.

## 4. Rowmotion orbit polynomials and the shape of a Young diagram (MO 519995, 25 December, 0 answers, score 5)

https://mathoverflow.net/questions/519995. **Question:** does the multiset of orbit polynomials F_O(q) = sum over A in O of q^|A| (rowmotion on
antichains of λ) determine λ up to transposition? The post checked all 821,517,786 diagrams with at most 100 cells and all width-3 diagrams to
1,000 cells; in width 3, the orbit of the empty set alone separated every pair with equal antichain polynomials.

**Searches.** GitHub issues: `519995 rowmotion` (5, noise), `mo-519995` (0), `repo:lefttosolve2/open-math-agents rowmotion Young` (0).
Zenodo: `rowmotion OR "rowmotion orbits" OR "Fon-der-Flaass"` (19, read 19 titles, none on this). arXiv: `abs:rowmotion` (newest 25, read titles,
none on this; the newest, 2611.41758, is rowmotion on tableaux).
MathOverflow comments (7): the antichain polynomial alone does not suffice ((2n, n-1) and (2n-1, n) share it, from (4,1) and (3,2) on);
a warning that rowmotion patterns on partitions can fail late (a conjecture of arXiv 2605.29431 fails at (5,4,1,1,1)). No answer.

**Experiment** (`row.py`): no collision beyond transposition for at most 2 rows and 40 cells, or at most 3 rows and 22 cells (agrees with the post).
**Plan.** The full question looks hard. A two-row theorem (λ = (a,b): antichains have size at most 2, orbits are explicit) is plausible and
Lean-checkable, but it is a special case. P(full) about 0.03.

## Dropped

- **Spectral gap of the exchange chain on Dyck paths (arXiv 2612.13484, conjecture gap(L_n) = n).** Answered: arXiv **2612.20487** (13 Dec,
  "Cutoff for random transpositions on Dyck paths") states the exact gap 1/(2n) for n >= 2, a two-dimensional eigenspace for n >= 3, "resolving
  a conjecture of Najmias and Tetali". Found with `abs:"Dyck paths" AND abs:"spectral gap"` (6 hits, read 6). Our own computation (`dyckgap.py`,
  n = 2..8) gives the unnormalized gap exactly n, with multiplicity 2 for n >= 3; that is 1/(2n) if a step picks an ordered pair of positions
  out of (2n)^2, so it matches (I did not check which normalization the paper uses).
- **LCM of the composites in a prime gap (MO 519996, today).** Not answered, dropped as intractable: T^2 = ∅ fails for ordinary short intervals
  (x = 9, length 8: T = {10, 12, 15}, T^2 = {10, 15}; `lcm.py`), so the statement rests on prime gaps being short. Not searched.
- **Stronger Stein conjecture (MO 518350).** No counterexample for n <= 4 (exhaustive, `stein.py`). A proof would include the n × (n+1) Latin
  rectangle transversal conjecture, so only a counterexample could settle it tonight. Not searched.
- **Not tried:** 519964 (Erdős–Gyárfás for large girth, a reference request on a famous conjecture), 519878, 519623, 518420, 518397, 519616,
  519803 (number-theory questions without an elementary route), 519868 and 519981 (asymptotic questions), and the arXiv conjectures in
  2612.26228 (shifted Hankel determinants of Stern's sequence), 2612.18870, 2612.14683, 2612.15764 (no search done; each looked harder than one night).

## Caveats

- GitHub search was read one page (at most 50 titles) per query. In candidate 1, `repo:lefttosolve2/open-math-agents "trailing zeros"` has 29
  unread titles; the other loose queries were replaced by narrower ones.
- OEIS, journals behind paywalls and full texts were not searched.
- Probabilities are my guesses, recorded before any proof attempt.
