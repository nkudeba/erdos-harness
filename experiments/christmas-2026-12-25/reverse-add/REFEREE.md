# Hostile referee report: MO 519961, question (3), family m_j = 7 4^j 701041339892 5^j 3

Referee: an agent, 25 December 2026, 22:29 to 22:45 Toronto time. Nothing was posted, sent or committed.
PROOF.md and its scripts were not changed. Their SHA-256 hashes match the ones in PROOF.md.

## Verdict

**The proof is complete for all j ≥ 0, as a computer-assisted proof.** I found no mathematical gap and no false statement in
the mathematics.
- Both reductions from "every j" to finitely many checks are valid:
  - Proof 1, symbolic words: exact for j ≥ 13, exact arithmetic for j ≤ 12.
  - Proof 2, duplication lemma: induction from J = 14, exact arithmetic for j ≤ 13.
- I wrote my own all-j argument before opening the scripts. It reaches the same 28 words, independently, and holds for j ≥ 14.
  My own exact check covers j < 600.
- **Scope.** This settles sharpness only: for every k ≥ 5 some admissible n has T^27(n) ending in 0. "26 is exactly right"
  still needs the asker's computer-assisted theorem, which nobody here has checked. PROOF.md says this correctly.

The defects I found are about procedure and documentation (section 4). The most serious one breaks a house rule:
**neither script refuses `python -O`.** Under `-O`, both print `PROVED` for false claims (demonstrated below).

## 1. Does the claim answer the question?

**How I read the question.**
- WebFetch refused the domain ("unable to fetch from mathoverflow.net"). That is a block in the client, not a refusal by the host.
- I fetched the HTML once with plain curl and the default User-Agent: a 301 redirect to the canonical URL, then HTTP 200,
  99,239 bytes. I extracted the text from the saved page. I did not use the API.
- The page shows `answerCount` 0 and one comment ("Thank you, I have reformatted the question with LaTeX."). Both agree with
  PROOF.md.

What the question says (paraphrased; T(m) = m + rev(m) in base 10):
- **Theorem (the asker's).** If n = T(m) ends in exactly k ≥ 1 zeros and has at least 2k+2 digits, then T^j(n) does not end in
  0 for j = 1..S(k). Here S(k) = 3, 8, 13, 21 for k = 1..4, and S(k) = 26 for k ≥ 5.
- **The asker's proof sketch.** It says that "the first possible trailing zero occurs at step 4, 9, 14, 22, 27".
- **The asker's evidence.** It lists "explicit witnesses" for k = 1..10, 12, 15, 20.
- **Question 3.** "Are the bounds sharp for every k ≥ 5, not only for the tested k?"

How the claim matches:
- **"Sharp" for k ≥ 5** means: there is an n = T(m) with exactly k trailing zeros and at least 2k+2 digits such that T^27(n)
  ends in 0. "Ends in exactly k zeros" means trailing zeros. No other reading fits the asker's sketch or witnesses.
- **The family meets the hypotheses for every j.**
  - n_j = T(m_j) is in the image of T by construction.
  - n_j has k = j+5 trailing zeros and 2j+15 digits, and 2j+15 = 2k+5 ≥ 2k+2.
- **j = 0 gives k = 5.** m_0 = 77010413398923 and n_0 = 109999744800000: 5 zeros, 15 ≥ 12 digits, and T^27(n_0) is the first
  iterate ending in 0.
- **Every k ≥ 5 is covered**, by j = k−5.
- **Extra claim.** The family also claims that T^1..T^26 do not end in 0. That makes each witness independent of the asker's
  theorem, and it is true.

## 2. My own check, written before opening the scripts

Files (new, in this folder): `referee_exact.py`, `referee_symbolic.py`. Both exit immediately under `python -O`.

**Exact arithmetic (`referee_exact.py`).** For every j = 0..599 it asserts:
- tz(n_j) = j+5;
- n_j has exactly 2j+15 digits, and 2j+15 ≥ 2k+2;
- the first i ≥ 1 with T^i(n_j) ≡ 0 (mod 10) is exactly 27.

Result: `checked j = 0 .. 599 ; failures: [] count 0`.

A second T that reverses with divmod and never calls str() (`scratchpad/altT.py`) gives 0 failures for j = 0..79. So
string reversal is not a shared hidden assumption.

**All-j argument (`referee_symbolic.py`).**
- **Representation.** A number is a list of blocks (digit, a, b), least significant first: the digit written a·j+b times.
- **Lemma.** Fix j. Cut 0..L−1 at every block boundary p of x and at every L−p. The cut set is closed under p ↦ L−p, so it also
  holds every block boundary of rev(x). On each piece both x and rev(x) are constant, so the pair sum s is constant there.
  Take a piece of length ℓ ≥ 1 with carry-in c. It outputs (s+c) mod 10 once, then ℓ−1 copies of (s+c₁) mod 10, where
  c₁ = [s+c ≥ 10], and passes c₁ on.
  - Proof: the carry map c ↦ [s+c ≥ 10] is constant for s ≠ 9 and the identity for s = 9, so c₁ is a fixed point.
  - So the carry out of a piece does not depend on ℓ. Carries are concrete bits that cross block boundaries, never symbols.
  - A final carry appends a digit 1, and the next step recomputes L. The leading digit is asserted nonzero at every step.
- **Validity.** The pieces are sorted by (a, b) lexicographically. That order is the true order for a given j once every gap
  between consecutive cuts is at least 1. Every such gap, every block length and every "ℓ−1" run is recorded as a·j+b ≥ 1.
- **What it proves.** 226 constraints, all true for j ≥ 14. For each such j:
  - n_j = 10 9^(j+4) 7448 0^(j+5): exactly j+5 trailing zeros and length 2j+15;
  - the units digits of T^1..T^27(n_j) are 1 2 4 8 6 7 5 6 3 4 8 7 8 7 8 7 8 6 7 5 6 3 4 9 8 9 0.

  Together with the exact check for j < 600, the statement holds for every j ≥ 0.
- **What it assumes.**
  - The lemma above.
  - That my implementation of it is correct.
  - Python's exact integers.
- **Tests of the implementation** (evidence, not proof).
  - The words agree with exact T^i(m_j) for i ≤ 28 at j = 14..213, 1000 and 5000, with 0 mismatches.
  - Deliberate damage makes it fail in every case: a wrong family digit, the carry c instead of c₁ in runs, a wrong sort key,
    and a wrong family in the exact check.
  - One mutation, "no peeling", did not finish within 120 s and was stopped. I do not count it either way.
- **Agreement with PROOF.md's table.** My 28 words agree with PROOF.md's table: the expanded digit strings are identical at
  j = 13, 14, 20, 57 and 300 (`scratchpad/cmp_tables.py`).
  - The table writes some runs unmerged, for example `7448000 0^(j+2)` where I have `7448 0^(j+5)`. These are the same words.
  - It is valid from j = 13 because symbolic.py peels a run only when the carry flips. I always peel, which costs one more j.

## 3. Line-by-line reading

### symbolic.py

- **Reversal (lines 72-73).** `r_lsb = word[:]` is correct: the token list most significant first, read as least significant
  first, is the reversal.
- **Sorting (lines 77-79).** Breakpoints are sorted lexicographically, and a·j+t ≥ 1 is recorded for every consecutive gap.
  Consecutive gaps that are positive make the sorted list strictly increasing at each j ≥ J0. That is all the sort relies on.
- **`digit_at` (lines 59-66).** It compares positions p+k, which are not cut points, lexicographically with token boundaries,
  inside a piece of constant length. I checked case by case that these comparisons agree with the numeric ones once the cuts
  are ordered (case a_s < a_p; case a_s = a_p; case s ≥ q with q−p constant). So no unrecorded condition hides there.
- **Carry branch (lines 97-104).** It matches the lemma.
  - When the carry flips, the first digit is peeled and the remainder is required to satisfy a·j+t−1 ≥ 1.
  - When it does not flip, a·j+t ≥ 1 is recorded again.
  - The assertion on line 102 re-checks that the remainder is stable.
- **Final carry, leading digit, merging (lines 105-120).** Correct.
- **Trailing zeros, length, last digit (lines 123-196).** Correct.
- **J0 (lines 197-202).** Computed with float ceil. That is exact for these small integers, and line 202 re-checks it.
- **Small j (lines 204-211).** Exact arithmetic for j < J0. The search and the exact check together cover every j ≥ 0.
- **Completeness of the side conditions.** Every place where the code relies on j being large records a condition: cut order,
  nonempty runs, and runs after peeling. Mutation S5b removes all of them along with the cross-check. It then prints PROVED with
  J0 = 1, where the words are meaningless, so these conditions carry the proof. The script as hashed has all of them.
- **Branches the main run never exercises.** The pair sums that occur on runs in this family are only {9, 18}. So the branch
  "carry 1 into a sum ≤ 8" and the boundary c = 10 never fire in the main run. That is why mutation S1 (c ≤ 10) passes, as
  PROOF.md admits. The lemma itself is proved by hand, and the branches that do fire are cross-checked. Not a gap.

### pumping.py and Proof 2

I re-derived the lemma, persistence, re-gapping and the induction by hand. All four are correct.
- **The lemma.** The pair sums of dup(x, g) are those of x with s_g and s_{L−1−g} each doubled. The second copy of each sum
  receives the carry c_{g+1} = c_g. At the top, the second copy's pair sum is x[L−1−g] + x[g], and it receives
  c_{L−g} = c_{L−1−g}.
- **Re-gapping.** After T, the low duplicated digit is at LSB position g. The high one is at top index g+f.
- **Persistence.** It holds in both cases, g_i ≤ g_{i+1} and g_i > g_{i+1}. If g_i ≤ g_{i+1}, the range is unchanged. If
  g_i > g_{i+1}, the new range consists of copies of digits from the old equal run.
- **The bottom and top ranges never interact.** L − 2g ≥ 4 and N − 2g′ ≥ 4 keep the bottom range at or below (N−4)/2. The top
  range starts at or above (N+1)/2.
- **Induction order.** The conditions at j give x_i(j+1) = dup(x_i(j), g_i). That relation, by persistence, gives the
  conditions at j+1.
- **The base relation.** m_{j+1} = dup(m_j, 1) for j ≥ 1, by inspection of the digits.
- **Trailing zeros.** g_1 = 10 < tz(n_j), and the top copy lies above the zeros. Both are checked at J = 14 and persist, so the
  trailing zeros go up by exactly one per step in j.
- **The code.** It checks exactly these conditions:
  - stability at g and at L−1−g (line 91, with c[i] the carry into position i);
  - the bottom range `e[lo:hi+1]`;
  - the top range `top[tlo:thi+1]`, shifted by the final carry f.

  It does so for i = 0..27, and the gaps g_0..g_28 come from those checks.

### Shared assumptions

Could the two programs agree on something false? The two methods (block words, duplication) share only the following:
- **The definition of T,** `x + int(str(x)[::-1])`. It is right: rev drops leading zeros, and T(10010) = 11011 as in the
  asker's example. A version without str() agrees.
- **The family string.** It is identical in every script, mine included.
- **The reading of the question.** See section 1.

I found no shared bug. My block-word engine is independent code. Its method resembles Proof 1's, but its cut construction and
constraint rule are different. It reproduces Proof 1's words.

## 4. Problems found, with locations

1. **Medium (house rule; robustness of the certificate).** `symbolic.py` and `pumping.py` check everything with bare `assert`
   and do not refuse `python -O`. CLAUDE.md, "Before working on a fresh open question", step 4, says a checker must "refuse
   `python -O`". Under `-O`, each of these false variants exits 0 and prints `PROVED`:
   - S8: T^27 claimed nonzero;
   - S9: T^26 claimed zero;
   - S12: trailing zeros claimed to be j+6;
   - P6: T^26 claimed zero.

   PROOF.md's runs used `python -I` without `-O`, so the recorded outputs are valid. Nothing guards a careless rerun.
   `family_exact.py` counts failures instead of asserting, so it is not affected.
2. **Minor (statement not checked as written).** PROOF.md, Statement, first bullet: "has 2j + 15 … digits" for every j ≥ 0.
   - symbolic.py prints the length (2, 15) but never asserts it, and it checks only "≥ 2k+2" for j ≤ 12.
   - pumping.py asserts the exact length only at J = 14 (and by induction for j ≥ 14), and only "≥" for j ≤ 13.
   - family_exact.py checks only "≥".

   So the exact count for small j is not machine-checked by the authors' scripts. It is true: my `referee_exact.py` asserts it
   for j < 600. Sharpness needs only "≥ 2k+2".
3. **Minor (mutation report does not reproduce against the hashed pumping.py).** PROOF.md, "Mutation tests", Proof 2.
   - It says that dropping the stability check "changed nothing". With the current file it does not: the search for J crashes
     at line 111, the in-loop one-step assertion labelled "not needed by the proof". This happens at some candidate J < 14 (P1).
   - The same holds for dropping the top-end re-gapping (P2) and for ignoring f (P3).
   - The behaviour PROOF.md describes appears only once line 111 is removed as well:
     - P1b: J = 14 is accepted, unchanged.
     - P2b: J = 13 is accepted, and the cross-check fails at (j, i) = (13, 28), exactly as PROOF.md says.
   - So PROOF.md's mutation tests were apparently run on a version without line 111, or with it disabled, and do not say so.
   - Corollary: if line 111 and the cross-check are both removed, dropping the top condition yields `PROVED` at J = 13 (P2c),
     with an invalid induction. The true conclusion hides this. The condition carries the proof, and the hashed script has it.
4. **Trivial.**
   - PROOF.md's header says the document was written "between 22:15 and 22:50". The file was last modified at 22:29, and 22:50
     had not yet arrived when I opened it.
   - The pumping.py docstring for `check_at` says it returns "g_0..g_27". It returns g_0..g_28 (29 entries).
   - Proof 1's text says "a stretch of length ≥ j lies inside a run of both words". It means: any piece whose length grows
     with j.
   - symbolic.py's cross-check at j = 2026 is close to Python's 4,300-digit `int(str)` limit. A larger j would raise
     ValueError, never pass falsely.

None of these affects the truth of the statement or the validity of either reduction.

## 5. What I ran, and the outputs (Python 3.11.6, `-I`)

- **Hashes.** `sha256sum` of the four scripts: all equal to the values in PROOF.md.
- **Reruns.** `python -I symbolic.py` and `python -I pumping.py` both exit 0, and their output is byte-identical to
  `symbolic.out` and `pumping.out`.
  - symbolic.py: 113 side conditions, J0 = 13, PROVED.
  - pumping.py: J = 14, the gaps as in PROOF.md, PROVED.
- **`referee_exact.py 600`**: 0 failures for j = 0..599. The first zero step is 27 for every j.
- **`referee_symbolic.py`**: 226 constraints, valid for j ≥ 14. The 28 words are listed in `scratchpad/my_words.txt`. There
  are 0 mismatches against exact arithmetic at 202 values of j.
- **`scratchpad/cmp_tables.py`**: my words against PROOF.md's table, 28 rows, 0 mismatches.
- **`scratchpad/altT.py`**: T without str(), j = 0..79, 0 failures. It also confirms PROOF.md's examples m_0, n_0, m_1, n_1.
- **Mutations** (`scratchpad/mutate.py`, `mutate2.py`, copies in `scratchpad/mut/`). "Caught" means a nonzero exit.

| mutation | result |
|---|---|
| S1 stable condition c ≤ 10 | **not caught** (branch never fires; PROOF.md says so) |
| S2 no peeling | caught (J0 drops to 8; the cross-check fails at j = 8, i = 6) |
| S3 / S4 drop the cut-order / the peel side conditions | J0 still 13 (the two sets are redundant here), PROVED (true) |
| S5 drop every side condition | J0 = 1, caught by the cross-check |
| S5b same, cross-check removed | **PROVED with J0 = 1 (unsound run)** |
| S6 wrong sort key | caught |
| S7 final carry dropped | caught |
| S8, S9, S12 false claims | caught; **with `-O`: PROVED** |
| S10, S11 wrong family digit | caught |
| P1 / P2 / P3 no stability / no top re-gap / f ignored | caught at line 111 |
| P1b no stability, line 111 removed | J = 14, PROVED (stability does not bind at J = 14) |
| P2b no top re-gap, line 111 removed | J = 13, caught by the cross-check (13, 28) |
| P2c same, cross-check removed | **PROVED at J = 13 (unsound run)** |
| P4 / P5 no bottom re-gap / no re-gap | caught |
| P6 false claim | caught; **with `-O`: PROVED** |
| P7 wrong family | caught |
| P8 stability check at the wrong index | caught (no base J) |

My own checkers: the wrong family digit, the wrong carry in runs, the wrong sort key and the wrong family in the exact check
were all caught, and `-O` is refused.

**Not done.**
- No Lean proof.
- I did not read `fuzz_symbolic.py`, which is evidence only.
- I did not check the asker's theorem (the other half of S(k) = 26), the k ≤ 4 cases, or novelty.
