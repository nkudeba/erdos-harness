# MO 519961, question (3): the bound 26 is sharp for every k ≥ 5

Written by an agent on 25 December 2026, between 22:15 and about 22:30 Toronto time; corrected after the referee's report (`REFEREE.md`) at 22:45. Nothing has been posted or sent.

**Status.** There is a complete proof of the statement below. It is computer-checked, in two independent ways:
- `symbolic.py`: a symbolic computation on digit words with runs.
- `pumping.py`: a duplication lemma plus exact arithmetic at one value of j.

Neither check is a Lean proof, and nobody outside this session has refereed either one. The statement settles question (3)
only. Questions (1), (2) and (4) are untouched. The asker's theorem, that 26 steps without a trailing zero are always forced,
is **not** re-proved here.

## Statement

Let T(x) = x + reverse(x) in base 10. For j ≥ 0, let

    m_j = 7 4^j 701041339892 5^j 3      (digits, most significant first; a^j means the digit a written j times)

and n_j = T(m_j). Then for every j ≥ 0:
- n_j ends in exactly k = j + 5 zeros and has 2j + 15 = 2k + 5 ≥ 2k + 2 digits;
- T^i(n_j) does not end in 0 for i = 1, ..., 26;
- T^27(n_j) ends in 0.

**Corollary (question 3).** For every k ≥ 5 the asker's bound S(k) = 26 cannot be raised: the number n_{k-5} meets the
hypotheses with exactly k trailing zeros, and T^27 of it ends in 0. This part does not depend on the asker's theorem.
Together with that theorem (computer-assisted, not reviewed, not re-checked here), 26 is exactly the right value for all k ≥ 5.

Examples: m_0 = 77010413398923 and n_0 = 109999744800000 (k = 5). m_1 = 7470104133989253 and n_1 = 10999997448000000 (k = 6).

## Prior art, checked before the proof (22:17 to 22:22 Toronto)

Searches used topic words or the question number only.
- **MathOverflow 519961**, through the Stack Exchange API: 0 answers and score 0. Its one comment is the asker's own ("I have
  reformatted the question with LaTeX"). The last edit is the reformatting.
- **The asker's repository**, github.com/dimitarpetkovdimitrov/196-palindrome-reverse-and-add-trailing-zeros. The web pages of
  the file list, the README and PROOF.md were read; nothing was cloned or downloaded.
  - Files: LICENSE, PROOF.md, README.md, verify_Sk_v2.py, verify_invariant.py, verify_theorem.c, witnesses.txt.
  - The README lists among "What is not proven": "Sharpness for every k >= 5 (checked only for the listed k)."
  - PROOF.md says sharpness is shown "for k = 1..10, 12, 15, 20 (`witnesses.txt`), not for every k >= 5".
  - Neither file describes a padding family or any infinite family of witnesses.
- **GitHub repositories:**
  - `519961` gave 1 hit, nicholasrowemd206041361/51996132: a different number, no description, 4 KB, created March 2026.
    Unrelated.
  - `reverse add trailing zeros` gave 1 hit, the asker's repository.
- **GitHub issues:**
  - `519961 mathoverflow` and `519961 reverse zeros` gave 5 hits each, all pull requests numbered 519961 in unrelated
    repositories (NixOS, docker, witness bots).
  - `trailing zeros reverse in:title` gave 4 hits, all unrelated software.
  - Phrase searches for "trailing zeros" with "reverse-and-add" or "reverse and add" were not taken as phrases (319 hits of
    noise). They were narrowed to the in:title search above, not read in full.
- The scout's earlier Zenodo and arXiv searches are in `../FRESH-4.md`, section 1. They found nothing on the gap theorem.

So nothing found in those places answers question (3). That is not a claim that the result is new.

## Proof 1: symbolic words (`symbolic.py`)

**Words.** A word is a list of tokens: a single digit, or a run `d^(a·j+t)`, the digit d written a·j + t times. Positions and
lengths are linear forms a·j + t. m_j is the word `7 4^(j) 701041339892 5^(j) 3`.

**One step of T on a word.** Let x have length L. The digit of x + reverse(x) at position i (counted from the units digit) comes
from the pair sum s_i = x_i + x_{L-1-i} and the incoming carry.
1. **Line up the tokens.** Reversing a word reverses its token list. Every token boundary of x and of reverse(x) is a linear form.
   Sort all of them. For large j the order of two forms a·j + t is decided by (a, t) lexicographically. Each pair of consecutive
   boundaries q > p adds the side condition (q − p)(j) ≥ 1.
2. **Read the pair sums.** Between consecutive boundaries, both words are constant: a stretch of length ≥ j lies inside a run of
   both words, because single digits have length 1. So the pair sums form a word too: single sums, and runs of one sum c.
3. **Propagate the carries.** Carry lemma: in a stretch whose pair sums all equal c (0 ≤ c ≤ 18), with incoming carry e, every
   position passes on the same carry e, and outputs the digit (c + e) mod 10, when e = 0 and c ≤ 9, or when e = 1 and c ≥ 9.
   Otherwise the first position outputs (c + e) mod 10 and flips the carry, and the rest of the stretch is in the first case.
   That costs one digit of the run, which adds the side condition "run length − 1 ≥ 1".
4. **Final carry.** A final carry of 1 adds a leading digit 1.
5. **Tidy up.** Neighbouring tokens with the same digit merge.

The program applies this 28 times to m_j. It reads off the trailing zeros and length of n_j as linear forms, and the units digit
of every T^i(n_j). It collects every side condition, 113 of them, each of the form a·j + t ≥ 1 with a > 0. All of them hold for
every j ≥ J0 = 13. For 0 ≤ j ≤ 12 the statement is checked by exact integer arithmetic.

The words it derives, valid for every j ≥ 13 (output of `python -I symbolic.py`, also in `symbolic.out`):

    n_j = T(m_j) = 10 9^(j+4) 7448000 0^(j+2)          trailing zeros j+5, digits 2j+15
    T^1 (n_j)  11 0^(j+3) 8192799 9^(j+1) 01
    T^2 (n_j)  22 0^(j+3) 548459 9^(j+2) 12
    T^3 (n_j)  44 0^(j+4) 9690 9^(j+3) 34
    T^4 (n_j)  87 9^(j+3) 19380 9^(j+3) 78
    T^5 (n_j)  175 9^(j+2) 827772 9^(j+3) 56
    T^6 (n_j)  835 9^(j+2) 105501 9^(j+2) 527
    T^7 (n_j)  1561 9^(j+1) 8211003 9^(j+2) 065
    T^8 (n_j)  7171 9^(j+1) 1212132 9^(j+1) 0716
    T^9 (n_j)  13342 9^(j) 83524254 9^(j) 82433
    T^10(n_j)  46771 9^(j) 28766793 9^(j) 06764
    T^11(n_j)  93532 9^(j-1) 868533576 9^(j-1) 824528
    T^12(n_j)  1760758 9^(j-2) 8360671638 9^(j-2) 748067
    T^13(n_j)  9369238 9^(j-3) 81978278028 9^(j-3) 8318738
    T^14(n_j)  17747377 9^(j-3) 64065565947 9^(j-3) 6648377
    T^15(n_j)  95132047 9^(j-4) 713631126417 9^(j-4) 74023148
    T^16(n_j)  179264095 9^(j-4) 428252262735 9^(j-4) 48046307
    T^17(n_j)  882904945 9^(j-5) 4800874790985 9^(j-5) 538509278
    T^18(n_j)  1755810781 9^(j-5) 0691849571070 9^(j-5) 087918566
    T^19(n_j)  8414008591 9^(j-7) 897709444390680 9^(j-6) 0958104137
    T^20(n_j)  15728027182 9^(j-7) 8063187888814608 9^(j-8) 82916108285
    T^21(n_j)  74008189111 9^(j-8) 78705076766950698 9^(j-8) 11088191036
    T^22(n_j)  137027377123 9^(j-8) 68311043534001486 9^(j-9) 822286371083
    T^23(n_j)  517201059352 9^(j-9) 652411478874115356 9^(j-9) 144060091814
    T^24(n_j)  935391119794 9^(j-9) 305922957748229613 9^(j-10) 8398010194529
    T^25(n_j)  18608821306888 9^(j-11) 8622845805507459117 9^(j-10) 7895921388068
    T^26(n_j)  104697134266768 9^(j-11) 5742392860592941386 9^(j-11) 86756234268749
    T^27(n_j)  1052559566924458 9^(j-12) 64057322367422266146 9^(j-12) 854418666065150

The units digits of T^1..T^26 are 1 2 4 8 6 7 5 6 3 4 8 7 8 7 8 7 8 6 7 5 6 3 4 9 8 9, and T^27 ends in 0.

**The table is a certificate a reader can check by hand**, one step at a time, with the carry lemma. Take the first step,
n_j → T(n_j), on 2j + 15 digits. These are the pair sums of n_j, from the leading end:

    1, 0, 9^(j), 9, 9, 9, 17, 11, 8, 11, 17, 9, 9, 9, 9^(j), 0, 1

From the units end:
- 1 and 0 pass with no carry.
- The run 9^(j) and the next three 9s pass with no carry and give 9s.
- 17 → 7, carry 1. 11+1 → 2, carry 1. 8+1 → 9, carry 0. 11 → 1, carry 1. 17+1 → 8, carry 1.
- 9+1 → 0, carry 1, through the next three 9s and through 9^(j).
- 0+1 → 1, carry 0. Then 1.

That gives 11 0^(j+3) 81927 9^(j+3) 01, the row T^1(n_j). Run lengths shrink by about one every two steps, which is why the
words are valid from j = 13: the shortest run, 9^(j-12), must be nonempty.

## Proof 2: duplication lemma (`pumping.py`; shares no code with Proof 1)

Notation: x[0] is the units digit of x, and x has L digits. dup(x, g) writes the digit x[g] twice and the mirror digit
x[L−1−g] twice. Both copies sit at mirror positions, so reverse(dup(x, g)) = dup(reverse(x), g). Position i is **stable** in
x + reverse(x) if its outgoing carry equals its incoming carry.

- **Lemma.** If positions g and L−1−g are stable, then T(dup(x, g)) is T(x) with its digits at positions g and L−1−g each
  written twice, and the final carry is the same.
  - The pair sums of dup(x, g) are those of x with s_g and s_{L−1−g} each written twice.
  - Each second copy receives the same carry as the first copy, because the position is stable. So it outputs the same digit
    and passes the same carry on.
  - Everything between and above the copies is the old computation, shifted.
- **Persistence.** In dup(x, g) the same two positions are again stable.
- **Re-gapping.** Let z = T(x), with f its final carry. The result of the lemma equals dup(z, g′) when two conditions hold:
  - the digits of z between positions g and g′ are all equal;
  - the digits of z between top-index g + f and top-index g′ are all equal.

  Both conditions count from the nearer end, so they also persist as j grows.
- **Induction.** m_{j+1} = dup(m_j, 1) for j ≥ 1. The program finds gaps g_0, ..., g_28 for which every stability and
  re-gapping condition holds at j = J = 14. The gaps are 1, 10, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13,
  13, 14, 13, 14, 14, 14, 14, 15, 15, 16, 16.
  - By induction on j, and within each j on i, T^i(m_{j+1}) = dup(T^i(m_j), g_i) for all j ≥ 14 and i ≤ 28.
  - Every g_i ≥ 1, so the units digit of each iterate never changes with j.
  - For n_j, the low duplicated digit is a trailing zero (g_1 = 10 < j + 5) and the high one lies above the zeros. So each step
    in j adds exactly one trailing zero and two digits.
  - The case j = 14 is checked exactly, and so is every j ≤ 13.

## Programs and their output

All files are in this folder. They ran under Python 3.11.6 with `python -I`.

| file | role | output |
|---|---|---|
| `symbolic.py` | Proof 1 | `symbolic.out`: 113 side conditions, all hold for j ≥ 13; exact check for j ≤ 12; the words agree with exact T^i(m_j), i ≤ 28, for 123 values of j from 13 to 2026; `PROVED` |
| `pumping.py` | Proof 2 | `pumping.out`: conditions hold at J = 14; exact check for j ≤ 13; T^i(m_{j+1}) = dup(T^i(m_j), g_i) agrees with exact arithmetic for 61 values of j ≥ 14; `PROVED (second proof)` |
| `family_exact.py` | evidence | `family_exact.out`: exact check of the statement for every j = 0..400, 0 failures |
| `fuzz_symbolic.py` | test of Proof 1's engine | `fuzz_symbolic.out`: 3,000 random words P a^(j+s) M b^(j+u) S, 12 steps each, 36,000 accepted steps; the words match exact arithmetic for 26 values of j each; 0 mismatches |

**Mutation tests.** These were run on copies in the scratchpad.
- **The fuzz test caught five deliberate bugs in Proof 1's engine**, with 41,288 to 78,000 mismatches each:
  - no peeling of a run's first digit (77,636);
  - the carry left out of a run's digit (77,142);
  - the wrong stability bound, c ≤ 10 (41,288);
  - the carry left out at single digits (78,000);
  - the final carry dropped (78,000).
- **Proof 1's main run** failed under the final-carry bug and under the run-digit bug.
- **The wrong stability bound did not make the main run fail**, because that branch never fires on m_j. The main run's
  cross-check against exact arithmetic would catch a wrong word in any branch that does fire.
- **Proof 2:**
  - Dropping the top-end re-gapping condition: with the in-loop one-step assertion (line 111) in place, the program stops at
    that assertion for some J < 14. The behaviour first reported here (it accepts J = 13, then its exact cross-check fails at
    j = 13, i = 28) appears only when that assertion is removed too, which the first version of this note did not say. Either
    way the condition matters (REFEREE.md, item 3).
  - Dropping the stability check changed nothing, because the chosen gaps are stable anyway. That check is needed by the lemma
    but does not bind on this family.

SHA-256 of the scripts as run (both now refuse `python -O`, as the referee asked; outputs unchanged):
- `symbolic.py`: 7f4fb57be478d73f9b0872475342d1dd9fbe074a36ed4ef1fb23456a10ba8ca0 (was 6cbd08bf…, before the `-O` guard)
- `pumping.py`: c847f696ac5d6321c164c128720b7a4fb9e51e78204e1d56048bd759579df8b4 (was 05e80196…)
- `family_exact.py`: 9068d82c0376cecadb753b949fa54a751a93dab640d1a86cb8164bc0345b5c32
- `fuzz_symbolic.py`: 789b0b81c8a44829d5cf017d5881fe6472aa6df59023aa28b816023c88b83588

## What is not covered

- **No Lean proof.** Both proofs rest on short Python programs, plus the hand arguments written in their docstrings:
  - `symbolic.py` is 227 lines with comments; its engine, `T_word` and `normalize`, is 51 non-blank lines.
  - `pumping.py` is 161 lines; its condition checker, `check_at`, is 37 non-blank lines. The two share no code, and both agree with exact
  arithmetic far beyond their base cases. A hostile referee has not read them.
- **The other half of S(k) = 26.** The asker's claim that T^1..T^26 never end in 0, for every n with exactly k ≥ 5 trailing zeros
  and at least 2k + 2 digits, is not re-proved or re-checked here. Our result says only that no larger bound holds.
- **k ≤ 4.** Sharpness for k = 1..4 is not addressed. The asker lists witnesses for those k.
- **Questions (1), (2) and (4)** of the post are untouched.
- **Novelty.** Nothing was found in the places listed above, and the searches were narrow: one page of GitHub results each, and
  the scout's Zenodo and arXiv queries. Search again before telling anyone the result is new.

## Referee

A hostile referee (25 Dec, 22:30–22:42; `REFEREE.md`, own checkers `referee_exact.py`, `referee_symbolic.py`) found the
proof complete for every j >= 0: exact arithmetic for j < 600, and an independent symbolic engine (226 side conditions,
valid for j >= 14) that derives the same 28 words. Its non-mathematical points were fixed: the `-O` guard, the Proof 2
mutation note, the time in the header. The 2j+15 digit count is asserted by the referee's checker for small j, not by
ours; it is not needed for sharpness.
