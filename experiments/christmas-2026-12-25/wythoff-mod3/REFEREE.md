# Referee report: MO 519988 claim (PROOF.md, lean/WythoffMod3.lean)

Hostile referee, 25 Dec 2026. I did not edit PROOF.md or the Lean file, did not commit anything, and did not post anything.

## Verdict: **correct**, with presentation fixes needed before sending

I found no false, circular or unjustified step in the mathematics. The Lean statement is faithful to the post. It
compiles, uses only the standard axioms and passes a `leanchecker` kernel replay. One sentence in the "Checks" section
is false (item 1 below) and must be fixed. The other items are presentation only. A person still has to review it
before anything is posted, as the house rules require for open problems. I did not run `audit.py`, Comparator or nanoda
(see §3).

## 1. Problems found

| # | Where | Severity | Problem |
|---|---|---|---|
| 1 | PROOF.md, Checks, "How it was found" | **False statement** (not in the proof) | "−m always appears in row 3m, 3m+1 or 3m+2" is false. −3 is attained at (1,5), in row 5 < 9. For m ≤ 3032 (box 9100), 1013 of the 3032 values −m sit in a row below 3m: they are the mirror (y,x) of a Y-pair, where −m = −w. 1832 sit in row 3m, 122 in row 3m+1 and 65 in row 3m+2. Only the bound "row ≤ 3m+2", which is (T), is true. Rewrite the sentence. **The same false claim is now in the repository's CLAUDE.md** ("Before working on a fresh open question", step 2: "the value -m always appeared within 2 rows of 3m"). I did not edit CLAUDE.md; the operator should correct it. |
| 2 | PROOF.md, Checks, bullet on check_game.py | Overstatement | `check_game.py 3000` prints "−1 to −248 all attained by stage 3m + 2". So with entries up to 3000 it tests (T) only for m ≤ 248, not for all m reachable at that size. My own check covers m ≤ 3032 (§4). |
| 3 | (T) step 2, case m = 1 | Presentation | The argument shows that step 1 is already contradictory for m = 1, since (3,0) and (0,0) are both in S. The conclusion "(4,2) ∉ S" then holds only ex falso. This is valid, but it is cleaner to say "for m = 1, step 1 already gives a contradiction". |
| 4 | (T) step 4, third bullet | Presentation | It applies (Z) ("b ≤ 3j+2 gives j ≥ m") before it has shown j < m ("b ≤ 3m gives j < m"). The logic is fine, but the order should be reversed. |
| 5 | "The values ≥ 0", last paragraph | Compressed | It never says in so many words that (3m,3m) ∈ S and (3m−3,3m−3) ∈ S. The step is: row 3m is non-empty; take its element, or the mirror image, with a ≥ b; it is not a Y-pair because it has an entry ≥ 3m−3; so it is (3j+2i, 3j+i), and an entry 3m forces (3m,3m). One extra sentence fixes this. It also tacitly needs m ≥ 2, so that (Z) applies to j = m−1. |
| 6 | Theorem line | Scope (not an error) | The proof establishes the post's full Conjecture (a bijection onto ℤ), which is more than the Question (the negative values). That is fine, but say so. |

I checked every other step line by line and found it correct: (U); (M), including all four option types; (G) and the
gaps 5 and 3; (Z); steps 1–4 of (T), with every bullet's arithmetic recomputed; the claim that every row is non-empty;
and the finiteness argument for values ≥ 0. There is no circularity. (T) is proved by induction on m from (U) and (G)
alone, and the ≥ 0 part uses (T), (M) and the non-empty rows. (G) rests only on (M) and (U).

## 2. Faithfulness of the Lean statement to the post

I read the post itself in a browser pane, HTML only: https://mathoverflow.net/questions/519988, "A Wythoff-like game:
are all negative integers attained?". The scout's quote is accurate.
- **Post:** positions 2^a3^b with a+b ≡ 0 (mod 3). Moves divide by a power of 8, 27, 12 or 18, k ≥ 1:
  (a−3k,b), (a,b−3k), (a−2k,b−k), (a−k,b−2k). "S ... x∈S iff no move from x leads into S". f(a,b) = (a−2b)/3.
  The Conjecture is that f is a bijection S → ℤ. The Question is whether every negative integer is attained.
- **Answers:** none when I read the page. It had 0 votes, 53 views, no comments, and said "You must log in to answer".

The Lean definitions match the post exactly:
- **`Move`**: the four move types with k ≥ 1, on ℕ × ℕ, so no entry can go negative.
- **`Lost`**: `∀ q, Move p q → ¬ Lost q`, by well-founded recursion on a+b. This is literally the post's definition of
  S. Lost is defined on all of ℕ², but every move changes a+b by 3k, so V is closed under moves and `P = V ∩ Lost` is
  the post's S.
- **`f`**: `((a:ℤ) − 2b)/3`. The division is exact on P.
- **`f_bijOn : Set.BijOn f P Set.univ`**: MapsTo, InjOn and SurjOn onto all of ℤ. This is the Conjecture, which
  implies the Question, and it is not vacuous.

**Could `Lost` differ from the intended P-positions?** No. I proved in Lean (RefCheck below) that any predicate L
satisfying `L p ↔ ∀ q, Move p q → ¬ L q` equals `Lost`. So the WF definition is the unique solution of the post's
recursion. I also checked `Lost (0,0)`, `¬Lost (3,0)`, `¬Lost (2,1)`, `f (0,3) = −2`, `f (5,1) = 1` and
`f (1,5) = −3`.

**Is "announces 1 wins" the same as "cannot move loses"?** Yes. The only position in V with no move is (0,0), that is,
the number 1:
- if a ≥ 3 or b ≥ 3 there is a move;
- otherwise (a,b) ∈ {(0,0), (2,1), (1,2)}, and the last two move to (0,0).

So announcing 1 is exactly making the last move. I also played the literal game on integers 2^a3^b for a,b ≤ 14, with
the rule that announcing 1 wins and the rule that a stuck position other than 1 raises an error. It agreed with normal
play on all 75 positions, and no position other than 1 was stuck.

**Kernel abstraction:** the core lemmas take any `S` with `Kernel S` (dvd, symm, no, ex). `kernel` proves this for P
from `Lost`. Nothing in this weakens the final statement.

I restated the question without `f` or `BijOn` and proved it from `f_bijOn`:
`∀ z < 0, ∃! (a,b) with 3 ∣ a+b ∧ Lost (a,b) ∧ a − 2b = 3z`. I wrote it as an explicit uniqueness clause, named
`RefCheck.question`.

## 3. Lean compilation (WSL, ~/formal, Lean v4.32.0-rc1, `lake update` not run)

Commands:
```
tr -d '\r' < .../lean/WythoffMod3.lean > ~/referee-wythoff/WythoffMod3.lean        # sha256 identical (file was already LF)
cd ~/formal && lake env lean ~/referee-wythoff/WythoffMod3.lean
```
Output: no errors and no warnings at all, so no `declaration uses 'sorry'` either. Wall time 48.7 s.
```
'WythoffMod3.f_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'WythoffMod3.negative_early' depends on axioms: [propext, Classical.choice, Quot.sound]
```
- **Source scan:** I grepped for sorry, admit, native_decide, axiom, set_option, macro, notation, instance,
  implemented_by, unsafe, opaque, extern, attribute, local, elab, syntax, `@[`, Decidable, ofReduceBool and
  trustCompiler. The only hits were the two `#print axioms` lines. The file has no `#eval` that could print a fake
  axioms line, and it redefines no core notion: every name it adds is in `namespace WythoffMod3`.
- **Kernel replay:** I ran `lake env lean --root=~/referee-wythoff -o RefWyth.olean`, then `leanchecker RefWyth` with
  LEAN_PATH including that olean. It exited 0 with no output, so all declarations replayed.
- **Referee checks:** I appended these to a copy of the file and compiled it. All passed, with standard axioms
  (`lost_unique` needs only `propext` and `Quot.sound`):
  - `lost_unique`, the fixpoint uniqueness above;
  - `lost00` and the small evaluations listed in §2;
  - `question`;
  - `#print` of Move, P and f, which matched the source.
- **Not run:** `audit.py` (there is no run directory or frozen statement), Comparator and nanoda.

## 4. Independent brute force (`referee_brute.py`, written from the post's rules; check_game.py not reused)

**Method:** I process rows b = 0, 1, … in order and, within a row, a = 0, 1, … in order. A position is P iff no earlier
P-position lies:
- in its column (a (0,3k) move);
- in its row (a (3k,0) move);
- on its a−2b diagonal (a (2k,k) move);
- or on its b−2a diagonal (a (k,2k) move).

The box [0,N]² is closed under taking options, so every status inside it is exact. Part A is the literal integer game
described in §2.

`python -I referee_brute.py 3100`:
- [A] mismatches = 0 on 75 positions. The P-positions with a,b ≤ 14 are (0,0), (1,5), (2,10), (3,3), (5,1), (6,6),
  (10,2) and (12,12).
- [B] 1733 P-positions in the box, with 0 symmetry violations.
- [T] m = 1..1032 (all m with 3m+4 ≤ N): failures = 0.
- [G] 491 Y-pairs with x ≤ 3100. Min gap in x = 5, min gap in w = 3, and the y-order equals the g-order.
- Values ≥ 0 attained without holes up to 490, the largest value in the box.
- Every P-position with a ≥ b is a Y-pair (491) or a (3j+2i, 3j+i) with i ∈ {0,1,2} (690). There are 0 others.

`python -I referee_brute.py 9100`:
- [T] m = 1..3032: failures = 0. Row − 3m of the position of −m: 0 for 1832 values, 1 for 122, 2 for 65, and
  negative for the rest (item 1 in §1).
- [G] 1438 Y-pairs. Min gaps 5 and 3.
- There are 0 P-positions of any third type.

For comparison, `python -I check_game.py` (default 3000) printed: "1674 P-positions, stages up to 750, types
{0:152, 1:9, 2:6, 'Y':448}, −1 to −248 all attained by stage 3m + 2, 15 of them late". This is consistent with mine but
narrower (item 2 in §1).

First terms, used for the OEIS searches:
- the P-position of row b, b = 0..20: 0, 5, 10, 3, 17, 1, 6, 26, 31, 36, 2, 43, 12, 50, 55, 15, 62, 4, 69, 74, 79;
- f along the rows: 0, 1, 2, −1, 3, −3, −2, 4, 5, 6, −6, 7, −4, 8, 9, −5, …;
- the smallest P-numbers 2^a3^b: 1, 96, 216, 486, 9216, 46656, 236196, 10616832, …;
- the x of Y-pairs: 0, 5, 10, 17, 26, 31, 36, 43, …;
- the y of Y-pairs: 0, 1, 2, 4, 7, 8, 9, 11, 13, …;
- the w of Y-pairs: 0, 3, 6, 10, 15, 18, 21, 25, ….

## 5. Prior-art search (topic words only; HTML pages, abstracts and JSON metadata only; no PDFs or other files downloaded)

| Source | Query | Hits |
|---|---|---|
| MathOverflow | the question page itself | No answers and no comments at reading time. |
| Zenodo record 8273217 | record page | Hegarty & Larsson, "Permutations of the Natural Numbers with Prescribed Difference Multisets", *Integers* 6 (2006) A3. Greedy permutations with π(n) − n restricted to a multiset M, generalizing the Wythoff Nim permutation. It is related in spirit (a greedy one-per-row construction), but its abstract does not mention this game or the question. I did not read its PDF. |
| Zenodo API | `wythoff` | 42 hits. I listed **all 42** by title, in pages of 10. The first page of 25 was cut off at 17 and missed the December 2026 game records, so page through and do not rely on one long page. The hits about games or Wythoff sequences are: 10148298 (Fraenkel–Yuval, "A Class of Wythoff-Like Games", 2023), 8273217 (above), 25643261 (25 Dec 2026, Wythoff-type games on blocks of side 2^k with XOR labels, abstract read: not this game), 25550329 (23 Dec 2026, gap bounds for Wythoff complementary sequences, abstract read: not this game), 25366055 ((a,a) Wythoff game, a = 47, title), 24964291 (a Lean formalization of classical combinatorial game theory, title), 24713868 (Wythoff pairs in suffix-removal word games, title), 23350851 (a dataset of game data, title), and 23124897 / 23124804 (Wythoff-sequence conjectures, titles). None concerns this game. |
| Zenodo API | `"P-positions" AND (game OR nim)`; `"P-positions" AND (bijection OR integers OR MathOverflow)`; a narrower combined query | Slow A-Nim (2026-11-26) and noise. The first two pages were cut off, so I saw only 2 and 3 hits: **partial coverage**. The combined query returned 0. |
| Zenodo API | `519988` | 0 records. |
| GitHub API, issues | `519988 mathoverflow` | 5 hits, all unrelated PRs numbered #519988. |
| GitHub API, repos | `519988` | 43 hits, all unrelated spam or noise. `gh` is not installed, and code search needs authentication, so I could not run it. |
| OEIS | the six term lists in §4 | 0 results for each: "Sorry, but the terms do not match anything in the table." |
| arXiv API | `abs:Wythoff`, newest 40 | Nothing on this game. The nearest are 2607.00814 (Martínez–Malaina, a greedy almost-involution whose differences hit every integer once; a different object, abstract read) and 2605.01435 (Wythoff variants with other terminal sets). |
| arXiv API | `abs:"P-positions" AND (integers OR bijection OR permutation)` | Nothing on moves (3k,0), (0,3k), (2k,k), (k,2k), a+b ≡ 0 (mod 3) or (a−2b)/3. |
| arXiv | 2605.23213 (from a web search) | "Generalizing OOOOOOB". Not related. |
| Web search | two topic-word queries | Nothing on this game. |

**Conclusion:** in MathOverflow, Zenodo (`wythoff`, every hit read), GitHub issues and repositories, OEIS, arXiv and the
web, I found no existing answer, no OEIS entry for these sequences, and no paper or record that settles the question.
I am not claiming it is new: the Zenodo "P-positions" searches were only partly read, and GitHub code search was not
available. I could not read the Hegarty–Larsson PDF, so I cannot rule out that some general theorem there covers this
game. Its abstract describes greedy permutations of ℕ with difference constraints, which is not obviously this
two-slope structure.

## 6. Reproduce

- `python -I referee_brute.py 3100` and `python -I referee_brute.py 9100`. Each takes a few seconds.
- Lean: see §3. The referee checks are inlined below.

```lean
theorem lost_unique (L : ℕ × ℕ → Prop) (hL : ∀ p, L p ↔ ∀ q, Move p q → ¬ L q) : ∀ p, L p ↔ Lost p
theorem question (z : ℤ) (hz : z < 0) :
    ∃ a b : ℕ, 3 ∣ a + b ∧ Lost (a, b) ∧ (a : ℤ) - 2 * b = 3 * z ∧
      ∀ c d : ℕ, 3 ∣ c + d → Lost (c, d) → (c : ℤ) - 2 * d = 3 * z → c = a ∧ d = b
```
These were proved in `namespace RefCheck` appended to a copy of the file at `~/referee-wythoff/RefCheck.lean` (WSL).
`lost_unique` is proved by strong induction on a+b, and `question` from `f_bijOn`.
