# MO 519638: partition {1/n : n ≥ 4} into triples x + y = z

25 December 2026, 22:31 to 23:45 Toronto. Done by an agent. Nothing was committed, posted or sent.

**Question** (https://mathoverflow.net/questions/519638, asked 12 December). Can the integers n ≥ 4 be split into disjoint triples
{x < y < z} with 1/y + 1/z = 1/x, that is yz = x(y + z)? Every such triple is (x, x + d, x + x²/d) with d | x² and d < x.
The asker covered every n in [4, 500 000] by disjoint triples. Starting at 2 or 3 is impossible (blocked at 1/83 and 1/11).

**Verdict.** The question is still open as asked. Nothing found settles the start at 4. But a third party claims, with a Lean proof,
that **every tail {n ≥ N} with N ≥ 1 589 940 has such a partition** (details below). We did not settle the question either. What we
add:
- an independent SAT cover of [4, 80 000], checked by a separate checker;
- an elementary parity lemma (every triple has at most one odd entry; checked in Lean) and a balance identity. Together they show that
  no finite interval is a union of triples, that every cover of [4, Z] has at least about √Z/3 odd "straddlers", and that y − x must
  reach about (2/3)√x infinitely often;
- measurements showing that commit-as-you-go SAT constructions fail: by n ≈ 435 with additive lookahead, and at n = 19 339 or
  15 646 even with windows [K, 2K] or [K, 3K].

## 1. Prior art (read before any work)

Searches by topic words, several wordings. Scripts: `prior_art.py`, `prior_art_gh2.py`, `prior_art_zen2.py`. Outputs:
`prior_art_out.txt`, `prior_art_gh2_out.txt`, `prior_art_zen2_out.txt`.

- **MathOverflow page** (HTML, read 22:35): 0 answers, 1 comment. The comment gives the parametrization [cab, ca(a+b), cb(a+b)]
  and notes that a prime power q lies only in [q-1, q, q(q-1)] and [q, q+1, q(q+1)]. Nothing else.
- **GitHub repository `Ranbaixin/lean-m519638-8716a212`** (created 24 Dec 2026, found by the repository search
  `unit fractions triples`, 1 hit). Title: "Partitioning every sufficiently late tail of the unit fractions into additive triples".
  - Claim (`Challenge.lean`, `CampaignResult.reciprocalTail`): for every N ≥ 1 589 940 the set {n ∈ ℕ : n ≥ N} is a disjoint union of
    triples u < v < w with vw = u(v + w) and u ≥ N. The README says so plainly: "The original question starts at 4 and is not settled here."
  - Method (README): consecutive pairs [u, u+1, u(u+1)], "jumps" [11m, 11m+121, m(m+11)], and proportional triples [3i, 4i, 12i]
    (i odd) chosen by a smoothing recursion T(x) = g(x) + T(3x/4) + T(x/4), so that the signed count (deleted evens minus deleted
    odds) of every prefix stays in [0, 6]. The reserved last terms are made consistent by induction.
  - `Solution.lean` (112 645 bytes) contains no `sorry`, `axiom`, `native_decide` or `implemented_by` (text search only). The README
    says it was accepted by Lean, lean4lean, nanoda and other kernels on Lean 4.35.0, with axioms propext, Classical.choice, Quot.sound,
    and that it was developed with OpenAI Codex.
  - **We did not compile it.** It is third-party code: the permission system refused to run it, and our WSL Lean is v4.32.0-rc1
    anyway. So the tail theorem is *claimed and Lean-checked by its authors*, not checked by us.
- **lefttosolve `open-math-agents`**, three pull requests, all read:
  - PR 302830 (16 Dec, open): the problem proposal, with SAT covers of every [4, N] up to N = 40 000.
  - PR 346893 (23 Dec, merged): the Lean statement only (`sorry`).
  - **PR 371924 (26 Dec 03:28 UTC, about an hour before this work; open)**: a Lean reduction. Only finitely many triples contain a given
    1/n, so an ultrafilter turns covers of every prefix into a global partition, and the converse holds. It also proves the partner bound
    N(N + 1). It says: "Constructing the finite matchings for every N remains open."
- **GitHub issues**: 9 queries in pass 1 and 12 in pass 2, among them `"additive triples" harmonic` (13 hits), `"unit fractions" "additive triples"`
  (8), `"harmonic series" partitioned triples` (10), `"reciprocal triples"` (97) and `harmonic quarter additive triples` (125).
  - The only relevant hits are the three pull requests above.
  - Every title was read. The 97- and 125-hit queries were read one page deep (50 titles each), all unrelated.
  - In pass 1, `519638` (159 hits) and `repo:lefttosolve2/open-math-agents harmonic` (1 194) stopped at their first title on an
    encoding error. The first was replaced by `519638 mathoverflow` (7 hits, read: the two lefttosolve pull requests plus
    unrelated number collisions). The second was not repeated; the scout's narrower scoped query had 3 hits, the same pull requests.
  - Repository search, second pass: `m519638` (1 hit), `unit fractions partition` (3), `reciprocal triples` (6) and
    `harmonic additive triples` (0). The only relevant hit is the Ranbaixin repository.
  - Three word-matched hits had their bodies read: atlas-lean PR 6744, arche issue 1242 and solved-conjectures issue 1138. All are unrelated.
  - Code search needs a login and was not run.
- **Zenodo**: 12 queries in two passes, all hits read (titles and abstracts).
  - Queries returning 102 and 523 hits (`"1/a + 1/b = 1/c" OR ...`, `mathoverflow 519638`) were noise and were narrowed to
    `"519638"` (0 hits), `"reciprocal triples"` (1), `"unit fractions" AND triples` (6) and `"unit fractions" AND (partition OR partitioned OR tail)` (8).
  - Only related record: 24457000, the density of sets *avoiding* reciprocal triples, which is a different question.
- **arXiv**: 6 queries, among them `abs:"unit fractions" AND abs:partition AND abs:triples`. Nothing relevant (Erdős–Straus papers only).
- **Not searched**: OEIS, journals behind paywalls, PDFs.

So the question has not been answered: the tail theorem stops at 1 589 940, and the reduction leaves the finite covers open. Section 3
shows why a tail theorem cannot simply be glued to a finite cover.

## 2. Measurements

All scripts run in WSL with python-sat (CaDiCaL 1.5.3). Outputs are in `out/`.

| Script | What it does |
|---|---|
| `cover_sat.py N [START]` | exact SAT: disjoint triples covering [START, N]; elements > N may be used at most once |
| `check_cover.py FILE N` | independent checker (exact integer arithmetic, disjointness, coverage); `--selftest` covers 10 forged or damaged cases; refuses `python -O` |
| `analyze.py FILE N` | parity and prime lemmas checked to 3 000, the balance identity, overflow statistics |
| `rolling.py` | commit-as-you-go search with lookahead (additive or multiplicative window, optional prime protection) |
| `minstraddle.py A` | covers of [4, A] with few straddling triples (SAT with a cardinality bound and a conflict budget) |
| `lean/Parity.lean` | Lemma 1 in Lean |
| `run_*.sh` | the exact runs behind each log in `out/` |

**Sanity.** `cover_sat.py` reproduces the asker's obstructions: start 2 is SAT to 82 and UNSAT at 83; start 3 is SAT to 10 and UNSAT at 11.

**Covers found and checked** (`out/sat_growth.log`; each cover passed `check_cover.py`):

| N | triples in the encoding | solve time | triples used | largest element |
|---|---|---|---|---|
| 2 000 | 25 343 | 0.2 s | 999 | 3 998 000 |
| 10 000 | 176 989 | 0.8 s | 4 998 | 99 990 000 |
| 20 000 | 402 081 | 165 s | 10 260 | 399 860 012 |
| 40 000 | 906 242 | 50 s | 20 024 | 1 599 560 030 |
| 80 000 | 2 028 396 | 42 s | 39 998 | 6 399 920 000 |

The 80 000 cover file is 39 998 lines (`out/cover_80000.txt`). Solve time does not grow steadily; the 20 000 instance was the slowest.
This replicates, and does not extend, what the asker (500 000) and PR 302830 (40 000) report.

**No single number blocks.** Every n ≥ 5 lies in at least two triples, (n−1, n, n(n−1)) and (n, n+1, n(n+1)). The number 4 lies in
exactly two, (4,5,20) and (4,6,12). Primes p ≥ 5 lie in exactly these two (checked to 3 000, and proved. As the middle entry, p = x + d with d | x² and
gcd(d, x) = gcd(p, x) = 1, which forces d = 1. As the largest entry, p = x(x + d)/d would divide x(x + d), whose two factors are both below p.) So an obstruction cannot be one number with no triple; it has to be global, like the asker's
obstructions at 83 and 11.

## 3. Two elementary facts about any partition

**Lemma 1 (parity).** A triple x < y < z with yz = x(y + z) has at most one odd entry.
*Proof.* If y and z are both odd, then x = yz/(y + z) would be an odd number divided by an even one. If x and y are both odd, then
z = xy/(y − x) has the same problem, and likewise for x and z. ∎
(Checked for all triples with x ≤ 3 000 in `out/analyze_80000.txt`, and proved in Lean in `lean/Parity.lean`: every case is a
contradiction mod 2, so no order hypothesis is needed.)

**Corollary 1.** A finite set that is a disjoint union of such triples has at least twice as many evens as odds. So no interval [a, b]
with b − a ≥ 3 is a disjoint union of triples. In particular, a partition of a tail [N, ∞), such as the claimed one, can never be completed
by triples that lie inside [4, N). Any answer from 4 needs triples that cross N, which is a tail theorem *with deletions*.

**Lemma 2 (balance identity).** Let 𝒯 be disjoint triples, all entries ≥ 4, whose union contains S = [4, Z]. For each t, let
δ(t) = #(even entries of t in S) − #(odd entries of t in S). Then Σ δ(t) = #even(S) − #odd(S), which is 0 or 1.
Because S is an initial segment, t ∩ S is ∅, {x}, {x, y} or t itself. By Lemma 1, δ ≥ 1 if t ⊆ S, δ ≥ 0 if t ∩ S = {x, y}, and δ = −1
only if t ∩ S = {x} with x odd. Let I be the number of triples inside S and s₋ the number with t ∩ S = {x}, x odd ("odd straddlers").
Then **s₋ ≥ I − 1**. Every n with n(n+1) ≤ Z lies in a triple inside S (its largest entry is at most x + x² ≤ n + n²).
So, with m = max{n : n(n+1) ≤ Z}, **s₋ ≥ (m − 6)/3**, roughly √Z/3. ∎
(The identity was checked on the 40 000 and 80 000 covers at 9 to 10 values of Z: all "ok", in `out/analyze_*.txt`.)

**Corollary 2.** In every partition, and for every Z, at least (m − 6)/3 triples have an odd smallest entry x ≤ Z < y. Since y < 2x,
x lies in (Z/2, Z], and these x are distinct odd numbers. Hence some triple with x ≤ Z has y − x ≥ 2(m − 6)/3 − 1, roughly (2/3)√Z.
**So d = y − x must be unbounded; it must reach order √x infinitely often.** This explains why every greedy rule with small d fails
(the scout's n = 41). It also matches the claimed tail construction, whose proportional triples [3i, 4i, 12i] are exactly odd straddlers.

What the SAT covers do: I and s₋ are much larger than the bound. At Z = 80 000 the 80 000 cover has 2 919 triples inside and 2 918 odd
straddlers, against a bound of 92. The overflow of that cover (elements > 80 000) has 39 997 elements, all even, 5 861 of them
in (80 000, 160 000].

## 4. Commit-as-you-go constructions fail without long lookahead

`rolling.py` keeps a committed partial cover of [4, K), solves a window [K, K + W] by SAT avoiding used elements, commits only the triples
whose smallest entry is below K + STEP, and moves on (`out/rolling*.log`).

| Window | Prime protection | Result |
|---|---|---|
| W = 10, 20, 40, 80 (STEP = W/2) | off | stuck by K = 125 to 169: prime 149 (or 211) has lost both p − 1 and p + 1 |
| W = 10, 20, 40, 80 | on (every prime beyond the window keeps one of its two triples free) | UNSAT by K = 159, 435, 413, 411 |
| W = 0.5·K, STEP = 0.05·K | on | UNSAT at K = 313 |
| W = 1·K, STEP = 0.05·K (window [K, 2K]) | on | **UNSAT at K = 19 339** |
| W = 2·K, STEP = 0.05·K (window [K, 3K]) | on | **UNSAT at K = 15 646** (710 s; `out/rolling_mult2_rerun.log`; the first attempt hit a 500 s timeout without output) |

At the protected failures (K ≈ 411 to 435) the window holds the primes 419, 421, 431, 433, 439, 443 and 449, each needing an even
neighbour. The odd composites each need an even partner too, which can lie up to 2n away. That is Lemma 2 at work: earlier commitments
used up evens that later odd numbers needed. **A local rule with additive lookahead fails within a few hundred.** A window [K, 2K]
gets about 45 times further and still fails, at K = 19 339 (reproduced in a second run, 307 s; `out/rolling_mult1_rerun.log`). At that point 19 339 = 83·233 has a single available triple, (19 339, 26 228, 73 628), and so does 19 369, while the primes 19 373 and 19 379 each have one. The wider window [K, 3K] does not help; it fails earlier, at K = 15 646. The committed partial covers, [4, 19 338] and [4, 15 645], both pass `check_cover.py`. So a construction must plan multiplicatively far ahead, as the tail proof
does with its 3x/4 and x/4 recursion. These are measurements of one heuristic; they prove nothing about the question.

## 5. What would settle the question

The most promising route we see, untested:
1. Generalize the claimed tail theorem to admit a finite set E of extra deletions above N. These would be the overflow of a cover of
   [4, N). They must be sparse enough (spacing beyond its G = 1372) and their signed count small enough to be absorbed by the
   proportional-triple correction.
2. Find by SAT a cover of [4, N) with N ≈ 1.6·10⁶ whose overflow satisfies those conditions.

Lemma 2 says the overflow must hold at least about √N/3 even "middle" entries in (N, 2N), each with an even partner beyond. So step 2 must
keep the straddler count near the √N/3 floor, while unconstrained SAT covers have about N/27.

`minstraddle.py` looks for covers of [4, A] with few straddlers. It counts triples with smallest entry ≤ A and middle entry > A, of
either parity. It uses Minicard with a budget of 300 000 conflicts per call, and an exhausted budget is reported as UNKNOWN, never as
UNSAT (`out/minstraddle.log`):

| A | unconstrained cover | best cover found | floor from Lemma 2 (odd straddlers alone) | proved by SAT |
|---|---|---|---|---|
| 500 | 18 | 14 | 5 | nothing beyond the floor (K = 11 and 13 UNKNOWN) |
| 1 000 | 34 | 33 | 8 | nothing beyond the floor |
| 2 000 | 120 | 83 | 12 | nothing beyond the floor |
| 4 000 | 254 | ≤ 225 (cut at the 300 s timeout) | 18 | nothing beyond the floor |

The budgeted search lowers the count only a little and proves no lower bound beyond Lemma 2. Whether covers with about √A
straddlers exist is open.

## 6. Status of each claim here

- **Lemma 1 is checked in Lean**: `lean/Parity.lean`, theorem `reciprocal_triple_at_most_one_odd`, compiled with `lake env lean` in
  WSL `~/formal` (Lean v4.32.0-rc1, Mathlib). Axioms: propext, Classical.choice, Quot.sound. No audit was run. Lemma 1 is probably folklore.
- Lemma 2 and Corollaries 1 and 2: proved above in prose (elementary counting). Not in Lean, and not refereed by anyone else.
- The covers of [4, N] for N ≤ 80 000: checked by `check_cover.py`, a checker independent of the search code.
- The tail theorem: third-party claim, Lean-checked by its authors, **not compiled or reviewed by us**.
- The question from 4: **open**. Nothing in Sections 2–4 settles it.
