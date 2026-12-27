# Erdős records round, topic `erdos` (27 Dec 2026)

The goal was to pick two open Erdős problems where a computation could give a new certified result, attack them, and
record where we got stuck. No mathematician has reviewed anything here. Nothing was posted, committed or recorded in
atlas-data. The stuck points are in `STUCK.md`.

## Results

### #854 (OEIS A389839): F(46) ≥ 658 and F(47) ≥ 682, with witnesses checked twice and new cells checked in Lean

F(k) is the least even g that does not occur as a gap between consecutive integers coprime to p_k#. The public record
on 27 Dec, as far as we found:
- OEIS has k ≤ 12.
- Ziller (arXiv:2007.01808) is exhaustive for k ≤ 44.
- F(45) ≥ 634 (ProjectForty2, 5 Nov 2026). The Erdős Frontier Atlas gives F(45) ∈ [634, 644].
- **F(46) ≥ 636 and F(47) ≥ 658** (GitHub davidbp87-droid/erdos-854-primorial-gaps, 25–26 Dec 2026, read again today).
  - Its README says that gaps 636 and 642 at k = 46, and 658 and 660 at k = 47, were not found by its searches.
  - Its witnesses at k = 46 also include 638, 640 and 644.

What we found (`kind`: witness; each chain lists one explicit x for every even g):

| level | cells the public package reported as not found, which we found | our certified chain | bound |
|---|---|---|---|
| k = 46 (199#) | 636 (1.6 s), 642 (5.6 s) | every even g in [2, 656]: `e854/witnesses_k46.txt`, 328 lines | **F(46) ≥ 658** (was ≥ 636) |
| k = 47 (211#) | 658 (5.2 s), 660 | every even g in [2, 680]: `e854/witnesses_k47.txt`, 340 lines | **F(47) ≥ 682** (was ≥ 658) |
| k = 45 (197#) | none | gap 634 not found (one run, 630 s wall, about 6.5 CPU-min) | F(45) ≥ 634 stands (we did not re-check its chain) |

Beyond the public package, we also found these cells, which it did not list:
- k = 46: 646 to 656;
- k = 47: 662 to 680.

The upper limits come from the maximal gap, OEIS A048670 (published values, not re-run by us): a(46) = 660 and
a(47) = 686. So F(46) ∈ [658, 662] and F(47) ∈ [682, 688]. If gap 658 and gap 660 both occur at 199#, then
F(46) = 662 exactly.

**How the results were checked.**
- **Search.** `e854/lsgap.c` uses the exact covering reformulation: one residue class of offsets per odd prime p ≤ p_k,
  avoiding the classes 0 and g mod p, must cover every even offset in (0, g). The search is focused local search with
  breakout weights and a tabu list. A miss proves nothing.
- **Checker 1.** `e854/check_gap.py` rebuilds x by CRT and checks from the definition:
  - gcd(x, P) = gcd(x+g, P) = 1;
  - gcd(x+i, P) > 1 for every 0 < i < g.

  Every witness passed it before being written.
- **Checker 2.** `e854/check_chain.py` shares no code with checker 1: no CRT and no gcd. By trial division with every
  prime ≤ p_k, it checks:
  - 1 ≤ x and x + g ≤ P − 1, so the gap lies inside one period of the finite list in the definition;
  - both endpoints are free of those primes;
  - every interior point has one.

  With `--complete K GMAX` it demands a witness for every even g ≤ GMAX.
- **Tests that the checkers refuse bad input.** Each refuses:
  - a corrupted class or x (checked);
  - a missing g (checked);
  - `python -O` (checked).
- **Re-check commands:**
  - `python3 e854/check_chain.py --complete 46 656 e854/witnesses_k46.txt` gives VERIFIED, F(46) ≥ 658;
  - `python3 e854/check_chain.py --complete 47 680 e854/witnesses_k47.txt` gives VERIFIED, F(47) ≥ 682.
- The chains are self-contained. They use neither the lifting lemma nor anyone's earlier witnesses.
- **Lean.** `e854/lean/Gap636.lean` kernel-checks the gap-636 witness at 199# in core Lean, with `decide +kernel` and no
  `native_decide`.
  - The prime list is proved equal to the trial-division primes below 200.
  - `#print axioms` reports none.
  - `e854/gen_lean.py` writes the same check for every cell of a chain at or above a threshold:
    - `e854/lean/Chain46.lean`: 11 theorems, g = 636..656 at 199#;
    - `e854/lean/Chain47.lean`: 12 theorems, g = 658..680 at 211#.

    Both compile with exit 0, with no error or `sorry`, and `#print axioms` reports none (outputs in
    `e854/runs/lean_*.out`).
  - The cells below 636 and 658 are checked by the two Python checkers only.
  - Each Lean file states the witnesses only. The step from them to "F(k) ≥ …" (the definition of F, and
    completeness) is not formalized.

**The ruler.** The tools were tested on known values before any frontier claim.
- `e854/ruler.py` (CaDiCaL on `gapsat.py`'s exact CNF) reproduced A389839 for k = 2..12.
- It gave F(13) = 76 in 65.5 s. That value is not compared with Ziller's tables, which were not read, so it is
  unverified.
- k = 14 was not decided in about 8 minutes.
- The same CNF did not find gap 632 at k = 45 in about 2 CPU-minutes. That gap is known to occur; local search found it
  in 6.7 s.
- Local search found every gap of the known chains, for example all of 2..640 at k = 46 in under 2 minutes.
- Its weak spot is the cells next to the maximal gap.
  - At k = 46 it missed gap 658, and also **gap 660, which must occur**: it is the published maximal gap A048670(46).
    Each miss was 3 × 120 CPU-s, with one offset left uncovered.
  - So a miss near the maximum says nothing about whether the gap occurs.
  - This also means the k = 45 miss at 634, two below that level's maximal gap of 642, is no evidence that F(45) = 634.

**Prior art for these cells.**
- Searched on 27 Dec:
  - GitHub repositories for `erdos+854`, `erdos854`, `primorial+gap`, `jacobsthal+function`, `A389839`, and `primorial`,
    `coprime+gaps` and `erdos+primorial` pushed since 20 Dec. The only #854 value repository is davidbp87-droid's;
    Lean4Human has structural statements, not values.
  - the OEIS entries A389839 and A048670;
  - the erdosproblems.com #854 page, forum thread (7 comments) and claims page (1 claim, asymptotic).
- **Not effectively searched:**
  - Zenodo: plain words return unrelated records by date, and phrase queries came back with a validation error;
  - erdosproblemaday.com submissions for #854;
  - arXiv after the Ziller paper;
  - Gerbicz/Ziller unpublished tables.
- Nothing found in the sources searched gives these witnesses or bounds. We do not claim they are new.

**Why this worked when the public search did not.** We do not know. Both are breakout-weighted min-conflicts searches.
That README's "not found" was the only evidence that these cells were hard. It was weak evidence: for most of these
cells our first seed took seconds.

### #393 (A388302): the independent program reproduces OEIS for n ≤ 41; no new value

- `e393/f393.py` is an exhaustive window method written from the definition. If the least spread is m with t factors,
  the least factor lies in (R_t − m, R_t], where R_t = ⌊(n!)^{1/t}⌋.
- It reproduces A388302 for 2 ≤ n ≤ 41. `e393/check_oeis.py` re-multiplies each witness to n! and compares the spread
  with OEIS.
- n = 40 took 28 s, and n = 42 did not finish within the 300 s limit: the Python subset search blows up.
- The public frontier is n = 505 (C++/GMP, CP-SAT). It moved there from 79 in December. No new value was possible here
  (STUCK S1, S4).

## What was tried, in order (about 3 h)

1. **Shortlist.** From `survey.json` (2026-10-15), `rankings.json` (`partial`) and `reviewed.json`.
   - We fetched the page, forum and claims for 31 problems with `code/fetch_pages.py` (honest User-Agent, 1.5 s apart)
     into `forum/`.
   - We measured the survey's staleness: of 78 "more" sequences tied to open problems, 34 were revised after the survey
     and 14 gained terms (`oeis_freshness.json`).
2. **Prior-art triage**, by GitHub repository search per problem. Dropped because the target was claimed or out of
   reach:
   - #393 (n ≤ 505 elsewhere);
   - #409 (F up to 71);
   - #1093 (k ≤ 240) and #1094;
   - #302 (N ≤ 1781);
   - #389 (n ≤ 29, beyond reach);
   - #396, #979, #11, #942, #382, #1016, #791 and #857;
   - #885 (k = 5 open, with heavy December activity);
   - #1108 (no term below 48!);
   - #686 (12 repositories in December).
3. **#854 chosen** as an exact decision problem with a ruler. The plan was to decide F(45) by SAT, with probability about
   10%. That failed: plain CDCL scales to k ≈ 13.
   - A 130-line C local search then found, within seconds, cells at k = 46 and 47 that the public package of 25–26 Dec
     had reported as not found.
   - We then built complete self-contained chains with `e854/sweep.sh` and `e854/sweep2.sh`.
4. **#393 attacked as the second problem.** It was the ruler only; the frontier was far ahead.
5. **Lean** reached for the witnesses (STUCK S6). The lifting lemma, the covering equivalence and the #393 window lemma
   were not formalized; they are routine and not new.

## Still open (where the next run should start)

- **k = 46, gap 658.** Missed in 3 × 120 s with one offset uncovered each time. Gap 660 was missed in the same way,
  although it must occur. If gap 658 occurs, then F(46) = 662 exactly, given the published A048670(46) = 660, with a
  witness for 660 found or taken from the literature.
  - Untested ideas for a stronger search near the maximum: two-prime moves, or restarts from residue patterns close to
    the maximal-gap configuration. Gerbicz's table on A048670 lists a start u(n) for n ≤ 57.
- **k = 47, gap 682 and up** (maximal gap 686). Gap 682 was missed in one 600 CPU-s run, with one offset uncovered.
- **k = 45, gap 634.** Decides whether F(45) = 634. Not found by us, by ProjectForty2 or by the Atlas. Proving that it
  does not occur needs an exact method, as Ziller did for k ≤ 44, which we do not have (STUCK S3).

## Files

- `e854/`:
  - `lsgap.c`: the search;
  - `check_gap.py` and `check_chain.py`: the two checkers;
  - `gapsat.py` and `ruler.py`: SAT encoding and ruler;
  - `sweep.sh` and `sweep2.sh`: the chain builders;
  - `gen_lean.py` and `lean/`: the Lean checks;
  - `witnesses_k46.txt` and `witnesses_k47.txt`: the certificates;
  - `runs/`: logs and miss lists.
- `e393/`: `f393.py`, `check_oeis.py`, `run_2_41.jsonl`.
- `code/`: `fetch_pages.py`, `webtext.py`, `oeis_freshness.py`.
- `forum/`: cached page, thread and claims text for 31 problems.
- `oeis_freshness.json`.
- Heavy runs used `~/rec-erdos/` in WSL, at nice 19, on at most 2 cores, each under `timeout`.
