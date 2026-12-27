# Covering designs C(v,k,t): attempt to beat the La Jolla / Covering Repository table — 27 December 2026

**Result: no improvement found.** No covering design with fewer blocks than the best value I could see for its cell came out
of about two hours of work (03:41–05:33 by the WSL clock; searches below). Nothing here is a new bound. What I can hand over is a picture of the field,
a checker (16 of 16 corruption tests refused or passed as they should), search programs with honest calibration (local
search on blocks, annealing and SAT and local search on cyclic orbits), and the places I got stuck (STUCK.md).
No result here was reviewed by a mathematician, and nothing was submitted anywhere.

## 1. Where the table is, and what has happened to it (prior art)

Read as pages, 27 Dec 2026, 03:40–04:50 EST.

- `ljcr.dmgordon.org` no longer resolves. D. Gordon's site (`dmgordon.org/covering-designs/`) says the LJCR covering data are
  frozen ("that will not be updated"; final archive on Zenodo, v1.3 of 10 Nov 2026) and points to G. Acerbi's
  `coveringrepository.com`, which imported LJCR up to the end of March 2026 and tracks every improvement since.
- `dmgordon.org/AI_Results/` lists AI-aided covering results sent in during December (C(26,9,3)=39, C(24,6,2)=22,
  C(47,7,2)=54, C(33,10,3)≤65, C(56,13,4)≤832, C(88,13,5)≤79,710, "C(v,5,3) and other improvements").
- `coveringrepository.com`, default page (latest 500 improvements): all dated 26–27 Dec. 376 plain (v,k,t) improvements in
  two days, 314 distinct cells, from about ten contributors, several marked "Code by ChatGPT" or "found with … automated
  research system". The (v,k,t) improvements of 27 Dec alone were 127 rows. Saved, without names, in
  `data/live_2day_vkt.tsv` (v, k, t, blocks, date; the site writes 1.234 for 1,234).
- Regions hit in those two days: everywhere. Large v (60–99) with t = 3–7 (big constructions), t = 6–8 with k = 11–17 and
  v = 27–36, t = 3 with large k, t = 2 with v up to 99.
- Zenodo, topic words "covering design" OR "covering designs": 150 records, nearly all Nov–Dec 2026. Among them:
  - a dataset of 3,708 cells below the live table (snapshot 26 Dec), t = 2..8, v < 100, built from hyperplane sections of
    point sets in projective spaces with prescribed groups, point weights, products and local search (doi 10.5281/zenodo.25654452);
  - 107 cells, v 16–35, t 4–8, by weighted local search over unions of group orbits (doi 10.5281/zenodo.25678513, published
    27 Dec; its first release had 127 cells, 20 withdrawn the same day as already matched elsewhere);
  - a study "Which covering-design records can local search repair?" (16 Dec), exact values with DRAT or Lean proofs
    (C(36,6,2)=46, C(13,7,5)=78, C(14,8,4)=24, C(15,8,4)=30, C(17,9,4)=28, C(18,11,4)=19, C(16,7,3), C(26,9,3), …),
    and dozens of single-cell records.
- GitHub, topic words: 25+ repositories from Nov–Dec 2026 (e.g. 749 cells from PG(n,2) hyperplane constructions; 369
  covers from AI-assisted search; tabu search with group invariance that beat 1996–2008 records such as C(16,6,5),
  C(16,7,5), C(16,8,5), C(18,7,4); weighted local search code (van Staden, `wls2`), with a paper and a pre-registered
  random-sample comparison).
- arXiv, abstract search "covering designs", newest 30: nothing relevant to these records in 2026 (the records are on
  Zenodo and GitHub, not arXiv).
- Cells that have not changed in years: in the April 2026 LJCR table, many large-k entries (k = 16–24, t = 5–8, v 24–40)
  still held "dynamic programming construction" values from 2009–2021. A GitHub release of 2 Dec (k = 18..25, t = 4..8) and
  the 3,708-cell dataset went through exactly that region.

What I could not read: the live value of any cell outside the two-day list (a form POST; then the site answered 403), and
the 3,708-cell list (inside a 392 MB zip). See STUCK.md 1–3.

## 2. Targets and written probabilities (before the runs)

Written at about 05:00 EST, after calibration (section 3) and after the first sweep had been stopped, before the focused
runs. (The task asked for them before the searches; I did not write them down before the first sweep. That was a slip.)
- P(at least one certified cover below the smallest value I can see for its cell) = 8%.
- P(that cover also survives the live table and the 3,708-cell dataset, which I cannot read) = 2%.
- Choice of cells: the region where my search reached known records in calibration (k ≥ t+3, v ≤ 26, t = 3..5), all cells
  of the April 2026 table there that are not known optimal (173 cells), target = smallest value seen − 1, where "seen" means
  the April 2026 LJCR table, the two-day live list, the 107-cell release and the 749-cell GitHub list. Then cells whose live
  value is known today (two-day list or the 107-cell release) with v ≤ 26 and k ≥ t+3, given 2 CPU minutes each.
- Not chosen, and why: large-k / large-v construction cells (worked over in December by the two big construction sets);
  cells with k − t ≤ 2 (my search fails there, section 3); cells whose live value is unknown and that are not small
  (any hit would be unverifiable).
- Written before the last run started (section 4, run 5: 18 cells with t = 4, v 18–22, k 8–11, 60 CPU s each, target
  = smallest value seen − 1): P(any cover at target) = 3%; P(it also beats the live table) = 0.5%. These cells are where
  my search reproduced records in calibration, and also exactly where a GPU weighted-local-search table was active in
  December, which is why the second number is so low.

## 3. Programs and calibration

- `search/wls.c` — weighted local search written from the published description of the method (an uncovered t-set,
  heaviest of a small sample; among blocks meeting it in t−1 points, swap one other point for the missing one; best
  weighted gain, tabu on undoing; every uncovered t-set gains weight 1 per move). Variants by environment variable:
  plain annealing (`WLS_SA`), breakout weighting (`WLS_WMODE=2`), random-walk noise. `WLS_DEBUG=1` recounts coverage
  from the blocks every 100k moves and checks every predicted weighted delta against the actual one: both held.
- `search/orbit_sa.c` — annealing over unions of orbits of a cyclic permutation group plus free blocks.
- Calibration against April 2026 LJCR records (20–25 CPU s each, one seed):

  | cell | record | result |
  |---|---|---|
  | C(9,4,3) | 25 | found 25 |
  | C(10,5,4), C(12,6,4), C(14,7,4), C(13,5,4) | 51, 41, 44, 157 | found record + 2 |
  | C(20,8,4) | 93 | found 93 |
  | C(22,7,3) | 59 | found 59 (7 s) |
  | C(19,9,4) | 48 | found 48 |
  | C(15,6,4) | 117 | not covered at 119 (44 left) |
  | C(16,6,4) | 152 | shrink reached 178 only |
  | C(17,6,4) | 188 | not covered at 230 (WLS); annealing covers 230, not 192 |
  | C(19,7,4) | 151 | not covered at 155 |
  | C(31,10,4) | 242 (live) | ~1,400 of 31,465 4-sets uncovered at 260 |

  So the program is usable where a block holds many t-sets and v is small, and useless where k − t ≤ 2 or v ≈ 30. Orbit
  annealing under Z_17 and Z_15+1 did worse than plain search on C(17,6,4) and C(16,6,4).

## 4. Runs

All in WSL under `~/rec-covering-designs/`, `nice -n 19`, two jobs at a time, each under a time limit. WSL showed 4 CPUs
with a load of 8–8.5 from other agents, so each job got about half a CPU.

1. Sweep of the 173 cells, 25 CPU s each, target = smallest value seen − 1. Stopped after 10 cells, because at half a CPU
   per job it would have taken over two hours and the first cells (small t = 3, near-optimal lottery cells) all missed:
   best remaining uncovered counts 1–15 (`results/sweep1.txt`).
2. Focused WLS runs, 120 CPU s each, on eight cells with a known value from 26–27 Dec (live table or the 107-cell
   release); six finished before I stopped the batch to try exact orbit search. See section 5.
3. Orbit search under a cyclic group Z_p (p = 13, 17 or 19, with fixed points), designs made only of full orbits:
   - `search/orbit_sat.py`: "at most m orbits?" as SAT (Glucose 4.2 with an incremental totalizer), 90–120 s a call;
   - `search/orbit_ls.py`: weighted local search on orbits (set cover over t-orbits), 8 minutes wall each.
   Small checks worked: no Z_9-invariant C(9,4,3) with ≤ 3 orbits (UNSAT, instant); Z_13 gives C(13,5,4) with 169 blocks
   (record 157); no Z_17-invariant C(17,12,7) with ≤ 3 full orbits, i.e. ≤ 51 blocks (UNSAT, 58 s), which says nothing
   about 52–61. At the bounds that matter every SAT call timed out (C(17,12,7) ≤ 4 orbits of 13; C(18,12,8) ≤ 11 of 17;
   C(19,12,8) ≤ 18 of 19; C(17,10,7) ≤ 17 of 17; C(17,8,5) ≤ 13 of 17). Orbit local search reached C(18,12,8) = 272
   (record 197) and C(20,12,7) = 323 (record 178) before I stopped it. A first version of `orbit_ls.py` reused a stale
   list of uncovered t-orbits and "found" covers of C(17,8,5) down to 17 blocks; the checker refused all three I gave it
   (510 to 5,236 of 6,188 5-sets uncovered), the bug was fixed, and those files are kept apart in WSL
   (`osat/bad_ls_bug/`), not in this folder.
4. Two longer WLS runs (300 CPU s) on the two sweep cells that ended one t-set short: C(18,9,3) at 15 and C(19,8,3) at 26.
   See section 5.
5. Sweep of 18 t = 4 cells (v 18–22, k 8–11), 60 CPU s each, seed 5 (`results/t4_sweep.txt`). See section 5.

## 5. Results

None of the runs produced a cover at its target. `results/sweep1.txt` and `results/focused.txt` hold the raw lines.

| cell | target (smallest value seen − 1) | CPU s | uncovered t-sets left (best) | of |
|---|---|---|---|---|
| 10 small t = 3 cells, v 16–19 (sweep) | record − 1 | 25 each | 1–15 | — |
| C(26,12,5) | 170 (live 171, 26 Dec) | 120 | 2,786 | 65,780 |
| C(19,12,8) | 354 (live 355, 27 Dec) | 120 | 1,676 | 75,582 |
| C(20,8,5) | 396 (107-cell release 397; live 408) | 120 | 1,250 | 15,504 |
| C(24,16,6) | 46 (107-cell release 47) | 120 | 1,333 | 134,596 |
| C(23,15,6) | 54 (107-cell release 55) | 120 | 1,115 | 100,947 |
| C(17,12,7) | 61 (107-cell release 62) | 120 | 145 | 19,448 |
| C(26,12,5), shrink from 230 | — | 150 | could not cover even 230 (400 left) | 65,780 |
| C(18,9,3) (record 16 since 1997, lower bound 14) | 15 | 300 | 1 (10.4 M moves) | 816 |
| C(19,8,3) (record 27 since 2000, lower bound 24) | 26 | 300 | 1 (16.9 M moves) | 969 |
| 18 cells, t = 4, v 18–22, k 8–11 (run 5) | smallest value seen − 1 | 60 each | 2–134; closest C(18,8,4) at 65 (2 left), C(19,8,4) at 83 and C(19,9,4) at 47 (3 left) | — |
| orbit search, Z_17 / Z_19 (section 4, run 3) | record − 1 | 90–480 | SAT undecided at every useful bound; local search 272 vs 197, 323 vs 178 | — |

Reading: on mid-size cells my program is not close. On large-k cells it made only 85–140 moves a second (C(24,16,6), C(23,15,6);
each move scores C(k−1,t−1) subsets per candidate swap with no incremental cache, and adds weight to every uncovered
set), so two CPU minutes were nothing; on C(20,8,5) it made about 10,800 a second and still ended 1,250 short. A cover was produced only at calibration (`designs/calibration/`, four covers equal to April 2026
records, all accepted by the checker). Those are reproductions of known values, not results.

"One t-set short" on C(18,9,3) and C(19,8,3) held for 300 CPU s and millions of moves. That is what a search sees
when the record may well be optimal; it is not evidence of a nearby improvement.

Against the written probabilities: neither the 8% event nor the 3% event (run 5) happened.

Harness check run afterwards: `python evidence.py front "covering design"` (run about 05:15 by the WSL clock) says **fast**: 88 records since
27 Nov and five live GitHub tables, one changed today and one built on GPU-parallel weighted local search. It would have
said in a minute what section 1 took 40 minutes to find (STUCK 4b).

## 5b. What would be needed to have a real chance here

- Start from the best known designs and shrink them (how most December search records were made). Needs a sanctioned way
  to read designs (STUCK 3).
- A tuned engine with incremental move scores (the published `wls2` or equivalent) and group-orbit search, run for hours
  per cell, not minutes.
- A dated snapshot of the live table and of the big December datasets before choosing cells, so that a hit can be called
  "smaller than anything found in X, Y, Z".
- Or a different target: the field has moved to exact values and lower bounds (DRAT and Lean certificates appeared for
  dozens of small cells in December), and to lottery designs C(v,k,t,m), which the same teams are now working on.

## 6. Checker

`checker/check_cover.py v k t FILE [B]`, written from the definition and sharing no code with the search:
every line has exactly k distinct integers in 1..v (anything else is refused), the claimed block count must match, and
every t-subset of {1..v} must lie in a block — checked three ways: the union of all blocks' t-subsets has C(v,t)
elements; a walk through all t-subsets of {1..v} finds each in that union; and, when affordable, a bitmask scan of the
blocks for each t-subset. It refuses `python -O`.

`checker/test_checker.sh` corrupts a valid cover 15 ways (block removed with the count adjusted, a block replaced by
another, points 0 or v+1, a repeated point, short and long blocks, non-numeric and negative tokens, wrong count, wrong t,
empty file, `python -O`). On the 59-block C(22,7,3) cover: 16 of 16 passed (the original accepted, every corruption refused).

No result was reviewed by a mathematician. A cover the checker accepts is evidence for exactly what it tests: that every
t-subset is covered by a file with that many blocks.

## 7. Files

- `checker/check_cover.py`, `checker/test_checker.sh` — the independent checker and its corruption test.
- `search/wls.c` (weighted local search, with annealing / breakout / noise / debug variants), `search/orbit_sa.c`
  (cyclic-orbit annealing), `search/orbit_sat.py` (fewest full orbits by SAT), `search/orbit_maxsat.py` (same by RC2;
  too slow), `search/orbit_ls.py` (orbit-level local search), `search/sweep.sh`, `search/batch2.sh`,
  `search/osat_jobs.txt` (runners), `search/rk_test.c` (rank/unrank self-test).
- `tools/` — parsers for the LJCR JSON and the archived April 2026 table page, merge and candidate scripts.
- `data/ljcr_2026-04.tsv` — the LJCR table as of 21 April 2026 (archived page of 23 April 2026), v k t size bold-flag.
- `data/live_2day_vkt.tsv` — the live latest-improvements page, plain (v,k,t) rows of 26–27 Dec, read 03:42 EST 27 Dec.
- `data/orbit107_cells.tsv`, `data/jack_cells.tsv` — cell lists from the 107-cell Zenodo release (27 Dec) and a 749-cell
  GitHub release (2 Dec), numbers only.
- `designs/calibration/` — four calibration covers equal to known values (not records).
- `results/` — raw outputs: `sweep1.txt`, `focused.txt`, `near_miss.txt`, `t4_sweep.txt` (+ `t4_cells.txt`), `orbit/` (SAT and orbit local-search logs).

Not saved: the LJCR JSON's contributor names, third-party READMEs, any PDF or archive. Nothing was submitted anywhere.
