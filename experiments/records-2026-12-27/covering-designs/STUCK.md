# STUCK — covering designs, 27 December 2026

One entry per place the work got stuck. Stage, what blocked, what would have unblocked, whether the harness has it.

## 1. Choosing a target: the live table cannot be read (finding prior art)

- **What blocked.** The task names `ljcr.dmgordon.org/cover/table.html`. That host no longer resolves (DNS). Gordon's site
  (`dmgordon.org`) says the covering-design data are frozen and points to Giovanni Acerbi's `coveringrepository.com`,
  which imported LJCR to the end of March 2026 and tracks everything since.
  - On that site, the value for one cell can only be looked up through an ASP.NET search form (POST with view state).
    Submitting a form needs the user's approval under the session rules, and as a subagent I cannot ask. I did not submit it.
  - The page that a plain GET returns lists only the latest 500 improvements. At 03:42 EST on 27 Dec that was **two days**
    (26–27 Dec, 376 plain (v,k,t) rows, 314 distinct cells).
  - After about six GETs the site started answering **403** (Cloudflare). Per-cell history pages had answered with a
    Cloudflare challenge from the first request. I left the site alone after the first 403.
- **Consequence.** For any cell not improved in those two days, the live value is unknown to me: anything between the
  April 2026 LJCR value and today's. Some 4,000+ improvements were made between April and 25 December (see entry 2).
- **What would unblock.** A dated snapshot of the live table, read by the user or with the user's approval to submit the
  search form (or to use its CSV export, also a form post), stored in the repository with its date.
- **Harness.** Lacks a "frontier snapshot" step for record tables: who holds the table, how it can be read, the date of
  the copy in use. `atlas-data/records/survey.py` covers OEIS-style records only.

## 2. Prior art is a flood, and the largest claim set is inside a 392 MB zip (finding prior art)

- **What blocked.** Topic-word searches found about 150 Zenodo records and 25+ GitHub repositories on covering designs
  from Nov–Dec 2026, most AI-assisted. The largest is one Zenodo dataset (v2.0, 26 Dec): **3,708 cells** claimed below
  the live table across t = 2..8, v < 100. Its per-cell list (`records.csv`) is inside `covering-designs-records.zip`
  (392 MB). Zenodo's preview of the zip refuses ("Too many files inside the ZIP file"). Downloading it is a download that
  needs approval.
  - A second release published the same morning (107 cells, v 16–35, t 4–8, group-orbit local search) withdrew 20 of its
    127 cells within hours, because others had published equal or smaller covers. That is the novelty problem in one line.
- **Consequence.** Any candidate of mine could be matched or beaten by a design in that zip, and I cannot tell.
- **What would unblock.** User approval to download that `records.csv` (or the zip, kept outside the repository), or a
  per-cell index published by its authors.
- **Harness.** `evidence.py` searches GitHub and Zenodo by words. It has no notion of "the claim list is inside an archive
  attached to the record", and no rule for when a big dataset may be fetched as prior art.

## 3. The best known designs are not readable, and the December records were made by shrinking them (a missing fact / tool)

- **What blocked.** Most December search records start from the best known design and shrink it with weighted local
  search ("all covers were obtained by shrinking existing covers"). The task allows reading a design from its page.
  - LJCR's `show_cover.php` pages are gone with the host. The Wayback Machine has some of them (e.g. C(31,10,4), snapshot of
    30 March 2023, i.e. the 255-block design, not today's 242), but its CDX index was "temporarily offline" during the run.
  - `coveringrepository.com` downloads need a subscription for most cells and the site now answers 403.
  - The final LJCR archive's designs (`covers.json`, 4.2 GB on Zenodo) are a download.
- **Consequence.** Only from-scratch search was possible, which is not how this table is being moved.
- **What would unblock.** A sanctioned way to read one design as text (an archived page that is current), or the user's
  approval to fetch specific designs.
- **Harness.** No such path. It also lacks a reusable library of design solvers (see entry 4).

## 4. My search engine is far behind the tuned tools now in use (a missing tool)

- **What blocked.** I wrote a weighted local search (`search/wls.c`, from the published description of van Staden's
  method, not his code) and an orbit annealer for cyclic groups (`search/orbit_sa.c`). Calibrated on known records:
  - competent where blocks hold many t-sets (k ≥ t+3, v ≤ ~24): it reached the April 2026 records C(20,8,4)=93,
    C(22,7,3)=59 and C(19,9,4)=48 within 20 CPU seconds each;
  - far off where k−t ≤ 2 or v ≈ 30: C(17,6,4) not covered with 230 blocks (record 188); C(31,10,4) left ~1,400 4-sets
    uncovered with 260 blocks (live record 242). Plain annealing and the breakout variant did no better. Orbit annealing
    under cyclic groups was worse than plain search on C(16,6,4) and C(17,6,4).
  - Bookkeeping and move deltas were verified by a debug mode (recount from scratch; predicted vs actual weighted delta).
- **What would unblock.** Reusing a published, tuned implementation (van Staden's `wls2` is public) instead of a
  three-hour rewrite, and starting from the best known designs (entry 3).
- **Harness.** Has pysat (CaDiCaL, RC2) but no ILP solver, no design-specific solvers, no group library (sympy is not
  installed in WSL, so no permutation groups beyond what one writes by hand).

## 4b. The saturation signal was visible in 15 minutes, and nothing told me to stop (choosing a target)

- **What blocked.** Within the first quarter hour the pages showed 376 improvements in two days on the live table, ~150
  Zenodo records and 25+ GitHub repositories in six weeks, a 3,708-cell dataset dated the day before, and a 107-cell
  release dated that morning. A table being mined at that rate by teams with tuned tools, starting from the best designs,
  is not a place where a three-hour from-scratch attempt can win; my own calibration then confirmed it (C(26,12,5) left
  2,786 of 65,780 5-sets uncovered at 170 blocks, against a live 171; C(19,12,8) left 1,676 at 354 against 355).
- **What would have unblocked.** A rule that measures a table's recent improvement rate and recent claim count during the
  prior-art step, and redirects the budget (to a different table, to exact values or lower bounds, or to building a
  shared frontier snapshot) when the rate is high.
- **Harness.** Half of it exists now. `evidence.front` (CLAUDE.md, dated 27 Dec, which I had not used) answered
  `python evidence.py front "covering design"` (about 05:15) in about a minute: **fast**, 88 records since 27 Nov, five live
  tables on GitHub (one changed today, one "GPU-parallel weighted local search"). Run first, it would have told me what
  took me 40 minutes of reading. Two gaps remain: (a) nothing turns "fast" into a decision (another table, exact values,
  lower bounds), so a record agent still spends its budget after reading it; (b) the list is noisy: 6 of the 12 dated
  items shown were unrelated (physics-commons issues, a social-media data set, aircraft design), because "covering" and
  "design" match apart.

## 4c. Exact search on orbits: the solver tooling stalls before the mathematics does (a missing tool)

- **What blocked.** For designs invariant under a prescribed cyclic group, "fewest blocks" is a weighted set cover on
  orbits. Three walls in a row:
  - pysat's RC2 (MaxSAT) did not finish a 99-variable, 55-clause instance (C(13,5,4) under Z_13) in 110 s: core-guided
    MaxSAT is a poor fit for set cover;
  - pysat's CaDiCaL cannot be interrupted (`clear_interrupt` raises NotImplementedError), so I switched to Glucose.
    CLAUDE.md's Gotchas already record this (use `conf_budget` slices); I had not read that line, which is dated today;
  - no ILP solver (checked about 05:17: no highspy, PuLP, OR-Tools, python-mip, SCIP, cvxpy, scipy, nor cbc/glpsol/highs binaries, in WSL or in Windows Python) and no PB encodings (`python-sat[pb]` missing), so weighted
    objectives (orbits of unequal size) had to be avoided by using only full orbits.
  With Glucose and an incremental totalizer the decision question "≤ m orbits?" was answered for small cases (no
  Z_17-invariant C(17,12,7) cover with ≤ 3 orbits: UNSAT in 58 s), but at the bounds that would beat a record the calls
  timed out after 90–120 s.
- **What would have unblocked.** An ILP solver (HiGHS or CBC) in WSL, which is the standard tool for set cover with a few
  thousand columns; `python-sat[pb]`.
- **Harness.** CLAUDE.md promises pysat for "covering systems, designs"; for designs an ILP solver is the missing piece.

## 5. Compute: 4 virtual CPUs shared by many agents (compute)

- **What blocked.** WSL reports `nproc` = 4, not 12, and the load average was 8–8.5 from other agents' jobs. At `nice 19`
  each of my two jobs got about 47% of a CPU. `wls` counts CPU time, so a 25 s run took about 50 s of wall time, and the
  173-cell sweep took about twice its planned time.
- **What would unblock.** A per-agent CPU budget that the machine can actually honour, or a `.wslconfig` with more
  processors.
- **Harness.** RULES.md says "the 12-core machine"; WSL sees 4.

## 6. A background job in WSL dies when the `wsl -e` call returns (tooling)

- **What blocked.** `nohup … &` inside `wsl -e bash -lc '…'` was killed when the call returned; the first sweep never ran.
  Running the WSL command itself as a background tool call worked.
- **Harness.** Worth one line in RULES.md for every agent that runs long jobs in WSL.
