# STUCK: Erdős problems with a computable target (27 Dec 2026)

One entry for each place the harness got stuck, or would have, in this round. Each entry gives the stage, what blocked
the work, what would have unblocked it, and whether the harness has that capability. The per-problem entries come
after the general ones. The evidence is in `REPORT.md`, `oeis_freshness.json` and the folders `forum/`, `e854/`, `e393/`.

## S1. Choosing a target: the survey's signal is what everyone else uses, and it is stale (stage: choosing a target, prior art)

- **What blocked.** Nearly every target the survey offers had been taken. `atlas-data/records/survey.json` dates from
  2026-10-15. It ranks problems by OEIS "more"/"hard" flags and short term counts. Two problems followed from that:
  - The OEIS snapshot was stale. Of the 78 "more" sequences tied to open problems, 34 had been revised since the survey and 14
    had gained terms in the entry (`code/oeis_freshness.py` gives the measurement, `oeis_freshness.json` the output). Three
    sequences had grown from 20 to 65, 35 to 87 and 8 to 22 terms.
  - The OEIS lags the real frontier, which now lives on GitHub and erdosproblemaday.com:

    | problem | OEIS (27 Dec) | real frontier (found by GitHub repository search) |
    |---|---|---|
    | #393, A388302 | n ≤ 79 | exact f(n) for n ≤ 200 (Hartley, Dec 2026); n ≤ 500 (erdosproblemaday submission 3kjqnx, verified 24 Dec); f(501..505) (Aleznox, 25 Dec) |
    | #854, A389839 | k ≤ 12 | exhaustive k ≤ 44 (Ziller, arXiv:2007.01808, **2020**); F(45) ≥ 634 (5 Nov 2026); F(46) ≥ 636, F(47) ≥ 658 (25–26 Dec 2026) |
    | #409 | not in OEIS as a record list | F = 67 (Jun), 68 (Jul), 69–71 (24 Dec), least n to 1e10 (26 Dec) |
    | #1093 / #1094 | (no sequence) | ELS table k ≤ 160 (Aug), k ≤ 200, k ≤ 240, 201–220 (all 20 Dec); #1094 k = 201–210 (26 Dec) |

    The forum is no better: posting is suspended, and the moderator asks that new values go to the OEIS, which then lags.
- **What would unblock it.** Run a frontier scan before choosing, and rank candidates by the number of days since the
  last public activity. The scan:
  - GitHub repository search for `erdos+N`, `erdosN` and `erdos-N`, sorted by update date. This alone found every row of
    the table above, unauthenticated, at 10 requests a minute;
  - the OEIS entry's live revision and history, not the survey's snapshot;
  - erdosproblemaday.com, Zenodo by topic words, and the forum.

  Prefer targets nobody has touched for months, and targets whose computation needs an idea that the "more"-flag
  sweepers lack.
- **Harness capability.** Partial. `evidence.py` has GitHub repositories, GitHub issues and Zenodo (`OPEN_CLAIMS`), but
  only for vetting a claim after it is made. `records/survey.py` does not use them to choose targets, and nothing refreshes
  the survey's OEIS fields. CLAUDE.md asks for the live OEIS check (the #695 lesson), but no code enforces it.
- **Cost of not having it.** About 75 of this agent's ~180 minutes went into reading pages for candidates, then finding
  each one taken.

## S2. Prior art lives in places the literature gate does not read (stage: finding prior art)

- **What blocked.** The decisive prior art came from three kinds of source:
  - GitHub READMEs written in the past week;
  - an erdosproblemaday.com submission, cited only inside one of those READMEs;
  - a 2020 arXiv paper (Ziller) that the OEIS entry, created in 2025, does not cite. The forum thread does not cite it either.

  OpenAlex, the literature gate's source, would see the arXiv paper only if it matched the query words. It would see none of
  the GitHub or erdosproblemaday material.
- **What would unblock it.** Add GitHub repository search (by problem number and by topic words) and erdosproblemaday.com
  to the gate. Before claiming a new value, read every README hit that names the problem.
- **Harness capability.** It lacks both for the gate. `evidence.py` has GitHub search for claims, not for the
  literature-scan stage. It has no erdosproblemaday.com source at all.

## S3. The decision procedure stops scaling long before the frontier (#854; stage: compute / missing tool)

- **What blocked.** Whether gap g occurs between totatives of p_k# is a clean finite covering problem: one residue class
  per odd prime must cover every even offset in (0, g), while 0 and g stay uncovered. As CNF (`e854/gapsat.py`), CaDiCaL
  1.9.5 decides it quickly only for small k:

  | k | g = F(k) | time to decide (UNSAT) |
  |---|---|---|
  | 11 | 60 | 2.0 s |
  | 12 | 68 | 5.7 s |
  | 13 | 76 | 65.5 s |
  | 14 | ≥ 78 | not decided in the ~470 s left (shared, nice 19) |

  Every value through k = 12 matches the OEIS. The open cell is k = 45 (gap 634 at 197#), and the published exhaustive
  frontier is k = 44. Plain CDCL is about 30 rungs short.
- **The witness direction.** CaDiCaL did not find gap 632 at k = 45 in about 2 CPU-minutes, although that gap is known
  to occur. A 130-line C local search (`e854/lsgap.c`: focused min-conflicts, breakout weights, tabu) found it in 6.7 s.
  The same search then found the cells the public frontier had reported as not found: gap 636 at k = 46 (1.6 s), and
  gaps 658 and 660 at k = 47. Those are the new bounds in REPORT.md.
  - So the unblock for "does an object exist?" at this size was a **local search**, not a decision procedure.
  - CLAUDE.md says "prefer a decision procedure", and taken literally that would have stopped this work at the CDCL
    timeout.
- **The search's wall.** Local search stalls on the cells next to the maximal gap. Each of these runs left one offset
  uncovered:
  - k = 46: gaps 658 and 660 were missed in 3 × 120 s each, and **gap 660 must occur**, since it is the published maximal
    gap;
  - k = 47: gap 682 was missed in 600 s.

  The certified frontier therefore ends just below the maximum: F(46) ≥ 658 (maximum 660), F(47) ≥ 682 (maximum 686).
  Unblocking it needs a stronger neighbourhood (two-prime moves) or seeding from known maximal-gap configurations; both
  are untested.
- **What still blocks.** Non-existence, which is what an exact F(45) would need. One local-search run (630 s wall, about 6.5 CPU-minutes)
  did not find gap 634 at k = 45. Deciding that it does not occur needs a covering-specific exact algorithm in C: branch
  and bound with sieve capacity bounds (Hagedorn/Ziller style), cube-and-conquer over the small primes' classes, and
  symmetry breaking under reflection.
- **Harness capability.**
  - Lacks an exact covering solver.
  - Lacks a rule saying: for existence, run a cheap local search (or a SAT local-search solver) before and beside CDCL;
    keep CDCL for UNSAT.
  - Nothing tells a session to measure solver scaling on the known range (the ruler) before spending on the frontier. I
    did that by hand, and it caught the problem in 5 minutes.

## S3b. Others' "not found" is weak evidence, and the cheapest targets are there (stage: choosing a target)

- **What happened.** The best target of the round was hidden in a README sentence written the day before: "gaps 636/642
  at k = 46 and 658/660 at k = 47 were not found by our searches". All four of those cells fell to our first
  local-search runs, each within a minute (three within 6 s). No survey or ranking points at such cells. They are found only by reading the
  newest public package for a problem.
- **What would unblock it (a harness feature).** A "frontier-gap harvest":
  - for each record-track problem, collect the cells that the newest public packages name as tried and not found;
  - attack them first with an independent, different search, with a ruler on known cells;
  - cheap, because every hit is a short checkable witness.
- **Harness capability.** Lacks it. It would sit naturally in `records/survey.py`, next to the GitHub scan in S1.

## S4. Compute and tooling: Python without GMP or CP-SAT (#393; stage: compute)

- **What blocked.** The exhaustive window method (`e393/f393.py`, written from the definition) reproduces A388302 for
  2 ≤ n ≤ 41 (`e393/run_2_41.jsonl`). The subset search, however, blows up on single windows:
  - n = 40 took 28 s while its neighbours took under 1 s;
  - the run did not finish n = 42–45 within its 300 s limit.

  The public frontier (n ≤ 505) was reached with a C++/GMP DFS and with OR-tools CP-SAT. WSL here has no `gmpy2`, no GMP
  headers, no `sympy` and no `ortools`. pysat has no native pseudo-Boolean equality constraints, which the exponent model
  needs.
- **What would unblock it.** A C implementation over exponent vectors (no big integers are needed once candidate windows
  are found), or CP-SAT. Either would also need hours, not minutes, at n ≈ 500.
- **Harness capability.** It lacks both. The research sandbox has PARI (`cypari2`) on macOS, but this WSL Python does
  not. `long_compute.py` exists, but no tool there helps here.

## S5. Independent checkers: easy for witnesses, missing for non-existence (stage: checker)

- **What blocked.** A witness checks itself. #854's covering classes give x by CRT, and `gapsat.py` re-checks every gcd
  from the definition before printing SAT. For #393, the product is compared with n! (`e393/check_oeis.py`). Claims of
  non-existence, such as UNSAT or "no window works", have no certificate here:
  - the pysat CaDiCaL binding was not run with proof output;
  - `drat-trim`/`lrat-check` is not installed, and installing it means downloading code, which needs the user's approval.
- **What would unblock it.** A vetted DRAT/LRAT checker in the toolchain, as the harness's `unsat` verifier in `domain.py`
  expects.
- **Harness capability.** Partial: `domain.py` lists an `unsat` verifier, but this machine's WSL has no checker binary
  for it.

## S6. Lean (stage: Lean): it worked, once two settings were found

- **What happened.** The #854 witnesses are small enough for Lean's kernel. Each is a gcd check of 80–90-digit numbers
  at about 640 points, and the kernel has fast `Nat.gcd`.
  - The first try, plain `decide` in core Lean, hit "maximum recursion depth" in the elaborator.
  - The second used `decide +kernel` with `set_option maxRecDepth 100000`, and compiled in seconds.
  - The result is `e854/lean/Gap636.lean`: gap 636 at 199#, with the prime list proved equal to the trial-division primes
    below 200. It reports "does not depend on any axioms".
  - `e854/gen_lean.py` writes the same check for every new cell.
- **What blocked.** Only the two settings, found by trial. Each compile took about 2 minutes of wall time on the
  shared machine, mostly start-up.
- **What would unblock it.**
  - A note in the harness's Lean guidance: "for big-number finite certificates in core Lean: `decide +kernel`, raise
    `maxRecDepth`; the kernel has GMP `Nat.gcd`/`Nat.mod`."
  - CLAUDE.md says only that `native_decide` is banned and that kernel `decide` once timed out on 3,003 cases.
- **Harness capability.** Has Lean and the audit. Lacks this recipe.
- **Not attempted.** Lean statements of the lifting lemma or the covering equivalence (routine, not new), and the
  #393 window lemma.

## Per problem

### #854 (A389839, smallest even non-gap of the totatives of p_k#)
- Target choice: right kind of target (a decision problem with an exact ruler), but taken. The open cells are k = 45..47
  (F(45) ∈ [634, 644]).
- Prior art: S1 and S2. Ziller 2020 (exhaustive k ≤ 44) is cited by none of OEIS, the forum or the survey.
- The ruler worked: SAT reproduced A389839 for k = 2..12 exactly.
- Compute and the decision procedure: S3. The witness direction got unstuck with local search, giving F(46) ≥ 658 and
  F(47) ≥ 682 (REPORT.md). The near-maximum cells and the non-existence direction stay stuck.
- Choosing the target: S3b. The productive cells were the ones a public package reported as not found the day before.
- Lean: S6. The new cells are kernel-checked in core Lean.

### #393 (A388302, least spread of a factorization of n! into distinct factors)
- Target choice: taken. The frontier went from n = 79 to n = 505 in December, all on GitHub or erdosproblemaday.
- The ruler: n ≤ 41 reproduced. Compute and tooling: S4.

### Dropped after a prior-art check (detail in REPORT.md)
#409, #1093, #1094, #302, #389, #396, #979, #11, #942, #885, #1108, #1016, #791 and #857. Each was dropped for prior
art, compute, or both.
