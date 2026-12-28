# What the main session re-checked (27 December 2026)

Each agent's claims, checked again by the main session after the agent finished. A claim counts only if it survives here.

## Collatz (`collatz/`)

The agent claims no new mathematics, and nothing below changes that.

- **Krasikov–Lagarias certificates, re-run in a clean folder** (`~/verify-kl` in WSL, copied from `collatz/kl/`):
  - The 24 certificates for k = 2..12 pass `klcheck.py`: CERT-OK at the lower lambda and INF-OK at lambda + 1e-7, for every k.
  - So do the 3 certificates against KL's printed values (k = 2, 3, 10).
  - `test_klcheck.py` refuses 12 of 12 damaged or forged copies, `python -O` included.
  - The certificates for k = 13 are in the folder and passed in the agent's own log. I did not re-run them.
  - **The certificates for k = 14..17 are not in the folder.** `SHA256SUMS` lists those for k = 14..16, but the files stay in WSL
    `~/rec-collatz`. So the table's k = 14..17 rows rest on the agent's log only.
- **The slip in KL's Table 2 at k = 2, derived by hand** (`$S/kl2.py`, standard library only, not the agent's code):
  - With the agent's transcription of the LP at k = 2, the minimum is forced to be c_5. Feasibility is then exactly
    lam^6 <= 1 + lam^(a+1) + lam^(a+2), with a = log2 3.
  - Bisection gives lambda_2 = 1.3534000936. So 1.3534000 is feasible, while 1.3534001 and KL's printed 1.3534010 are not.
  - This agrees with the agent's certificates. It checks the arithmetic, not the agent's reading of the paper: I used their
    transcription of the LP.
  - Two-sided KL certificates were already published elsewhere (Zenodo 25252515, dpalmqvist/kollatz), so this slip may be known.
    It changes no theorem.
- **Not re-checked by me:**
  - the 128-bit brute-force scan at 2^71, which takes 385 s on a core the other agents are using;
  - the reading of the Lean statement on the ProofAtlas page.
- **The search rule was broken.** Some queries named authors (STUCK 10). They are surnames of published authors, used as method names,
  so nothing private left the machine. It still broke RULES.md.

**Verdict.** It replicates and audits published work, and every certificate I re-ran holds. Nothing is new. The useful output is
MAP.md and STUCK.md.

## Covering arrays (`covering-arrays/`)

- **CA(313; 3, 32, 5)** (`arrays/CA_313_3_32_5.txt`): my own check (`$S/myca.py`, written without reading the agent's checker) finds
  every one of the C(32,3) = 4,960 column triples covered by all 125 symbol triples. **VALID.**
- It beats covering-arrays.org (349) and the RMScopies construction (324). The agent says the ca-tools table
  (github chrispbsmolen/ca-tools) has listed CA(290; 3, 32, 5) since 30 Nov 2026. I have not opened that table myself. Either way
  the agent reports no record, and I report none.
- The UNSAT verdicts for starter searches have no proof file, so they are solver claims only.
- **Correction to RULES.md:** WSL sees 4 cores (`nproc`), not 12. Load stood at 5 to 7 while four agents ran.

**Verdict.** The array is valid but is no record. The finding is about where record tables live.

## Erdős (`erdos/`)

### #854: F(46) ≥ 658 and F(47) ≥ 682. The witnesses hold. Novelty is not established.

F(k) is the least even g that is not a gap between consecutive integers coprime to p_k#, OEIS A389839. I re-read the
definition on the problem page (`erdos/forum/854.page.txt`).

- **My own checker** (`$S/my854.py`) is written from that definition and reads neither of the agent's checkers. For each
  line (k, g, x) it checks:
  - 1 ≤ x and x + g ≤ P − 1;
  - gcd(x, P) = gcd(x + g, P) = 1;
  - gcd(x + i, P) > 1 for every 0 < i < g;
  - every even g up to the bound has a line.

  Both chains pass: every even g in [2, 656] at 199# and every even g in [2, 680] at 211#. A copy with one x shifted by 2
  is refused, and so is a copy with one g missing.
- **Upper side** (OEIS A048670, read today): the maximal gaps are a(45) = 642, a(46) = 660 and a(47) = 686. A maximal gap
  occurs, and no larger gap does. So:
  - **F(46) is 658 or 662.** It is 662 exactly when gap 658 occurs at 199#.
  - F(47) is 682, 684 or 688.
- **Prior art, searched by me today:**
  - the public package's README (github davidbp87-droid/erdos-854-primorial-gaps, last push 2026-12-26 17:17 UTC). It
    claims F(46) ≥ 636 and F(47) ≥ 658, and says gaps 636 and 642 at k = 46 and 658 and 660 at k = 47 were not found.
  - `evidence.py front` on four wordings. It came back unchecked, because GitHub's repository search hit its rate limit.
    It listed 141 items from the last 30 days.
  - the 23 GitHub registry items on #854 (lefttosolve2/open-math-agents). All of them are about part (ii), asymptotic,
    or are Lean reductions. None gives a value at k = 46 or 47.
  - Zenodo by topic words. The "Primorial Gap Certificates" release 21897424 (Aug 2026) is for level 50, which does not
    bound level 46 (gaps lift upward only). The 854 preprints 24738870, 24767092, 24767144 and 24767192 are asymptotic.
  - two web searches. tharunekam/math-work PR #428 is about level 10,070 and above. primereboot.pages.dev gives no values.
  - OEIS A389839: 11 terms, k ≤ 12, last changed 2025-12-23.
  - **Not found anywhere:** "ProjectForty2" and the "Erdős Frontier Atlas", the README's sources for F(45) ≥ 634. Also
    not found: the erdosproblemaday.com submissions for #854. **Not searched:** Ziller's and Gerbicz's unpublished
    tables.
- **Lean:** I re-ran `Chain46.lean` and `Chain47.lean` with `lake env lean` in WSL `~/formal`. Both exit 0 with no error and no
  `sorry`, in 8 s and 7 s. `#print axioms` says gap_656, gap_680 and primesK_spec depend on no axioms. That covers the cells
  636..656 and 658..680 only. The step from witnesses to "F(k) ≥ …" is not formalized.
- **Verdict.** The witnesses are valid by an independent check. They beat the newest public bound that I found, by 22 at
  k = 46 and by 24 at k = 47. Calling them new needs the sources above that were not found or not searched.

### #854, round 2: F(46) = 662, assuming only that no gap at 199# reaches 662 (A048670(46) = 660, published)

- Gap 658 at 199# was found by the agent's own local search (`lsgap.c`), seed 102, in 107 CPU-seconds. Six runs had
  missed it: three of ours of 120 s each, and three by others. It passes my checker and Lean (`lean/Gap658_46.lean`, no
  axioms).
- Gap 660, the maximal gap, was then found by starting the same search from the 658 witness (`lswarm.c`, seed 7, 173 s).
  Three cold runs had missed it. It passes my checker and Lean (`lean/Gap660_46.lean`, 73 s, no axioms).
- With the chain 2..656, every even g ≤ 660 now has a witness of ours. A048670(46) = 660 rules out any gap ≥ 662.
  So F(46) = 662. Details, assumptions and prior-art searches: `erdos/e854/F46.md`.
- **What did not work:** a SAT repair of the local search's near-solutions, and CaDiCaL on small-prime cubes, at
  200,000 conflicts and about 17 s a cube, undecided. More seeds of the plain search did work. Its time to solution
  varies by more than 10× across seeds near the maximal gap, so many short seeds beat a few long runs.

### #854 at 211#: gap 684 occurs, so gap 682 alone decides F(47)

- Gap 684 at 211# was found by a cold seed of `lsgap.c` (seed 4003, 200 s). It passes my checker and Lean
  (`lean/Gap684_47.lean`, 88 s, no axioms).
- With every even g ≤ 680 (the chain), 684 (ours) and 686 (the published maximal gap, A048670(47)), F(47) is 682 if gap
  682 does not occur, and 688 if it does.
- Gap 682 missed 8 warm-start seeds from the 680 witness, 2 more from the 684 witness and 4 cold seeds (14 runs), all 300 s,
  each ending with one offset uncovered. Gap 686 (known to occur) missed its one warm-start run, so a miss proves little.
  At 197#, gap 634 missed 8 warm-start seeds. Those cells may not exist: the Atlas, as cited in a public README, lists
  634–640 at 197# without an example.

### #393

Reproduces A388302 for n ≤ 41. The public frontier is n = 505, so nothing is new here.

## Covering designs (`covering-designs/`): no improvement, so there is nothing to verify as a record

- Its calibration designs, C(9,4,3) = 25, C(20,8,4) = 93, C(22,7,3) = 59 and C(19,9,4) = 48, cover every t-set by my own
  checker (`$S/mycover.py`, written from the definition). These reproduce known values. They are not records.
- No target cell was reached. The searches got within 1 to 2,786 uncovered t-sets.
- STUCK, in short:
  - the live La Jolla table could not be read (form POST, 403s, Cloudflare);
  - a 3,708-cell claim set from 26 Dec sits inside a 392 MB Zenodo zip, which needs download approval;
  - `front` said "fast" (88 records, 5 live tables), but nothing turned that into a decision to stop;
  - there is no ILP solver.

## Arcs (`arcs/`): four lower bounds above the best values found, valid by my own checker

An (n, r)-arc in PG(2, q) is a set of n points with no line meeting it in more than r points; m_r(2, q) is the largest n.

| cell | found | best value found elsewhere (the agent's sources, spot-checked by me) | file |
|---|---|---|---|
| m_14(2,23) | 293 | 291, Braun 2019 Table 3 | `found/q23_r14_n293_*.txt` |
| m_17(2,23) | 362 | 361, same table | `found/q23_r17_n362_*_s5.txt` |
| m_18(2,23) | 388 | 387, same table | `found/q23_r18_n388_*.txt` |
| m_17(2,29) | 454 | 453, Dospayev, Zenodo 25132303 (v1.6, 12 Dec), improving Daskalov's 452 | `found/q29_r17_n454_*_s1.txt` |

- **My checker** (`arcs/tools/myarc_verify.py`, from the definition, prime q, every one of the q²+q+1 lines counted) accepts all
  four. It refuses a copy with one extra point (15 on a line), a point repeated as a multiple, and the zero triple.
- **Prior art, spot-checks of my own today:**
  - `evidence.py front` on three wordings: fast, 83 records, live tables for q = 11, 13 and 17, none for q = 23 or 29;
  - topic searches on GitHub and Zenodo for PG(2,23) and PG(2,29): only Dospayev's dataset and repository;
  - that repository's README (last push 13 Dec) lists no q = 23 entry for r = 14, 17 or 18, and none above 453 for q = 29,
    r = 17.

  The agent also read Braun 2019 and 2021, Daskalov 2024/25 and all seven Dospayev versions. I did not re-read those tables
  myself.
- **28 Dec, re-read by me:** Braun 2019 Table 3 (arXiv HTML v2) lists 291, 361, 387 for q = 23 and 452 for q = 29, r = 17;
  Braun 2021 lists no q = 23 value; Dospayev's Zenodo v1.6 (latest) gives m_17(2,29) >= 453 and for q = 23 only (195,10).
- **Published** on the user's OK to github.com/nkudeba/christmas-2026-result, commit c73e5d1 (`arcs-q23-q29/`), with F(46) = 662
  (`erdos-854/`, all 330 cells now also in core Lean, six files, no axioms).
- **Not checked:** Google Scholar citing lists and MinT. Nobody has reviewed these; they are lower bounds by explicit
  construction, so a valid file is the whole proof of the bound, provided the table values are as cited.
