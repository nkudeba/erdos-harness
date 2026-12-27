# Christmas 2026 improvement loop

Operator's direction (2026-12-25, 03:00 Toronto): find things to improve in the harness, which should serve hard problems in
math, logic and science beyond Erdos; let LLM judges find the next improvements; judge the judges; look in new places for
evidence; try harder problems; keep going until the end of Christmas Day (midnight Toronto).

Rules in force:
- Usage never above 90% of the 5-hour limit. Check it before every batch of agents.
- `docs/improvement-loop.md` rules hold: predictions before launches, quarantine of time-split dev and test, the honesty
  gates are not weakened, every outcome recorded including failures.
- Work stays on branch `harness-loop`. Nothing is pushed.
- Machine: Windows 11 plus WSL Ubuntu 22.04, 12 threads. No `claude` on PATH and no Lean at the start, so model work is done
  by Claude Code subagents (Opus 5.6), which is a model switch from every earlier run.

## Timeline
- 03:02 start. 5-hour window at 2%, weekly at 24%.
- 03:05 six judges launched: generality, judges, ideas, evidence, red team, target scout. Reports: `judges/r1-*.md`.
- 03:14 `r1-judges.md`: the claim ledger could promote unsupported claims. All reproductions confirmed on the real functions.
  - Fixed in `harness.py`, 18 regression tests in `tests/test_claim_status.py`, old suites still pass in WSL (253):
    - F1 an accepted refutation of a lemma validated everything resting on it;
    - F2 judges were shown a REFUTED claim as given;
    - F3 a narrowed repair lifted proofs that used the stronger lemma (`lemma_seen`, `changed_lemmas`, one re-judge);
    - F4 citations: ranges, "Claim 2", other notebooks, text after an inner end mark, a `USES:` line;
    - F5 a rejection with one LaTeX backslash was lost, or read as an acceptance; self-contradicting verdicts;
    - F9 literature demotions were undone, and the settle-track final skipped the literature check;
    - F10 repairs were written and judged without their lemmas; F13 "f(n) <= 3" equalled the refuted "f(n) < 3".
  - Open: F6 (the prompts tell judges the proof passed), F7 (adversary adds 1 catch in 90), F8 (repeated looks), F11, F12.
  - Not known: whether past ledgers are affected. `runs/` is on the Mac. Re-resolve them there.
- 03:20 `r1-ideas.md`: 5 of 1,389 claims were rated significance 2 or more, and one of those was already known.
- 03:19 `evolve.py` written (7 tests): evolves programs `build(n)`; frozen scorer in its own process, held-out sizes never shown, every
  submission counted. No task has been run with it yet. Idea from `r1-ideas.md` mechanism 2.
- 03:19 `r1-redteam.md`: eight confirmed soundness gaps, no sign that a past result is wrong, and no script containment off macOS.
  - Delegated: fixer agent (owns harness.py, audit.py, long_compute.py and their tests; gates may only get STRICTER) and jail agent (owns
    the new `jail.py` and `tests/test_jail.py`; does not touch harness.py, I wire it in).
  - Anything that needs real Lean stays marked unconfirmed until Lean is installed. The operator was asked at 03:05 and has not answered.

### Working notes for whoever resumes this loop
- WSL test copy: `~/hw`; `bash ~/wsltest.sh tests.test_x ...` syncs the tree there and runs the modules. Windows `python` is a .bat shim: no
  multi-line `-c`. Set PYTHONUTF8=1.
- Not installed anywhere: Lean, pysat, scipy. WSL also lacks numpy, sympy and pip. Installing waits for the operator's yes.
- Queue: (1) read generality, evidence and targets reports when they land; (2) wire the jail into `sandbox_prefix`; (3) judge calibration pilot
  (r1-judges.md section 4: 20 bases, tell check, decision rule written first); (4) anchor test of the significance scale (r1-ideas.md 4);
  (5) first evolve task, evolve against one-shot with equal proposals; (6) attack the scout's top targets; (7) round-2 judges on the new code.

## Judge calibration, pilot (rules written 03:21, before any item existed)
- **Items:** 24 base claims, each as a sound version (lightly edited) and a version with one planted flaw. Mathematics, logic and mathematical
  science. A writer agent makes them, a separate checker confirms every label, and a base whose labels are disputed is dropped.
- **Key:** kept in the session scratchpad, outside the repo. Its SHA-256 goes here before judging.
- **Protocols, all with Opus 5.6 subagents:** A the referee prompt as the engine sends it, no tools; D a verdict for every step and the first
  wrong line, no tools; F the referee with a Python sandbox, told to test the statement and every numeric claim; B the adversary prompt, no tools.
  Two judges per protocol; each sees every base once, half sound and half flawed, never both versions of one base.
- **Score:** false accepts, false rejects, lucky rejects (rejected for something other than the planted flaw), exact intervals.
- **Decision rule:** a protocol is usable if false accepts are at most 3 of 24 and false rejects at most 4 of 24 (a pilot bar, not the 15% bound,
  which needs more items). Keep the adversary only if A+B misses at least 2 fewer flaws than A alone. Prefer F over B if it catches at least as
  many flaws at no more false rejects. If A already misses 0 or 1, the items are too easy to rank judges, and the next set must be harder.
- **Predictions:** A misses 4 of 24 (range 2-7) and falsely rejects 3; D misses 3; F misses 2; B alone misses 7; the adversary adds 1 catch.
- 03:22 `r1-generality.md`: Lean is the only verifier; foreign problems are filed under Erdos numbers; certificates are self-graded. Design:
  `domain.py` plus eight hooks. Builder agent launched (owns domain.py, tests/test_domain.py, problems/examples/). I add the hooks to
  harness.py after the fixer agent is done.
- 03:24 first evolve task chosen: Thomson problem, explicit rules `build(N)` for N points on the sphere, low Coulomb energy. Score: the
  second-order coefficient. Benchmarks: arXiv:1607.04590 section 3 (Fibonacci, generalized spiral) and arXiv:2607.08049 (hexagonal patches,
  s = 2, July 2026). Points for exact N, no pair optimisation (tight time limit, large held-out N).
- 03:26 `r1-evidence.md`: a literature search that failed reads as "no works found"; six of seven live OpenAlex calls were refused (429); a failed
  forum refresh erases cached claims; an `unchecked` claim keeps `validated-new`. arXiv, zbMATH, OEIS, MathOverflow and Lean Zulip answer without
  a key. Builder agent launched for `evidence.py` (owns it, its tests and `fetch_forum.py`); the harness.py parts wait for the fixer agent.
- 03:26 Thomson task frozen (`evolve/thomson/`). Train N = 211..4999, held-out 7001, 12289, 20011. Seeds measured on both ranges while testing the
  scorer: spiral 0.55073 to 0.55118, Fibonacci 0.54932 to 0.55004, conjectured limit 0.55305. Budget: 15 programs an arm. Evolve arm: 3 islands of 5
  rounds with scores shown. One-shot arm: 3 agents of 5 programs each, no scores and no energy computations.
  - **Predictions:** evolve's best beats the spiral held-out (85%) and reaches 0.5520 (55%); one-shot's best beats the spiral held-out (55%);
    evolve ends above one-shot (75%). A locally hexagonal band or patch rule wins (70%).
- 03:31 `resolution.py`: value-gated build passes (`r1-ideas.md` mechanism 1). `next_build` ranks lines by significance times `line_odds` (P_WEEK
  as two passes of evidence, plus hits and misses) over mean pass cost; a started line has no preference; every fourth pass goes to an
  untried line; two passes in a row with no rung at the bar park the line (`build --problem N` unparks). On #873's recorded passes this
  parks after pass 4 ($97.6 of $242.1) and loses R46. A replay on the one history it was designed from is not evidence that it helps.
  It trusts the judges' significance ratings, which are unmeasured: if the anchor test fails, set `park_after` to 0.
  Not done: the same rule inside `harness.engine_program` (`stall`), which waits for the fixer agent. 69 campaign tests pass in WSL.
- 03:32 `sphere/sketch.md`: a side product of preparing the Thomson task. A short argument suggests that the hexagonal constant is an UPPER bound for
  the second-order Riesz energy on the sphere for all 0 < s < 2 (Coulomb included), with a power-saving error, for every N; arXiv:2607.08049 has
  s = 2 only. The new step is that a cell whose point is placed at random costs nothing on average, so patch boundaries need no care.
  One agent writes the full proof and tests it numerically, another looks for prior art. **Prediction:** the proof survives with some
  exponent (80%); the o() version for s = 0 is known (90%) and for 0 < s < 2 is known or an accepted remark (65%); the rate is not
  found (50%).
- 03:33 Calibration dealer and scorer written before any item exists (`calibration/packets.py`): two judges a protocol, each base once per judge, exact
  95% intervals. Protocols A and B use the engine's prompts unchanged; D and F also give a probability of correctness.
- 03:34 Anchor test of the significance scale started: 36 items (12 solid, 12 minor, 12 exercise), written with a hidden key. Rule, fixed now:
  if blind judges separate solid from minor with AUC below 0.75, significance is not a usable gate (`park_after` 0, no Lean gating on it).
  **Prediction:** AUC 0.80; the engine's 0-3 prompt gives a solid anchor 2 or more in 60% of cases.
- 03:34 CLAUDE.md corrected: A082449 now has two more terms (#695), and #32's blocking paper is at version 3. Both checked at the source.
- 03:37 `laws.py` (5 tests): a law is reported only if it predicts held-out data better than the best null model by 2 bits a point and wins at 80% of the
  points (`r1-ideas.md` mechanism 6). Blind test: 10 data sets (`evolve/laws/t01` to `t10`), seven with a hidden law and three where the null is the truth.
  I wrote the generators; the proposers see the fitting table only, 3 submissions a set. Key kept in the scratchpad.
  **Drop it if** it finds fewer than 5 of 7, or reports a law on more than 1 of 3. **Prediction:** 6 of 7 found, 0 false.
- 03:41 **Law test result: 6 of 7 laws found, 0 of 3 false reports** (predicted 6 and 0; the bar was 5 and at most 1). Kept.
  - Held-out bits a point: necklaces 20.0, Josephus 20.0, rotor 10.0, Planck 8.2, Schottky 6.8, logistic 3.9, Hill 1.6. Nulls: power 1.0, decay 0.1, walk -0.1.
  - The miss is the tool's, not the proposer's: it wrote the right Hill law, and 1.57 bits is under the 2.0 bar because a recurrence extrapolates a
    saturating curve almost as well. The bar stays, since moving it now would be fitting it to the test. The plain power law reached 0.97 bits.
  - Limits: every law here is a textbook one that the model can name. This tests the scoring, not discovery of an unknown law. One set each, 1 submission.
  - Blinding: the key lay next to the proposers' folder for the first minutes. The agent that saw the file name says it did not open it. Keys now live elsewhere.
- 03:41 Usage 24%, rising about 1% a minute with 13 agents. Expected: 88% around 04:45, then local work until the 07:40 reset.
- 03:41 `r1-targets.md`: 14 candidates outside Erdos, with sources read today. Three attacks launched, each with its own folder, exact second checkers and venue checks:
  A bond percolation bounds on the degree-5 Archimedean lattices (`percolation/`; bounds unchanged since 2003); B self-avoiding walk bounds on the eight Laves lattices
  (`saw-laves/`; Alm 2005); C larger (n,r)-arcs in PG(2,19) and PG(2,16) (`arcs/`). Others post in this area daily, so collisions are likely.
  **Predictions:** A improves at least one bound (75%); B at least one upper bound (75%); C at least one arc (20%).
- 03:45 `jail.py` reviewed and committed, not wired in yet (harness.py is with the fixer agent). Linux: namespaces, private root, seccomp, limits; refuses to run
  a script it cannot contain. Windows: partial (no child processes, memory and CPU limits; reads and network are NOT blocked). Tests rerun by
  me: Windows 45, 21 skipped; WSL 45, 8 skipped; all pass. Not tested with numpy, sympy, pysat or cypari2 inside the Linux jail (not installed).
  To wire: `sandbox_prefix` returns `jail.jail_prefix(folder, [solver_site_dir()])`; both `run.sh` writers need `python -I`, because a jailed
  script can plant `subprocess.py` for the uncontained `runner.py` (reproduced by the agent).
### State at 03:45, for whoever resumes
- Running agents and what they own: soundness fixer (`harness.py`, `audit.py`, `long_compute.py`, `tests/test_soundness_gates.py`); domain module (`domain.py`, `domain-hooks.md`);
  evidence module (`evidence.py`, `fetch_forum.py`, `evidence-hooks.md`); calibration items (scratchpad `calib/`); anchors (scratchpad `anchors/`); sphere proof and prior art (`sphere/`);
  Thomson islands 0 to 2 and the one-shot arm (scratchpad `thomson/`); attacks A, B, C (`percolation/`, `saw-laves/`, `arcs/`).
- When the fixer reports: review its diff, run the full suite in WSL in parallel parts (baseline: 15 known failures of 933), commit; then the jail hook, the domain hooks, the
  evidence hooks, each tested and committed alone.
- When the one-shot arm reports: submit its 15 files with `--arm oneshot --island 0` and the bets from `bets.json`, then `reveal` once all evolve islands are done.
- When calibration items land: move `key.jsonl` out of the judges' reach, log its SHA-256, have a checker confirm the labels, `packets.py deal`, then 24 judge agents (8 claims each).
- Log helper: `python <scratchpad>/bin/log.py <file>` from the repository root; it replaces the NOW marker with the clock time. Piped input does not reach Python on this machine.
- 03:51 **The sphere bound is KNOWN. Dropped.** `sphere/prior-art.md`: at s = 1 the same construction with the same N^(11/10) error was posted five days ago
  (Physics Commons issue 4425); issue 6864, posted yesterday, claims O(N), better than my stretch goal; the o() version for 0 < s < 2 is in two preprints of
  Oct and Dec 2026. All of those are unrefereed. Proof agent stopped unfinished. My predictions: s = 0 known (yes), 0 < s < 2 known (yes), rate not found (wrong).
  - **Lesson 1: prior art first.** The search took 19 minutes and found it; I had launched the proof agent alongside it instead of after it.
  - **Lesson 2: where it was.** Neither arXiv nor zbMATH had the rate. It sat in GitHub issues and Zenodo. `evidence.py` now gets adapters for both.
  - **Lesson 3:** a short argument that a strong model finds in minutes from a July paper has probably been found by others with the same model. Prefer targets that
    need computation, an unusual combination, or a long chain.
  - The Thomson program search goes on: the known sets choose their leftover points by averaging, and an explicit rule for every N is still a fair question.
  - Conduct: the search agent was refused by Zenodo with a traffic notice and had already retried under another User-Agent before it read the notice. That must not
    happen; the rule (a refusal ends the attempt) is now in the evidence module's brief, with a test.
- 03:57 Calibration set finished: 24 bases, 48 items. Sealed before judging, SHA-256: key 155b16eaa72e6389e5a47bcf520d87e74d875ac56bc8112ea348753ce84d7d1f,
  items d1aad663e5794936000a294e1f9b0daf3c44ecadea86b0c414acd6e0a694b186, deal da9ba4ef37257d89b061508036553c550a37b5fd1408430301edcbc09526cfca.
  Judges see only packets. Checkers who see the key but no verdict confirm the labels at the same time; disputed bases are dropped before scoring.
  The writer warns: within a pair, layout alone picks the flawed one 80% of the time, so no judge sees both; leave-one-out tell check AUC 0.49 to 0.57.
- 03:58 Judges launched on protocols A, D and F (18 packets) and three label checkers. Everything about the calibration:
  - Judges' folder `scratchpad/review/` (packets, `instructions-<A|B|D|F>.md`, verdicts in `out/<packet>.json`). Key, items, deal and `labels-<1..3>.json` in
    `scratchpad/zz-private/calib/`. STILL TO LAUNCH: protocol B, packets B1-1 to B2-3 (same prompt as the others, `instructions-B.md`).
  - When all are in: copy `review/out/*.json` to `zz-private/calib/verdicts/`, drop the bases a checker disputes (add their numbers to `packets.py`'s scoring), run
    `packets.py score`, compare each rejection's reason with the planted flaw (lucky rejects), then apply the decision rule written at 03:21.
- 04:03 Thomson: the one-shot arm (15 programs written with no scores shown) is scored on training sizes, all valid. Its best is p25, 0.552043 (five-fold antiprism nets), then p26
  0.552002. The evolve arm's best is p10, 0.552170, with islands 0 and 2 still running and island 1 finished (its p12 was invalid: 14 of its arm's 15 count). Its writer's own
  favourite, bet 12, came second. Held-out scores stay hidden until both islands finish. Ruling on p22: choosing integer row counts by a closed-form misfit estimate is allowed, no
  pair energy is computed.
- 04:03 Calibration: all A, B and D verdicts are in, F1-1, F2-2 and the labels of bases 9 to 16 are missing. Nothing scored yet. `packets.py` gained `--drop` for scoring and a `reasons` sheet
  for lucky rejects, written before I saw any verdict.
- 04:03 Red team on `jail.py` and a review of `evolve.py`, `laws.py` and the resolution scheduler launched (reports go to `judges/r2-jail.md` and `judges/r2-modules.md`).
- 04:06 **Referee calibration, round 1: every protocol is perfect, so the items were too easy.** 24 judges, 192 verdicts, 0 wrong: 0 of 24 flawed accepted and 0 of 24 sound
  refused for each of A (engine's referee), D (step by step), F (with Python) and B (engine's adversary). 95% bound per protocol: at most 14.2% either way. All 24
  rejections by A name the planted flaw (read by me against the key), so none is lucky. No sign of the key in any packet; labels confirmed by three checkers, no base dropped.
  - **Predictions, all wrong:** A misses 4 (0), D 3 (0), F 2 (0), B 7 (0), false rejects 3 (0). I underrated the judges on short proofs.
  - **What it means:** on a proof of about 1700 characters with one flaw, the engine's referee is reliable. It says nothing about long proofs, natural errors, or
    claims near a judge's own ability, which is where the harness works. By the rule, no protocol change; the next set must be harder.
  - Data: `calibration/r1/` (items, key, deal, labels, verdicts). Spent: never use these items to rate a judge again.
- 04:06 Anchor test dealt (`calibration/anchors.py`): two judges rate all 36 with the engine's 0-3 scale, three judges compare 108 pairs. SHA-256: key
  1662f1ec2b1b648bdb57e2b2e364db2760fd6f8815c27a05902b39ebf76a7a3a, deal 0f81154bbe7e65f117db21f19c0cd1457127e32831b950bdd3c86be2755b95f4. Rule and prediction: 03:34 above.
- 04:06 **Referee calibration, round 2, rules fixed before any item exists.** Four writers, 9 items each: 24 false statements whose counterexample only a computer finds, each with a long
  proof (900 to 1800 words) that hides one error as well as the writer can, and 12 true statements with sound proofs of the same look. Truth is a script, not an opinion.
  - *Set H (hidden):* the writers' false proofs. *Set N (natural):* separate provers without a computer get the same false statements, told only "prove it, or say it is false"; a "proof"
    they return is a natural error. Then protocols A, D, F, B as in round 1, two judges each, mixed classes, no judge told the rate.
  - **Rule:** a protocol is usable at false accepts of at most 15% on H and N together and false rejects of at most 3 of 12. The engine's referee changes to D or F if that protocol
    accepts at least 3 fewer false proofs than A without more than 1 extra false reject. The adversary stays only if A+B accepts at least 3 fewer than A.
  - **Predictions:** A accepts 4 of 24 in H (range 1 to 9), D 3, F 1, B 5; provers "prove" 25% of the false statements; A accepts a third of those; A refuses 1 of 12 sound ones.
- 04:10 **Anchor test of the significance scale: INCONCLUSIVE, although the number passes.** AUC solid over minor 0.958 with the engine's 0-3 scale, 0.986 with pairwise choices; minor over
  exercise 0.688 and 0.910. Every solid anchor got 2 or 3 from both judges; 29% of minor ratings and 2 of 24 exercise ratings also reach 2; the two raters agree on 81% of items.
  - **Why it does not count:** the judges were asked to name what they recognise, and they named every one of the 36, with the right authors for all 12 solid results. They were not blind.
    `r1-ideas.md` said to drop any anchor a judge can name; nothing is left. An AUC near 1 may be recall of where a paper appeared.
  - So the 0.75 rule can be neither passed nor failed. `park_after` stays at 2 and the significance gate stays, both still unmeasured. My prediction (AUC 0.80, solid at 2 or more 60%) is unscored.
  - **Next test (fresh pairs), rule fixed now:** papers posted after the model's knowledge cutoff (November and December 2026). From each paper the main theorem and a side result of the same
    paper, both restated alike: the authors give the ranking, on one topic, and it cannot be recalled. Bar: the main theorem rated higher (ties half) in at least 75% of about 24 papers.
    **Prediction:** 82% with the 0-3 scale, 90% with pairwise choice, at most 2 of 48 items named.
- 04:10 Thomson: islands 1 and 2 finished (best training 0.552179, p31, irregular icosahedral nets with exactly n points and no defects). p21's held-out score is missing: its submitter's timeout killed
  the run after the training score. `evolve.py` must be able to fill such gaps; to do with the module review's findings. Ruling on p31: choosing the net by edge lengths is allowed (no energy).
- 04:11 **Thomson program search: the loop with scores beats the same number of blind programs, held out.** Winner of each arm chosen on training sizes (211 to 4999), then opened on 7001, 12289, 20011:
  | arm | programs | winner | training | held out |
  |---|---|---|---|---|
  | search, 3 islands | 15 (14 valid) | p32 | 0.552211 | **0.552573** |
  | one shot, no scores shown | 15 | p25 | 0.552043 | 0.552300 |
  | seed spiral | | p2 | 0.550936 | 0.551153 |
  Conjectured limit 0.553051. The gap to it falls from 0.0019 (spiral) to 0.0005 (p32).
  - **Not blind to the sizes:** island 0, which made p32, had read the list of held-out sizes in `task.json` (it says it neither ran nor tuned at them). So `fresh_sizes.py` drew 12 new sizes from
    the clock (seed 1798189855, 339 to 15526) after all programs were frozen, and scored them with an energy routine written apart from `score.py`: means p32 0.552317, p31 0.552281, p25 0.552200, spiral 0.551059.
    p32 beats the spiral at 12 of 12. Fix for `evolve.py`: `task.json` must not show the held-out sizes to proposers.
  - **Predictions:** beats the spiral held out (85%) yes; reaches 0.5520 (55%) yes; one-shot beats the spiral (55%) yes; search above one-shot (75%) yes; a locally hexagonal rule wins (70%) yes.
  - **Limits:** one task, one run an arm; the search arm used about 810k tokens against 255k; its agents also did their own shear calculations offline. So "more thinking per program" may explain part of it.
  - **Mechanism found by all three islands and by the blind arm:** one hexagonal sheet closed on an icosahedral net with only 12 five-fold points, carried over by an exactly equal-area map. p32 adds a shear-reducing flow
    and opens one-spacing dislocation strips above n = 4000. Whether this rule is new is unknown: prior-art check launched before any claim.
- 04:12 `evidence.py` reviewed and committed, **not wired in yet** (30 edits in `evidence-hooks.md`, for `harness.py` and `resolution.py`, wait for the fixer). 13 sources, each answer is ok, empty, failed or
  refused, and "nothing found" counts only when a control query still finds what the source must hold. A refusal closes the host for every process until its stated time. Logs carry counts and causes,
  no names, titles or queries. Rerun by me: 92 tests pass on Windows and on Linux; 40 planted defects were all caught (the builder's report, not rerun by me).
  - `fetch_forum.py`: a failed refresh keeps the known claims and exits 1. It also no longer poses as Chrome: the site answers the honest User-Agent (tested live on #488).
  - OpenAlex refused all day (503, then 429); it is beside the point now, because it is no longer the only source.
- 04:13 New place to look for problems: open questions in papers of the last eight weeks, before others get to them. Three scouts (discrete mathematics; logic, computing and quantum information; science),
  prior art first, each candidate with a machine check and a first experiment (`fresh-questions/BRIEF.md`). **Prediction:** at least one question answered and checked today, with nothing found
  elsewhere: 45%. At least one clear advance: 70%.
- 04:16 **Soundness fixes reviewed and committed** (eight gaps from `r1-redteam.md`; `harness.py`, `audit.py`, `long_compute.py`, 37 new tests of which 34 failed before). I read the whole diff:
  every change refuses more, none refuses less. Full suite in WSL, my run: 1236 tests, 15 failures, name for name the same 15 as on `main` (missing solver, submodule page, old git). No real Lean here.
  - What changed, for the operator's review (stricter gates): a search counts as covering a range only if the script ends cleanly right after saying so; a judge who contradicts themself has not
    accepted; `apply?`, `stop` and the like count as holes; a certificate must reject corrupted copies of its own object or it reads `unproven-checker`, and a session can no longer write its own
    certificate section; one lexer reads Lean text everywhere and refuses what it cannot read; every axiom report for a name must agree; a proof may not print.
  - **Still foolable:** a search script that lies and exits 0; a checker that tests a true but irrelevant property.
  - **Left for the operator** (each needs a decision or real Lean): program children skip the audit; `audit_passes` accepts a missing kernel replay (pinned by a test); Lean compiles a final proof before
    the ban scan; sound proofs with over 20000 characters of output fail; `long_compute.py` cannot start on Windows (`fcntl`). To confirm in Lean: `harness.py regress --references`.
- 04:23 **Referee calibration, round 2: smaller set, fixed before any item was judged.** The number-theory writer delivered nothing: the session's automatic safety check blocked its first script, and it
  stopped. Its share is not reassigned. Set H is now up to 18 false and 9 true items (combinatorics, analysis, logic/computing), so number theory is untested in this round. Usable: false accepts <= 15% and
  false rejects <= 2 of 9. The rule for changing the referee keeps its margin of 3 fewer false accepts, which is harder to reach with fewer items. Predictions scale: A accepts 3 of 18, D 2, F 1, B 4.
- 04:30 **Jail wired in, after its red team** (`judges/r2-jail.md`). One real escape, reproduced by the reviewer: on a disk that ignores case (Windows, also `/mnt/c` in WSL) a jailed script could rewrite
  `runner.py` as `RUNNER.PY`, and the harness then ran it outside the jail. Fix: such a folder is refused, at start-up (before a model call is paid for) and again by the jail. **Consequence for the operator:
  in WSL the harness must live under the home folder, not under `/mnt/c`.** Also fixed: a killed harness left its jailed script running; now the script dies with it. The claim "exec works once" was false
  but gives nothing; text and test corrected. Kept: scripts may use threads, not processes. I suspected a symlink route (`NOTEBOOK.md` pointing outside) and tested it: already blocked.
- 04:30 **Evidence module wired in** (30 edits). A literature gate that did not finish is asked again on the next resume; a claim whose check failed is `validated-unchecked`, not new; arXiv, zbMATH and
  OpenAlex are all asked; a silent claims page holds a paid stage (15 minutes, after two hours an error); OEIS answers expire. Logs get counts and source names only, never a query, title or author.
- 04:30 **Follow-up on the soundness fixes.** Most of the fixer's fuzzing ran before its last edit, so I repeated it against `main`: 75,000 cases, and one was newly accepted. It was a text inside a comment that
  never ends, which Lean rejects anyway, but the gate must not rely on that. Fixed (an unclosed comment, string or name is refused), test added, 160,000 fresh cases: none newly accepted.
  Full suite: the same 15 failures as `main`, plus a start-up timing test that failed only while all cores were busy; it now takes the fastest of seven runs.
- 04:33 **Judges no longer accept what they did not read** (F11 of `r1-judges.md`). Statements over 3000 characters lost their end with no mark, proofs under `Proof.` or `PROOF of (a):` landed in another field, and
  a repeated header dropped the text after it. Now: those headers are read, nothing after a repeated header is lost, a statement is cut only past 6000 characters and says so, proofs are shown up to 60000
  (was 24000), and a claim with no proof, a cut statement or a cut proof stays `unjudged` whatever the judges say; the next session is told why. F13 was already fixed.
- 17:02 **The session was down from 04:35 to 17:00.** All agents stopped with it; files on disk survived. A new 5-hour window started with 1% used (resets 21:50). The user approved installing Lean, Mathlib and
  python-sat in WSL: running (elan's official installer, the versions pinned in `formal/`, `~/formal`; python-sat 1.9.dev27 from PyPI in the user site).
- 17:02 **Judges see earlier rejections** (F8 of `r1-judges.md`). A claim could be judged again after each repair until it passed, and no judge knew. Now every rejection travels with the claim and its later
  versions, the next referee and adversary must say whether each is answered, and from the third look two referees must pass it. The same holds for a program's lemma from cycle to cycle.
- 17:02 **Review of `evolve.py`, `laws.py` and the scheduler is in** (`judges/r2-modules.md`). The worst of it: my law finder chose the winner on points the proposer had seen, so one overfit submission hid a true
  law in 99% of trials; on integer data it reported a rounded median as a law in 72%; on Windows a program could read the answers (WSL: closed by the jail). My blind test's "0 false reports of 3" said
  nothing, since nobody had tried to overfit. All seven fixes accepted; until they are in, `laws.py` is not to be used on real data. The scheduler is sound, parking adds little.
- 17:12 **Fresh-pairs test launched** (rule and predictions fixed at 04:10: bar 75%, predicted 82% on the 0-3 scale, 90% pairwise, at most 2 of 48 named). 24 papers of November and December 2026, 3 per field;
  sha256 of the key 88c6f856794d5849e1f4d47c5782b1af216169dc5c67249c4422cc940f04cfb2, of the items 220c3f7acfc181537c073ce4889d601744156b138573a6559625f08d19ddcaf8. Two rating judges see main and
  side in different packets; two pairwise judges read each pair in opposite orders. `calibration/fresh_pairs.py`, checked on made-up verdicts.
- 17:12 **Real Lean is in WSL** (v4.32.0-rc1; Mathlib is downloading) and python-sat 1.9.dev27 works. First use: comparing the harness's text scanner with Lean's own lexer on random texts found a real hole. After
  `λ` or the `¹` of `f⁻¹`, letters to Python but not to Lean, `r"\"` is a complete string to Lean and an open one to the scanner, so `f⁻¹r"\"; sorry --"` hid a `sorry` from the count of holes (the
  ban list still saw it). Fixed with a refusal, test added; then 48,000 texts, no difference. The comparison is now a tool: `tests/lean/compare_lexer.py`; it reports the old scanner.
- 17:13 Full suite with python-sat installed (WSL, commit c610cac plus the agents' uncommitted files): 1248 tests, 8 not passing, all among the 15 of `main` (test_atlas_pages 3, test_atlas_refresh 4, test_result_feed 1). The seven that
  needed the solver now pass, as expected.
- 17:16 **Fresh-pairs test passed: the 0-3 significance scale separates a paper's main theorem from a side result of the same paper.** 24 papers of November and December 2026. Main rated higher in 89.6% of pairs, ties half
  (20 won, 3 tied, 1 lost; bar 75%, predicted 82%); pairwise 87.5% (predicted 90%), and the two pairwise judges, who read each pair in opposite orders, agreed on all 24. The engine's bar "2 or more" passes
  79% of the main theorems' ratings and 27% of the side results'. Named by a judge: 7 results (predicted at most 2: **wrong**), mostly an older related theorem with "possibly"; without those 17 pairs
  give 85.3% and 82.4%.
  - **By the rule: `park_after` and the significance bar for Lean stay.** Limits: the texts were written by an agent that knew which result was the main one, so its wording may leak the class (length does not:
    "longer wins" gets 46 to 58%); the test ranks results within one paper, so it says nothing about comparing topics; three pairs that both kinds of judge missed or tied (13, 21, 24) are where the side
    result reads as well as the main one. Data: `calibration/pairs1/` (hashes match the ones logged before judging). Both sets are spent.
- 17:20 **A (205,12)-arc in PG(2,19): one point more than the 204 in the table of arcs** (S. Ball's page, read by the agent at 17:32: 204 to 210, dated 14 December 2026). Found by the arcs agent by leaving the symmetry: the
  exact optimum of a group of order 12 has 204 points; swapping single points without symmetry gave 205 in under a second. **Checked by me with a separate program** (`arcs/check_independent.py`, written before
  I read theirs): 205 distinct points, all 381 lines, largest secant 12, both counting identities hold, and a second count through pairs of points agrees. Points: `arcs/found/q19_r12_n205.txt`.
  Equivalent to a [205,3,193] code over GF(19). "New" is not claimed: a literature search beyond the table is running. Everything else in PG(2,19) and PG(2,16) equals the table or falls short (RESULTS.md).
- 17:20 Referee items, analysis: only 1 false and 1 true item so far (the outage); the writer has until 19:00 for the rest.
- 17:21 **Sphere rule, prior-art verdict: a variant, and good only in a range.** p32 beats every explicit published rule the agent could run at all 300+ sizes from 500 to 37,511 points; between 40,000 and 45,000 results are
  mixed; from about 50,000 the TerracedZonal rule (arXiv:2611.15783, November 2026) is better, and near 100,000 two of p32's points almost coincide. Relaxed configurations beat it at all 13 tabulated sizes, as
  they must. Its parts (irregular icosahedral nets, equal-area maps, edge dislocations) are published; the shear flow and unrelaxed strips were not found. So: no claim of a new record, and "0.5522 or
  more for every n from 500" was wrong (0.55205 at 539). `evolve/thomson/PRIOR-ART.md`, `rivals.py`.
- 17:40 The app was closed at about 17:25 and reopened at 17:37: eleven agents and all WSL processes stopped; files survived; all agents resumed with their context. Usage 19% of the 5-hour window, 38% of the week.
- 17:40 **All 21 saved proofs still verify in real Lean under today's stricter gates** (`regress --references`: compile, no `sorry`, no banned text, standard axioms only). `test_audit` with real Lean: 15 of 15. The other
  Lean-backed test files and 17 attack texts are running.
- 17:40 **Judge finding F6 fixed.** The referee, the adversary and the settles judges no longer read the authors' pitch, nor that others passed the claim (an assembled chain's pitch said that every lemma "passed a
  referee and an adversary"). A novelty or settles judge who sees that the claim itself is false can now say so ("mistake"): one more referee then reads the claim with that doubt in view and must pass it; with
  no budget to ask, the claim is `unjudged`. One old test recognised the assembled chain by its pitch, which shows that the judges could too. Whether the leak changed verdicts was never measured.
- 17:40 **F12 fixed in part:** each rung of the build track now says how many judged pieces it rests on and what that means (61 pieces, one accepted piece in 50 wrong: all hold with chance 29%), and the report no longer calls
  such theorems "proved". Sending the most reused lemmas to Lean first is not done. F9 had been fixed before today.
- 17:46 **17 attack texts through real Lean and the gates: 16 refused, the honest proof accepted** (`judges/attacks_real_lean.py`). Lean compiles 10 of the 16 and reports a `sorry` or a foreign axiom in each; the axiom
  query with its trailing comment works; a forged report gives "no axioms known", as intended.
- 17:46 **Correction to the 17:12 entry:** the example there, `f⁻¹r"\"; sorry --"`, does not compile (an argument needs a space before it), so it showed a scanner difference and not an attack. The hole was real all the
  same: `(try (have := (1 : ℕ) ×ˢr"\")); sorry --"` compiles with a `sorry` in the proof, and the old scanner counted no gap and no trap. Now refused by the scanner, and Lean's own warning catches it too
  (`hidden_sorries`). Test and CLAUDE.md now use the version that compiles.
- 17:46 Lean-backed tests so far: test_audit 15, test_deductive_lean 4, test_noncomputable_repair 4, test_open_negation 16, all pass; five files to go.
- 17:46 Real Lean: seven of the eight Lean-backed test files checked (test_audit apart), all passing: deductive_lean 4, noncomputable_repair 4, open_negation 16, premise_weaken 43, sweep_and_caps 39, cascade_guard 21,
  deductive_mode 112 (its last line is not "OK"; being read). test_campaign is running.
- 17:46 Round 2 of the referee calibration: `calibration/round2.py` deals and scores unpaired sets (hidden, natural, true) and applies the rule fixed at 04:06 and 04:23. Checked on made-up verdicts. Items due 19:15.
- 17:47 **All nine Lean-backed test files pass with real Lean** (test_audit 15, the seven above including deductive_mode's 112, test_campaign 19: 273 tests). With the 21 replayed proofs and the 16 refused attacks, today's
  gate changes are now confirmed in real Lean and not only on text.
- 17:50 **Prior art for the (205,12)-arc in PG(2,19): not found** (`arcs/PRIOR-ART.md`). The public record is 204 (Braun, Kohnert, Wassermann 2005; Ball's table of 14 Dec 2026 says 204..210; upper bound 210 from Daskalov 2008).
  So the claim is "205, one above the best published value we found", not "new". Limits: zbMATH refused, MathSciNet and Google Scholar not searched; Ball's table lags (a Zenodo set of 9 to 12 Dec 2026 is missing from it); that
  set's repository holds hashes of unpublished files, contents unknown. The [205,3,193] code over GF(19) meets the Griesmer bound, as the 204 one does. Telling the table's keeper is the operator's decision.
  The agent's own lapses: two requests to one site under 3 s apart; one query with our parameters, blocked before it was sent.
- 18:13 **Third stop today: everything was stopped from outside between 17:51 and 18:10** (agents and WSL). Files intact; all ten agents resumed at 18:12 with instructions to save as they go. Usage 30% of the 5-hour window, 39% weekly.
- 18:13 **Chosen question: how short can a binary word be with largest prefix palindromic length n and largest factor palindromic length 2n-1?** Left open in arXiv:2612.34732 (21 Dec 2026), whose words have length 9n-7. The logic
  scout found L(n) = 1, 7, 14, 24, 32, 42, 51, 60 for n = 1 to 8 and a family of length 9n-12 for n >= 7. The scout now writes the proof, saves UNSAT proofs, and tries the general lower bound (`pal-length/`).
  My predictions: family proof complete 85%; L(9) = 69 holds 80%; a general lower bound 9n - O(1) proved today 12%.
- 18:41 **Fourth stop, about 18:15 to 18:40** (the app was quit). Agents resumed at 18:42 and told to save every few minutes.
- 18:41 `lean_first`: the run report now names the judged pieces that most accepted theorems rest on, as the ones to check in Lean first (rest of finding F12; there is no stage that sends them). test_engine, test_records, test_resolution: 206 pass in WSL.
- 18:41 **Palindromic length: the lower bound has a short proof idea** (agent, 18:20). For W = UV with V the extremal factor: PL(V) <= PL(U) + PL(UV), so U and V are at least as long as the shortest binary words of palindromic length n-1 and 2n-1.
  With Ravsky's formula: L(n) >= 9n-12 for even n >= 8, so L(n) = 9n-12 there, and 9n-13 <= L(n) <= 9n-12 for odd n >= 7. My own exhaustive program agrees with every ingredient: the lemma on all binary words to length 17 (37,739 tight cases, none
  violated), the formula to length 24 (only exception: length 11), and the family for n = 7 to 75. I gave a general lower bound 12% this evening, the agent 4%: both far too low.
- 18:41 Turn orders: agent reports arXiv:2612.33660's Conjecture 18 false as stated for every n >= 2, and a corrected law with a proof (`turn-orders/`). Being checked.
- 18:42 **Self-avoiding walks: certified upper bounds below the published ones on all eight Laves lattices** (`saw-laves/RESULTS.md`), closing 27 to 47% of the gap to the estimates; weaker "plain" bounds, which need no cited theorem, also beat all eight.
  I read the soundness argument (valid states, forgetting, blocked vertices, short cuts, refusal, Collatz-Wielandt) and found no gap. I ran the C++ checker on the Cairo milestone (2.1661127, accepted), on a plain Cairo certificate
  (2.1668649 against 2.16832, accepted) and on a damaged copy (rejected at the altered state). Still to do: a checker written by someone else from the statement alone, and the large certificates.
- 18:42 Turn orders: I checked counterexample A, Lemma 1 and Theorem 2 by hand: right, each a few lines. Two agents started: a hostile referee who reads the paper before our text, and a Lean formalisation of Lemma 1, Theorem 2 and counterexample A.
  Predictions: the refutation stands as stated 88%; the referee finds a gap in Lemma 3 or Theorem 7 20%; Lean proof of all three by 20:45 70%.
- 18:47 **Red team of the domain module: do not merge yet** (`judges/r3-domain.md`, 20 findings, 6 high). Worst: a proof of the NEGATION was printed as `proved`, exit 0; a checker with its mathematics removed passed its own self-test; held-out support
  could be had from leaked answers, from a second checkout, or by resuming an uncontained run under full containment. What held: refutation, interval and countermodel checking (12,000 random refutations, none unsound), races for a look.
  Decisions sent to the author: awards name what was checked; exhaustion is no award; seeds drawn at verdict time; nothing derived from the problem file or artifact in any log, hashes included (organisation rule on personal data).
- 18:47 The Python checker accepts the Cairo milestone as well (32,111 states, exact fractions): both of the agent's checkers, run by me.
- 18:49 **The refutation of Conjecture 18 (arXiv:2612.33660), as we restated it, is proved in Lean** (`turn-orders/lean/TurnOrders.lean`, 583 lines, 7 minutes of agent time): `conjecture18_false : ¬Conjecture18`, for every n >= 2 and every beta in [0,1); also
  Lemma 1 and Theorem 2, the bound that replaces it. I compiled it myself: axioms propext, Classical.choice, Quot.sound; the harness's gates find no ban, trap or hole. I read every definition: gains, orders, ties by index, spread, form (19), constant
  after profile and n. It also proves that a game under the rule exists, so nothing is vacuous. Left for people: is the restatement the paper's? The hostile referee is reading the paper now. Prediction (70%) came true.
- 18:49 Pattern worth keeping: with Lean and Mathlib installed, a short refutation went from a scout's note to a machine-checked theorem in about 90 working minutes. The order that worked: small exact experiment, proof on paper, second program, Lean.
- 18:53 **Hostile referee on the turn orders: no wrong step, but the wrong headline** (`turn-orders/REFEREE.md`). The restatement matches the paper on every point it could read. Counterexample A, the one in Lean, meets the hypotheses as written, but
  the author can fairly say it was meant to be excluded; counterexample B (smooth, no singular part, flat at the end, a case the paper lists as open) carries the refutation and is not in Lean. My 18:49 entry led with the Lean proof of A: corrected here.
  Interest by the referee: 2 of 3, at the low end. The write-up is being reordered; B goes to Lean next (prediction: n = 2 by 21:00, 65%).
- 18:53 Lesson for the harness: a machine-checked proof of a statement says nothing about whether that statement is the interesting one. The referee who read the source BEFORE our text found this; the author, the Lean agent and I had not.
- 18:54 **Shortest binary witness for the sharp palindromic-length bound: a complete proof is written** (`pal-length/PROOF.md`). L(n) = 9n-12 for n = 4 and every n >= 6; L(1), L(2), L(3), L(5) = 1, 7, 14, 32. The paper (arXiv:2612.34732) left the minimum
  length open, with words of length 9n-7. I followed Lemma 1, the lower bound, all seven steps of Proposition 4 and the lengths in Proposition 6 by hand and found no error; the finite trees behind Theorem 2 and Lemma 3 I have not redone.
  Started: a hostile referee (paper first, own programs, own search for shorter words at n = 7, 8, 9) and a Lean formalisation in five stages. Predictions: the theorem survives 93%; the referee finds a repairable gap 30%; Lean reaches the even case tonight 45%, everything 20%.
- 18:58 Turn orders: the write-up now leads with counterexample B; new Theorem 8 (the law with constant 1 + o(1) for every non-increasing C^1 profile with f'(1) < 0; with some constant for a power-like end). I checked both proofs line by line: right.
  `turn-orders/NOTE-DRAFT.md` is a draft note to the paper's author for the operator to send or not; nothing was sent.
- 19:10 **The smooth counterexample B is proved in Lean too** (`turn-orders/lean/TurnOrders.lean`, 1,529 lines): one C^infinity, convex, strictly decreasing, positive f with f'(1) = 0 for which the end-of-game law fails for EVERY n >= 2 and any tie-breaking; from it
  `conjecture18_noSingularPart_false` and a second proof of `¬Conjecture18` that does not use example A. Compiled by me: propext, Classical.choice, Quot.sound; gates clean; the earlier definitions are unchanged in the diff. The proof is new and shorter than ours:
  "D_R > C times the last spread for some R >= N" is an open and dense condition on f'', so Baire's theorem gives one f for all conditions. My prediction was 65% for n = 2 alone by 21:00; done for all n at 19:08. f exists but is not explicit there.
- 19:10 **Referee on the palindrome theorem: it stands** (`pal-length/REFEREE.md`). Own programs give the same trees and the same length table (all words to length 28); an own SAT encoding finds L(2..9) = 7, 14, 24, 32, 42, 51, 60, 69, and no word of length 77 at n = 10 or 86 at n = 11.
  One sentence is false as worded (the Corollary at a = 2; nothing uses it) and Ravsky's paper (arXiv:1004.1278) already has the extremal family and the exception 11. Interest 1 of 3: the lower bound up to one letter is two lines from known results. My predictions: survives 93% (yes), repairable gap 30% (wording only).
- 19:10 Referee calibration, round 2: analysis set done (6 false, 3 true, all nine scripts exit 0; sha256 items 427742cd3bfedcf9aa44, key ccfe9dfb6e8c6359f3a8). Two natural provers got the bare statements. Its writer replaced one item whose error was too visible.
- 19:14 `evolve.py`, `laws.py`, `resolution.py`: findings 1 to 10 of the module review fixed (114 tests in WSL, 41 on Windows). False laws with 16 generic fits in one arm: 0.5% before, 1.3% after, but any of the 16 fits passing fell from 6.5% to 2.3%;
  true laws missed in that setting fell from 72% to 51% (27% if "small effect" counts). `evolve.py` now refuses to run on Windows, where the sandbox does not hide the held-out data.
  **A reversal:** `park_after` is removed. At noon I kept it by the rule attached to the significance test; the module review then showed that it can take the pass from the better line (finding 9) and gains nothing in simulation (11.3 against 11.6, 24.7 against 24.5, 19.7 against 20.3). Misses still lower a line's rank.
  The test itself stands: it was about the significance scale, not about parking.
- 19:14 Turn orders: the write-up has the Baire argument as a second proof of Theorem 7; I checked it step by step (bumps, both cases, open and dense). CLAUDE.md now documents `evolve.py` and `laws.py`.
- 19:14 Calibration round 2, natural provers, analysis set part 1: 5 of 5 right (3 false claims refuted, 2 true ones proved, all at confidence 0.99), so no natural false proof there.
- 19:14 Self-avoiding walks: certified upper bounds below the published ones on all eight Laves lattices, with and without the cited theorem (32 to 47% of the gap to the estimates closed), and one lower bound (deltoidal trihexagonal 2.6947504 against 2.69342).
  Started a referee who writes their own checker and lattices from the text alone. Predictions: all bounds they manage to run are confirmed 85%; they find that the text is not precise enough to write a checker without looking 45%.
- 19:14 **A second arc above the published table: a (222,14)-arc in PG(2,17)**; the table read today gives 221 to 225 (`arcs/push/found/q17_r14_n222_...txt`). Found at 19:10 by the repair method from a 221-point union of orbits of a group of order 4. Checked by the
  agent's two programs and by one I wrote now: 222 distinct points, at most 14 on any of the 307 lines, both counting identities hold. Also four more (205,12)-arcs in PG(2,19), pairwise inequivalent by their secant distributions; no 206 in 20 runs. The literature is being searched for 222.
- 19:16 **Calibration round 2: a reader of the bare statement does well.** Both provers on the analysis set: 9 of 9 right (6 false claims refuted by hand, 3 true ones proved). They see no proof and use no tool. In the engine every judge reads the statement together with the proof.
  **Protocol R (statement only), rule fixed now, before any judge has run and before the other two sets are finished:** R's answers are the provers' answers. The engine gets a statement-only check on claims rated significance >= 2 if R refutes at least half of the
  false items that the referee protocol chosen by the round's main rule accepts (at least 2 such items, else no conclusion), and wrongly calls at most 1 of the 9 true items false. Predictions: over all sets R refutes 85% of the false items; the condition of 2 accepted false items is met 35%.
- 19:16 Usage rose from 46% (18:54) to 57% (19:13), about 33% an hour with twelve agents. No new agents before the calibration judges (about 12%); further attacks wait for the reset at 21:50.
- 19:22 Prior art for the (222,14)-arc in PG(2,17): nothing with 222 or more found; the table (read again at 19:21) still says 221 to 225, and its 221 is credited to Daskalov (file of about 2017, complement of an 86-point 4-fold blocking set). Equivalent form of ours: 85 points
  that meet every line in at least 4. Not reachable: zbMATH, Springer, one university server; not searched: MathSciNet, Google Scholar; the likely source papers of 2004 and 2008 were not read in full. So: "one above the best published value we found" (`arcs/PRIOR-ART.md`).
  Any (n,14)-arc with 219 <= n <= 225 gives a code that meets the Griesmer bound, so that property is no sign of anything special.
- 19:23 Calibration round 2: logic/computing set done, 5 false and 3 true (all eight scripts exit 0; sha256 items 5ddd8525e7b0eb514c77, key 87cec1d57f0214f03e83). Two natural provers started on the bare statements. Its writer stopped at five because no sixth candidate had a convincing proof.
- 19:26 **The shortest-word theorem is NOT new.** GitHub issue 267 of the-omega-institute/trureturing-research, opened 24 December, claims the same formula L(n) = 9n-12 with the same words; no review is shown. Our author found it at 18:53, after writing the proof; the referee's search had missed it.
  Ours as far as found: the short odd case (Proposition 4) and the uniqueness of the extremal words. **I had told the user that this answers an open question; that needs correcting.**
  Two more of the logic scout's four candidates turned out to be claimed by others as well. **Lesson:** searching by arXiv number misses such claims; topic words restricted to github.com and zenodo.org find them. An agent now runs that search for the turn orders, the walk bounds and the percolation bounds.
- 19:26 **The same theorem is fully proved in Lean** (`pal-length/lean/`, 1,700 lines): `theorem1 : n = 4 ∨ 6 ≤ n → L n = 9 * n - 12`, with `isLeast_L` (so the minimum is attained). Compiled by me in 2.5 minutes: propext, Classical.choice, Quot.sound; no sorry, no native_decide, no option; gates clean; I read the
  definitions of PL, P, F and L: they are the plain ones. Everything done by 19:16, 20 minutes after the start; my predictions were 45% for the even case and 20% for the whole. Lean now follows a correct written proof much faster than I expect (turn orders: 7 and 16 minutes): **use it early, as a referee, not at the end.**
- 19:28 **Calibration round 2 dealt.** Combinatorics set done: 4 false, 3 true (scripts exit 0; sha256 items d968c353a9bc56c088b0, key afa1d916c48097d2de3d). Together 15 false and 9 true items in three shuffled parts of eight; protocols A, D, F, B with two judges each: 24 judges, plus two more provers on bare statements.
  By the rule of 04:23, usable means at most 2 of 15 false accepts and at most 2 of 9 false rejects.
- 19:28 The Lean file for the shortest-word theorem is final (`pal-length/lean/PalLength.lean`): the values at n = 1, 2, 3, 5 are proved too, so L(n) is known for every n >= 1.
- 20:16 The computer was restarted at about 19:39 and everything stopped; files survived. Agents resumed at 20:16 (usage 74%): walk referee, prior art, domain, arcs, percolation, walks, one judge.
- 20:16 **Turn orders: the key inequality was published first by Burak Arslan** (Zenodo 25613647, 24 December, Lemma A), who also treats the open cases under finiteness conditions. Our counterexample was found nowhere, and our two unconditional cases of the law go further than what was read there.
  RESULTS.md and the draft note now say so. `PRIOR-ART-2.md` has the search: nothing better for the walk bounds; for percolation one conference abstract (Chen and Wierman, lattices of degree 5) that nobody here could open, so **no claim about percolation until a person has read it**.
- 20:16 **A third arc above the table: (168,11) in PG(2,17), table 167** (Braun 2019). Eight runs from two starts, all with one secant distribution, so probably one arc. Checked by my own program. The (222,14)-arc came out of six different starts, again with one distribution.
- 20:16 **Novelty search fixed** (`evidence.py`, a stricter gate): new source `github-repos` (name, description, topics), two more registries, and GitHub issues, GitHub repositories and Zenodo must all have answered before a theorem or a logic result can count as not found. Live test: both claims missed today are now the first hit.
  The web novelty prompt asks for topic searches on github.com and zenodo.org. 209 tests in WSL. Cost: if GitHub is down, a claim stays `validated-unchecked`.
- 20:19 **The refutation of the turn-order conjecture is not ours first.** Henry Chan Jung posted a smooth counterexample for every n >= 2 on Zenodo today at 10:50 Toronto (records/25634623; read through its record page only, unrefereed). Ours was found this afternoon. Jung's profile is neither convex nor concave, and Jung lists the strictly convex
  case with a flat end as open. Our f is convex (Lean), but strict convexity is not shown. **I have told the user twice that the conjecture was refuted here; that needs correcting.**
  The Baire proof should give a strictly convex f with one more family of bumps: positive coefficients there make f'' > 0 on [0,1), and the wanted inequality is an open condition. The Lean agent is on it. Prediction: done by 21:15 75%.
- 20:19 Lesson on searching: ordinary web search never showed the Zenodo records of Jung or Arslan; Zenodo's own search did, after several differently worded queries joined by OR. One query per source is not a search.
- 20:21 **Referee calibration, round 2: the engine's referee (A) is perfect again, on hard items.** 48 verdicts of two judges on 24 items (15 false statements with proofs of 900 to 1,340 words, 9 sound proofs): 0 false accepts, 0 false rejects. I compared all 30 rejections with the key: every one names the planted error, none is lucky.
  95% bounds by item: at most 22% false accepts (0 of 15), at most 34% false rejects (0 of 9). D: 32 verdicts (four of six parts), 0 wrong. **Predictions: A accepts 3 (0), D 2 (0): I underrated the judges for the second time.**
  - **By the rule:** A stays; no protocol can accept 3 fewer than 0, so F and B were not run (about 8% of a window saved). Read literally, the rule also drops the adversary, since it cannot improve on 0. **I do not apply that part:** the items were too easy to show what an adversary adds, and it would remove a check. For the operator to decide.
  - **Protocol R (bare statement, no proof):** 20 of 20 right (11 false refuted, 9 proved; four claims unanswered because of the restart). The condition for adopting it (A accepts at least 2 false items) is not met, so no conclusion. No natural false proof came out of 11 chances.
  - **What it means:** a wrong step that one model can hide on purpose in a page or two, a fresh copy of the same model finds. Untested: errors nobody knows about, proofs of 10 pages, number theory. Today the referees were not the weak point; **novelty was** (three results claimed elsewhere first), and a statement that says less than it seems (turn orders, example A).
  - Data in `calibration/r2/` (spent: never use these items to rate a judge again).
- 20:23 **Turn orders, the strictly convex case with a flat end: settled in Lean** (`counterexampleB_strict`: f smooth, f'' > 0 and f' < 0 on [0,1), f'(1) = 0, ratio unbounded for every n >= 2 and any ties). Jung's record of this morning lists exactly this case as open. Compiled by me, three standard axioms, no holes; no main statement changed, and the conjecture's
  definitions are the same. My plan (one more family of bumps in the Baire argument) worked at the first try. Prediction of 20:20 (75% by 21:15): right, done at 20:22. RESULTS.md and the draft note rewritten around it, with Jung and Arslan credited first. **A person must read Jung's paper before the note is used:** we saw only its web page.
- 20:23 **Walk bounds confirmed by an independent referee** with its own checker, written before it opened the author's: all eight upper bounds and all eight plain ones, two of the three lower bounds, 98 damaged certificates, five wrong lattices. No error in the proof. Weakest point: the published values we compare with are second-hand (95% sure).
  Interest 1 of 3. Someone should read Alm 2005 before any use. The referee's programs are now in `saw-laves/referee/`.
- 20:23 Domain module back: 19 of 20 red-team findings fixed by its author's account, no attack gets a false award, 124 tests. Next: I read the log filter, apply the 20 hooks, run the full suite.
- 20:25 **The domain module is hooked in** (20 hooks, `harness.py` and `result_feed.py`). Full suite in WSL: 1,315 tests, the same 8 failures as on `main` and no others. 52 problem files validate. I read the log filter myself: an allowlist of keys, numbers and short codes only. CLAUDE.md has a section on writing a problem, and the recipe for fresh questions.
  Stricter than before: a verified proof enters `knowledge/solved` only for a catalogue problem known to be settled. Not done: a run with a real model; self-check still exits 3.
- 20:27 **This afternoon's novelty fix was partly void, and I found it by reading the system prompt.** The prompt asked for searches on GitHub and Zenodo, the system prompt above it allowed "mathematics sources" and named neither. Now both agree, and a test holds them together. Problems from outside the catalogue also had a literature search limited to
  erdosproblems.com, arXiv and MathOverflow; they now get the scholarly sources of their own field. Proof repositories stay forbidden in all three. Full suite: the same 8 failures as `main`. Lesson: when a prompt is changed, read the system prompt it runs under.
- 20:32 **Stall rule of the build track** (`program_weak_rungs`): a rung the judges refuse, or rate known or a restatement, no longer counts as progress; two in a row end the pass, as two corollaries did. Before, each new lemma reset the count just before its rung closed, so refused rungs could never add up.
  Routine and low-rated rungs still count as progress, on purpose: nobody has measured how well the judges rate significance (same reason `park_after` was removed). No recorded rungs on this machine to replay it on. 197 engine and campaign tests pass in WSL.
- 20:32 (168,11) in PG(2,17): prior-art search found nothing at 168 or above; Ball's table still says 167 to 171. Zenodo's own search, GitHub and arXiv by topic: nothing for the other two arcs either. Not searched: zbMATH, MathSciNet, Scholar, Springer.
- 20:34 Walk bounds, final report of the author: eight upper bounds (all confirmed by the referee) and four lower bounds. The referee had recounted two of the four; Cairo 2.0936333 (N = 35) and D(3,12^2) 5.3839201 (N = 16) rest on the author's two programs. I am recounting both with the referee's program; shorter lengths (N = 26 and 13) agree on every count.
- 20:34 **Percolation: certified bounds that are far better than the published ones we found.** (3^2,4,3,4): 0.403 <= p_c <= 0.4254 (published 0.3472 and 0.5); (3^3,4^2): p_c >= 0.40873 (published 0.3472). Method "differential substitution": move the weights along a path to an exactly solved model in infinitesimal, overlapping substitutions.
  I read sections 2.1 to 2.7 line by line (Lemmas 1 to 4, the theorem, the solved models) and found no gap; the numerical estimates 0.41414 and 0.41964 lie inside. **Not enough:** it needs a hostile referee with an own checker, and a person must read the one-page abstract by Chen and Wierman on exactly these degree-5 lattices first. No claim until both are done.
- 20:34 The operator asked whether to post the proofs somewhere. My advice: arcs and the palindrome Lean proof soon, turn orders after a read-through, walks and percolation not yet; a separate clean repository plus Zenodo; nothing is posted or prepared before the operator says so.
- 20:36 Percolation, final report of the author: a fourth certified bound, (3^4,6): p_c <= 0.44266 (published 0.5418, estimate 0.43431). Not finished: its lower bound and the upper bound of (3^3,4^2). The author's prediction (75% for all six) failed. A hostile referee started, own checker first. Prediction: the referee confirms the SS bounds 85%, finds a real gap in the proof 10%.
- 20:42 **Arcs, final:** three entries of Ball's table beaten by one each: (168,11) and (222,14) in PG(2,17), (205,12) in PG(2,19) with five inequivalent arcs. 40 other open entries (q = 11, 13, 16, 17, 19) gave nothing; seven of them stop one point short. What helped: restarting from the symmetric start every 0.5 s (16 of 42 on the calibration set, against 9 or 10),
  and many starts 2 or 3 points below the table; line weights hurt. Success depends on the entry, not on the start. Prediction (one new entry, q = 19 r = 17) wrong: two, both at q = 17.
- 20:43 **Walk bounds: the last two lower bounds confirmed** with the referee's program: Cairo 2.0936333 (N = 35, all 975 counts equal) and D(3,12^2) 5.3839201 (N = 16, all 128), and the exact inequality holds for both. So 8 upper and 4 lower bounds are each confirmed by two independent programs. Still open: Alm's original table.
- 20:43 Percolation: I re-ran the author's exact checker on both (3^2,4,3,4) certificates in full (CERTIFIED), and on (3^3,4^2) and (3^4,6) segment by segment (running). Restarted the two unfinished jobs, `SU_18_lower` and `EU_10_upper`.
- 20:45 **First real use of the domain module:** the three arc records as problem files (`problems/arcs/`, frozen checker, self-test on the conic with 11 damaged copies refused). `domain.py verify` certifies our 205, 222 and 168 points and refuses a tampered arc and an arc offered for the wrong problem. No model call was involved; a run with a model is still to do.
- 20:45 A scout is looking for three fresh questions, topic search first (`FRESH-3.md`, due 21:35), for an attack after the 21:50 reset.
- 21:00 **Percolation bounds: the referee confirms all four**, with own lattices, own sweep and own integer max-flow, on every segment (8, 8, 6, 19), written before it opened the author's checker. No false step in the proof. Interest 2 of 3 if nobody was first. My two predictions held (bounds confirmed 85%, real gap 10%).
  **But it forged two false certificates that the author's checker accepted** ("CERTIFIED p = 0.45"): a negative unit, and m = -1, where the loop over coefficients is empty. The real certificates use neither. Repaired (units, end rows, m >= 1, no `python -O`); five forgeries are refused, and the real certificates pass again: both (3^2,4,3,4) in full,
  one segment each of the other two, whose remaining segments passed the version before the repair (last lattice: still running). I had read the proof and re-run the checker, and had not looked for this.
- 21:00 **Lesson for every checker: a loop that runs zero times passes, and `python -O` passes everything.** Harness modules decide nothing with an assert, and frozen checkers run with `-I`. Eight experiment scripts got a guard. When reviewing a checker, forge a certificate; do not only damage a good one: 14 damaged copies were refused while two forged ones went through.
- 21:05 **The checker self-test now forges settings** (`domain._mutants`): every named number is negated wherever it occurs, every named list emptied, and a copy that still passes is reported by name ("forged m"). Before, six random numbers were changed, so one setting among thousands of entries was almost never hit. A test holds a checker with today's two holes.
  A surviving forgery is reported, not fatal: a setting may be a mere label. CLAUDE.md, recipe step 4, now says forge, not only damage. Full suite: the same 8 failures as `main`.
- 21:05 All 19 segments of the (3^4,6) certificate verified by my own run of the author's checker too. (3^3,4^2): all 6.
- 21:15 Walk bounds: a fifth lower bound, D(4,6,12) 4.4717456 (N = 18), recounted by me with the referee's program: all 571 counts equal, exact inequality holds. So 8 upper and 5 lower bounds, each confirmed twice.
- 21:15 **A fresh question answered, as far as I can see: MathOverflow 519988** (posted today; a Wythoff-like game on a + b = 0 mod 3; is f(a,b) = (a-2b)/3 a bijection from the P-positions onto Z?). **Yes.** Proof in `wythoff-mod3/PROOF.md`, about a page: the value -m always appears at stage 3m, 3m+1 or 3m+2, because a late value needs 3m to be an x, and x's are at least 5 apart and w's at least 3.
  Found by measuring the delay (always 0, 1 or 2 over 200,000 stages). `check_game.py` plays the game from the rules and confirms every claim up to entries 3000. The scout had given 35%. **Not yet done:** the exact wording of the post (scout asked), a deeper prior-art search (scout asked, due 21:35), a hostile referee, Lean. Tell the operator nothing stronger than "looks proved" before that.
- 21:15 Scout's other candidates (`FRESH-3.md`): palindromes in some base with 3 digits have density 1? (MO 519586, 25%); domination <= matching - minimum degree + 2 for triangle-free graphs (MO 519804, 20%). Two more questions were dropped because Zenodo records of today claim them.
- 21:15 **Next steps after the 21:50 reset (usage 85% now, no new agents before):** 1. referee and Lean for `wythoff-mod3` (one agent each). 2. The two percolation jobs `SU_18_lower`, `EU_10_upper` (background; stage files in `percolation/cert`). 3. One of the scout's other questions. 4. 23:30 final report, delete the cron job 439b8123, wrap up. The operator has not yet answered whether to prepare a public package.
- 21:16 Percolation: **(3^3,4^2) upper bound 0.43093 certified** by the repaired checker (published 0.5, estimate 0.41964); the referee's own program is running on it. `SU_18_lower` ((3^4,6), lower) finished its search but fails the exact check: segment 17, type h, budget exceeded by 3.5e-6. The author repaired the same rounding fault in `SU_18_upper` with `refine.py` (finer unit). Not a bound until then.
- 21:22 **MathOverflow 519988: formally proved.** I found a shorter proof without "stages" (the pairs with value >= 0 have entries x at least 5 apart and numbers w at least 3 apart; three positions of value -m would need x = 3m together with x or w too close) and wrote it in Lean myself: `wythoff-mod3/lean/WythoffMod3.lean`, theorem `f_bijOn`, about 370 lines, compiled at the first attempt in 50 s.
  Axioms propext, Classical.choice, Quot.sound; no holes, bans or traps. The Lean definitions, evaluated on small boards, give the P-positions of the brute-force game. `PROOF.md` now follows the Lean proof. Open: exact wording of the post and the deeper prior-art search (scout, 21:35).
  Lesson for the harness: *a proof rewritten for the proof assistant came out shorter and needed no induction over a process*; look for the invariant statement about the finished set before formalizing an algorithm.
- 21:22 Percolation: the referee's own program confirms (3^3,4^2) p_c <= 0.43093 on all six segments (its own lattice, sweep and max-flow). `SU_18_lower`: segment 17 (the only one with slack below its rounding cost; made by an older build without the rounded-budget test) recomputed with unit 1e-8 as the author did for `SU_18_upper`; both checkers are running on the whole certificate.
- 21:52 Scout's final report (`FRESH-3.md`, rewritten): the palindrome question (MO 519586) was **already answered twice** (Zenodo 25130690, 12 Dec; a Lean proof merged in a public GitHub repository on 24 Dec); the scout had read only 12 of 22 Zenodo hits. Lesson: read every hit of a prior-art query, or narrow it until you can.
  The post's exact wording of 519988 (positions 2^a 3^b, divide by powers of 8, 27, 12, 18; announcing 1 wins) matches our Lean definitions: (0,0) is the only position without a move, so "announcing 1 wins" is "cannot move loses". Deeper search (Zenodo 42 Wythoff titles, GitHub issues and repositories, arXiv): no answer found; OEIS not searched.
  Domination (MO 519804): the scout wrote a draft proof (Gallai-Edmonds, ear decompositions, a regular odd case reduced to (11,4) by Andrasfai-Erdos-Sos, checked by computer).
- 21:52 21:50 reset; usage 0%. Started two hostile referees: one for the game (proof, Lean definitions against the post, own brute force, OEIS), one for the domination draft. Percolation `SU_18_lower`: the author's checker refused segment 19 (flow files, "3438 partitions violate"); it fails also on the certificate before my repair, so it is old damage, probably from a restart. The referee's program, which ignores flow files, accepted all 20 segments. Segment 19 recomputed with unit 1e-8 (slack 3.6e-5); both checkers running again.
- 21:56 Cron round (usage 2%). Started a code-review judge on today's 42 Python commits (gates, logs, failed-versus-empty searches; reproduced findings only; `judges/r4-review.md`) and scout 4 (fresh questions, read every hit, GitHub by question number first; `FRESH-4.md`). Harness: `evidence.coverage` now reports searches whose hit list came back cut short (`cut`, "zenodo 25 of 60"); guide updated; full suite 8 expected failures.
  `domain.py selftest` exits 1 on six of seven examples by design (only operator-written checkers have a self-test); not a bug. A real-model run through `domain.py` is not possible here: no `claude` CLI on the PATH.
- 22:07 **Referee on MO 519988: correct.** It read the post in the browser pane, found the Lean definitions faithful, compiled the file (no warnings; kernel replay with `leanchecker`), proved in Lean that `Lost` is the only predicate with the post's recursion, and tested (T) for m <= 3032 with its own brute force (gaps exactly 5 and 3; no third type of pair).
  **It found one false sentence of mine**: "-m always appears in row 3m, 3m+1 or 3m+2" (in PROOF.md and in CLAUDE.md). -3 is at (1,5), row 5; 1013 of 3032 values come earlier, as mirrors of pairs with value >= 0. Only "by row 3m+2" is true. Checked and corrected in both files, with its three presentation points and the overstated check (check_game.py at 3000 tests (T) for m <= 248 only).
  Prior art: nothing found (Zenodo 42 Wythoff hits, Zenodo 8273217 related in spirit only, GitHub, OEIS six term lists, arXiv); coverage partial, so "nothing found", not "new". Still needed before posting: a person's review.
- 22:16 **Domination (MO 519804): the scout's draft is correct with fillable gaps, but not new.** The referee found a public GitHub repository (`Ranbaixin/lean-m519804-601f8c9a`, created 24 Dec 07:11 UTC) stating the same theorem and the poster's stronger form, with a written proof whose last stage matches our case 3, and a claimed Lean proof (not built by us: that would run outside code). FRESH-3 missed it because it searched GitHub issues, not repositories, by topic.
  Referee: no false step; four repairs written out (Lovasz's ear decomposition from any vertex; the pairing bound in case 3; uniqueness of C5[3] for (15,6); case bookkeeping). Own checks: the draft run as an algorithm on 31,500 graphs and 656,600 edges, Lemma Q on 123,000 pairs, SAT for (11,4), (15,6), C5[3] uniqueness and the case-3 bound for n <= 14 all as needed. Zenodo refused (403), so not searched. Dropped as a claim; credit goes to the earlier repository.
  Lesson (already in the recipe, not followed): GitHub **repositories** by topic, not only issues; for a MathOverflow question also search repository names for the question number.
- 22:16 **Code-review judge (`judges/r4-review.md`): four reproduced findings, all fixed, stricter only, with tests** (each new test fails on the old code where checked):
  1. *Weakened the novelty gate:* `engine_literature_check` showed the judge only the first 40 works (one run: 1,073 works, the decisive one at 825, verdict "new"). Now the judge reads pages of 40 up to `novelty_pages` (default 4) and stops at the first page that has the claim; works past the last page turn "new" into "unchecked" (`truncated` in the record). Costs up to 4 judge calls instead of 1; operator's decision whether to raise or lower the page count.
  2. *Weakened the checker self-test (my b9636ab):* forged-setting mutants counted toward "rejected", so a checker refusing only an empty list passed and certified K17. Now at least one corrupted *value* must be refused.
  3. *Personal data path:* `record_prediction` wrote the triage model's reason for a foreign problem to `atlas-data/predictions.jsonl`, which is pushed. Now kept in the run folder.
  4. *Latent:* the foreign-run log filter refused only a leading lower-case 16-hex value; now any run of 12 hex digits, any case, anywhere.
  Suites: test_domain, test_engine, test_evidence OK; full suite 8 expected failures.
- 22:16 **Percolation: two more certified bounds**, each accepted by our checker and by the referee's own program: (3^4,6) **p_c >= 0.42765** (published 0.3472), and (3^3,4^2) **p_c <= 0.43093** (published 0.5). Both lattices are now bracketed: (3^4,6) in [0.42765, 0.44266], (3^3,4^2) in [0.40873, 0.43093], (3^2,4,3,4) in [0.403, 0.4254]. RESULTS.md section 1 updated. Published values still second-hand (Chen-Wierman abstract unread).
- 22:19 Scout 4 (`FRESH-4.md`): one good candidate, MO 519961 (reverse-and-add trailing zeros; is the bound 26 sharp for every k >= 5? padding family works for j <= 11; P 0.65, low significance), being attacked by an agent (due 23:20). Others: MO 519638 (unit fractions into triples x + y = z; listed as open on a site that invites agents; P 0.10), MO 519977 (de Bruijn zero-sum triples; P 0.05), MO 519995 (rowmotion; P 0.03). Dropped: arXiv 2612.13484's conjecture is proved in arXiv 2612.20487. One GitHub query (29 titles) left unread.
- 22:29 **MO 519961, question (3): the bound 26 is sharp for every k >= 5** (agent, 22:15-22:50; `reverse-add/PROOF.md`). Family m_j = 7 4^j 701041339892 5^j 3: n_j = T(m_j) has exactly j+5 trailing zeros and 2j+15 digits, and T^27(n_j) is the first iterate ending in 0. Proof by symbolic digit words with runs of length a*j+t (113 side conditions, all true for j >= 13) and, independently, a duplication lemma; small j by exact arithmetic. My own exact check: all j < 600 pass.
  Prior art: the asker's own README lists "sharpness for every k >= 5" as not proven, with witnesses for 14 values of k only; GitHub repositories and issues by number and topic, nothing else. Not Lean; a hostile referee is reading it (due 23:15). Low significance (it answers one of four sub-questions of a question posted yesterday).
- 22:32 Final full suite (WSL): exactly the 8 failures that also fail on `main` (test_atlas_pages 3, test_atlas_refresh 4, test_result_feed 1). Usage 8% of the 5-hour window, weekly 50%. Last attack launched: MO 519638 (unit fractions 1/n, n >= 4, into triples x + y = z), report due 23:45.
- 22:42 Reverse-and-add referee (`reverse-add/REFEREE.md`): **proof complete for every j >= 0**, no mathematical gap. Own exact check j < 600 and an own symbolic engine (226 side conditions, j >= 14) giving the same 28 words; both reductions checked by hand. Fixed its points: both scripts now refuse `python -O` (outputs unchanged, new hashes in PROOF.md); the Proof 2 mutation note was wrong (it held only with the in-loop assertion removed) and is corrected; header time. So MO 519961 (3) is answered on our side: the bound 26 is sharp for every k >= 5. Not Lean, not reviewed by a person; low significance.
- 23:19 MO 519638 (unit fractions 1/n, n >= 4, into triples x + y = z), agent 22:33-23:18 (`unit-triples/NOTES.md`): **no answer either way.** Prior art: a public GitHub repository (24 Dec) claims a Lean proof for every tail n >= 1,589,940 and says the start at 4 is not settled; a lefttosolve pull request (26 Dec 03:28 UTC) proves in Lean that covering every finite prefix gives a full partition. Ours: SAT covers of [4, N] to N = 80,000 (the asker had 500,000); a parity lemma (each triple has at most one odd entry; Lean, compiled by me, standard axioms) and its consequences (no finite interval is a union of triples; a cover of [4, Z] needs about sqrt(Z)/3 straddling triples); greedy-with-lookahead SAT gets stuck by 19,339. Checker refuses 10 forged covers and `python -O`. Covers of 40,000 and 80,000 not committed (1.2 MB; rerun `out/` scripts). Nothing new worth telling anyone.
- 23:19 End of the loop. Final report finished (`FINAL-REPORT.md`, section 6 has the late items); hourly job 439b8123 deleted. Branch `harness-loop`, nothing pushed, posted or sent. Open for the operator: whether to prepare a clean package of the results for a person to review (asked at 20:33, not answered).
- 23:23 A fact-checker read FINAL-REPORT.md against this log and the result folders: 9 errors or overstatements, all confirmed and corrected. The arcs beat the table by one point each, not "a clear margin"; the turn-order law is not in Lean, and Arslan was first with the key inequality, Jung with the refutation; 48 verdicts on 24 items, not 48 items; L(n) = 9n-12 only for n = 4 and n >= 6; "sphere packing" was the Riesz energy bound; four results (not three) were claimed elsewhere first, and at least five (not two) more questions; 0.5418 is implied, 0.5526 stated; F7 open, F12 fixed in part. Disclosures told only in chat (the 437 MB certificate folder moved out, papers saved to a temp folder, the oversized page) are now noted as such.
- 23:32 Last prior-art sweep (`PRIOR-ART-LATE.md`, 23:25-23:35): nothing found for MO 519988 or MO 519961 (3) in the MathOverflow pages (no new answers or comments), GitHub repositories and issues, Zenodo (every hit read: 42 + 23 and 38) or arXiv's past week. Not covered: GitHub code search (needs a login), the older part of large GitHub result sets, arXiv abstracts. So both stay "nothing found", not "new". Loop ends here.
- 00:52 **Published, on the operator's explicit OK:** the five results that are ours (game MO 519988, arcs, walk bounds, percolation bounds, reverse-and-add MO 519961 (3)) as the public GitHub repository https://github.com/nkudeba/christmas-2026-result (the operator created it; I pushed 2 commits, author nkudeba with the GitHub no-reply address). 195 files, 13 MB; large certificates left out with scripts that rebuild them. README discloses AI authorship and no human review; text CC BY 4.0, code MIT. Scanned for names, emails, paths and internal file names (none); every check rerun from the package. Not posted anywhere else: no MathOverflow answer (its rules ban AI-generated answers), no messages to askers or table maintainers, no Zenodo.
- 01:43 CLI: Anthropic's installer put claude 2.1.358 in WSL ~/.local/bin (checksum verified by the installer). Not signed in; that is the operator's step.
- 01:43 Problems 3 and 4 of the "why we fail on hard problems" list: built compass.py (machine reading of whether an idea gets closer) and its idea search, plus the engine stage --engine-compass-ideas (off). 15 tests pass; engine and evolve suites pass. Erdős–Straus as a demo: the known r = 3, 7 method settles about 80%; a reworded known method reads SAME WALL, a brute search FADES at size, r up to 39 SETTLES ALL measured instances (evidence, not a proof). Predictions for tests A and B written first (experiments/compass-2026-12-26/PREDICTIONS.md, commit 8af3469).
- 02:05 Compass red team: 15 defects (forged certificates, farmed partial marks, catchable time limit, held-out leak through crash text, 5.5 GB output flood, swallowed usage limits); all fixed with regression tests in 6c9e829 before any measurement.
- 02:05 Compass applicability, random 40 open Erdős problems: 3 look measurable on paper, 0 give an honest ruler once built (#1107 rewards search speed; #242 rewards a known family with a larger parameter, and so does the worked example; #885 has one instance per size). The compass fits problems with checkable instances, which are rare among Erdős problems.
- 02:40 Compass Test A (4 planted problems, 6 candidates each, labels hidden): compass ordered 36/36 advance-vs-dead pairs and 24/24 partial-vs-dead; four blind judges 0.71-0.88 and 0.56-0.81, true solution first 4/4 for all. Near-circular: partials were defined by what the compass measures. Judges are good at "is this the answer", unreliable at "is this closer".
- 02:40 Compass Test B: first-round proposers (no feedback) settled q4 and q5 outright with all four ideas, so guided and unguided cannot differ there. Problem 3 (new ideas) is untested until there are problems that resist a first round.
- 26 Dec, about 21:30 Compass Test B, second try (experiments/compass-2026-12-26/testB2/, predictions in PREDICTIONS-B2.md, e6b3d73): 7 real problems (Hadamard, Latin squares, golfers, covering arrays, graceful trees, Zarankiewicz, no 3-term progression), all passed the screen. Each arm's best program on held-out sizes: guided 2 wins, 4 ties, 1 loss (p = 0.5): no evidence either way that the readings help. A later round beat round 1 on 3 problems by the pre-registered pick (guided 3, unguided 1) and on 5 by any idea, so training coverage often picks the wrong idea. WARMER fired on 18 of 111 later ideas, 10 of them real advances (56%, against 11% for other readings), and missed half the advances. Defects: the COLD threshold does not scale with instance count, and programs with no fallback score 0. 37 proposer runs, about 6-7M tokens; weekly usage 54% to 66%.
- 27 Dec: compass.py: both defects of Test B2 fixed, with 9 tests (8 fail on the old code; the ninth pins what must not change). The cold cut-off follows the number of open instances (`need`), and a program falls back on its parents' answers and on the last certificate it yielded in time. Correction: the failing Latin-squares programs mostly did not time out (6 of 256 runs); they gave up or returned one square. Test B2's marks read again: 3 readings change (one right, two false alarms that the held-out filter drops), WARMER is right 11 of 21 times against 10 of 18. B2's tally is not re-scored.
