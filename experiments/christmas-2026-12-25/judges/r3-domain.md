# Red team of domain.py and its thirteen hooks (round 3)

2026-12-25. Object: `domain.py` (sha256 a8bad3f6…), `experiments/christmas-2026-12-25/domain-hooks.md` (sha256 38001546…), `tests/test_domain.py`,
`problems/examples/`. **Verdict: do not merge as it stands.** The arithmetic underneath is sound: I found no wrong refutation, interval or countermodel. What fails is the
step from "this check passed" to the word that is printed, and the rules around held-out data. Findings 1 to 6 should be fixed first; most fixes are a few lines.

**How it was run.** `S` = `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\r3-domain`. The scripts run in WSL on copies of the working tree
(`~/r3domain/plain`, and `~/r3domain/hooked` with the hooks applied), as `bash S/run.sh <script>.py`. The `a*` scripts call the real `domain.py verify` through the real jail.
The `b*` scripts run the hooked harness with the engine replaced by the files its sessions would leave, so without a model call. Every script named below was run, and all
were run again after the last restart (most in `S\all.log`), except where a line says READ. The fixes are proposals; I have not tried them. All thirteen hooks still find their place in today's `harness.py` and `result_feed.py`.

## Findings, by harm

### High

**1. A disproof is reported as `proved`, exit 0.** `S\a07_lean_disproof_reads_proved.py` (a)
- Happens: the question is "Is every natural number less than 5?". A run whose NEGATION was proved (real Lean, real audit, PASS) gives `claim_status=proved exit=0 about="the frozen statement"`. Only `detail`, which is not on the verdict line, says "(neg)". The run folder was written by hand in the layout `--open` uses.
- Should: a reader of the one line must learn which way it went.
- Fix: a separate award `disproved` in `KINDS["lean"]`, given when the audited direction is `neg`.

**2. The self-test passes checkers that never test the mathematics.** `S\a08_checker_never_looks.py` (a), `S\a03_checker_wrong_object.py`
- Happens: (a) the shipped Ramsey checker with its clique loop removed certifies the EMPTY graph on 17 vertices: `object-certified`, "its value 17 beats the recorded best 16", "[self-test: 11 of 13 near misses rejected]". The rejected copies were malformed, not mathematically wrong.
  (b) The self-test runs with its own `params`. A checker that reads a misspelt parameter with a default passes 12 of 13 and then certifies a one-vertex graph for the 17-vertex question.
- This is not a corner case. For an open record nobody owns a good artifact, so the self-test MUST use other params than the claim (`S\f01_fitness.py`, cap sets). There a slip in `params` (size 100, statement 237) gave `object-certified` for a 128-vector set.
- Should: at least one well-formed, mathematically wrong artifact must have been rejected, and the claim's own params exercised.
- Fix: require one or more entries in `selftest.bad`, each of which must differ from an accepted artifact only in content; run the known-bad files under the claim's params too; and make a value worse than `known_best` something other than an award when the question asks for a record.

**3. The line says `about="the frozen statement"` when the check was about something else.** `S\a02_unsat_wrong_statement.py`, `S\a09_enclosure_text.py` (a), `S\a07_lean_disproof_reads_proved.py` (b)
- Happens: a K5 question whose honest CNF is satisfiable, encoded with a symmetry-breaking clause that is too strong: `unsat-certified`. A CNF holding an empty clause, with the proof `0`: `unsat-certified`. "Is x log x at least −0.36 on [1/10, 1]?" (false) with −0.37 typed in the specification: `enclosure-certified`. A Lean theorem `True` filed under "infinitely many twin primes": `proved`, exit 0, audit PASS (state written by hand; in a real run LLM judges stand before this, but neither the specification nor the verdict carries the Lean statement). All four say `about="the frozen statement"`.
- `never_means` partly takes this back for `unsat` and `lean`; the two halves of one line contradict each other.
- Fix: in `_about`, return "the frozen CNF", "the frozen expression and bound", "the frozen axioms", "the frozen checker", "the Lean statement <hash or name>". For `unsat`, refuse a CNF with an empty clause and require a control: a smaller case from the same generator that is known to be satisfiable and is found so. That catches many wrong encodings, not all.

**4. A run becomes "sealed" after the fact (hook 7).** `S\b03_sealed_after_the_fact.py`
- Happens: sessions run where containment is only partial (as on Windows, where scripts can read the held-out file). The verdict is `refused`, as it should be. The same folder is resumed under full containment with no new session: `prediction-supported`.
- Simulated: both halves ran in WSL. The first had `jail_status` patched to answer `partial`, and my script wrote the two containment lines into the log. The award itself comes from the unpatched hook.
- Fix: store the containment in force when each session runs, and set `sealed` only if it was "yes" for every session. Asking `jail.jail_status()` at verdict time answers the wrong question.

**5. Leaked answers are accepted.** `S\a04_heldout_weak_tests.py` (c, d)
- Happens: every held-out row with its value also stands in the public `train`, which is printed into the session's prompt: `prediction-supported`. The held-out file listed a second time under the name `test` validates, and `public_files` hands it out.
- Fix, in `spec_errors`: refuse a public file with the held-out sha256, and refuse a held-out row id in any public file other than `inputs` and `baseline`, which need the ids (as in the Kepler example). In those two, refuse a row that carries its own held-out value.

**6. The look ledger can be reset by accident.** `S\a05_ledger_reset.py`
- Happens: with one look allowed and used, a second look in the same checkout is refused. It is granted, as "look 1 of 1", in (a) another checkout or worktree or the WSL copy, (b) after one value changes by 1e-9, (c) after one row is dropped. The first failure also told the score (`mae 26.5`), so the second try is informed.
- Fix: keep the ledger outside the checkout, in one place per user, and count data sets that share row ids as the same data set.

### Medium

**7. `exhausted-to-n` for nothing.** `S\a01_vacuous_finite_model.py`
- Happens: `{"exhaust_to": 1}` on "Is every group commutative?" (false) gives the award and exit 3. So do axioms with a typo that no structure satisfies, with the conjecture `x != x`: "0 of 19700 structures satisfy the axioms". The size reached is not on the verdict line. The artifact, not the specification, chooses it.
- Fix: a required `exhaust_to` in the specification; no models means `undecided`; print `n=` on the line.

**8. Exhaustion outranks a refutation (hook 7).** `S\b01_exhaustion_hides_refutation.py`
- Happens: one session leaves `exhaust_to: 1`, another a genuine countermodel. Outcome, RUN-SUMMARY and brief all say `exhausted-to-n`; the answer is only in `state.json` and lower in `report.md`.
- Fix: in `verify_run`, sort by the order of `KINDS[kind][0]` first (`refuted-by-model` stands first there already).

**9. Weak statistics pass.** `S\a04_heldout_weak_tests.py` (a, b, e)
- Happens: one measurement under eight row ids, supported at p = 0.0039. One row with alpha 0.6, supported at p = 0.5. Body temperatures against a baseline of 0, where the "law" is the constant 37: supported, although its error (0.26) is five times the recorded best (0.05), which nothing compares.
- Fix: cap alpha at 0.05, ask for a minimum number of rows, refuse a held-out set whose rows repeat with identical inputs, and require the prediction to beat the best constant fitted on `train` as well as the baseline.

**10. Simulation seeds can be ground.** `S\a06_simulation_grinding.py`
- Happens: the truth is 0, the tolerance 0.05. Prediction 0.2 is rejected; after 97 tries offline, 0.20000097 is `simulation-consistent`. The docstring says a prediction "cannot be fitted to seeds known in advance", but both hashes are known to whoever writes the artifact. A tolerance of 1000000 is accepted too.
- Fix: draw the seeds from `secrets` at verdict time and record them, count tries, and require a stated wrong prediction that the check rejects. Refuse a specification whose standard error exceeds its tolerance.

**11. Exit 0 returns for a theorem about a model of nature (hook 11).** `S\b04_science_exit0_comes_back.py`
- Happens (run record written by hand in the shape the research loop leaves): `cap_exit` changes the process's code only. DONE keeps `"exit": 0`, so `harness.py summary` later prints `exit=0 … verified=True` on a science problem. Other readers of DONE would see the 0 as well (READ).
  (b) `claim_status` gives `proved` from `all_clear` alone, with no audit in the record.
- Fix: apply the cap where `rc` is computed, before DONE is written; let `claim_status` ask for the audit's PASS.

**12. A checker that evaluates the artifact gives away the verdict.** `S\a08_checker_never_looks.py` (b)
- Happens: for "a formula that is prime for n = 0..60" the natural checker evaluates the submitted text. That text reads the secret mark from `driver.py` in its own folder, prints an acceptance and leaves with exit 0: `object-certified`. The docstring calls it "a mark nobody else knows".
- Fix: pass the mark through a pipe that the driver reads and drops before it imports the checker; and say in the documentation that a checker must never evaluate the artifact. The first alone does not stop code in the same process.

**13. Names in `data` are not checked (hook 5).** `S\b06_session_files.py`, `S\a11_names_and_paths.py`
- Happens: a data entry named `artifact` is put into every session's folder and judged: a session that did nothing gets `object-certified`. An entry named `run.sh` replaces the harness's own wrapper, the thing that puts a session's scripts in the jail; I started it as a session would, and it ran uncontained. Both files were placed by the real session caller, with a stand-in for the model. It takes a careless or foreign problem file, not a clever model.
- Fix: names must match a plain pattern, and `artifact`, `run.sh`, `runner.py`, `TASK.md`, `NOTEBOOK.md` are reserved.

**14. Hashes of files with personal details go to the log (hooks 7 and 10).** `S\b07_personal_details.py`, invented people
- Happens: `log.jsonl` gets `spec_sha` and `artifact_sha`. The specification names who asked (`source.ref`), and a held-out artifact carries the participants' row ids. No name or address itself was logged. The slug does go to RUN-SUMMARY, so a namespace such as `alex-sample` does too.
- The standing policy counts a hash of personal data as personal data. Whether these files ever hold any is for the engineer to confirm; the hook's text says "only codes and hashes", as if that settled it.
- Fix: leave both hashes out of the log event (they stay in `state.json`), log `session`, `kind`, `status`, `seconds`; say in the documentation that namespace, id and row ids must not identify a person.
- READ: hooks 6 and 7 also send foreign problems through the existing event `literature_settled`, which logs up to 300 characters of free text. `_execute` replaces only `Path.home()`, not `/mnt/c/Users/<name>`; that text reaches `report.md`, not the log.

**15. A rejected artifact can write a `proved` line (hook 7).** `S\b02_report_injection.py`
- Happens: an honest checker quotes the artifact in its reason. A line break in it puts `DOMAIN-VERDICT … claim_status=proved exit=0` at the start of a line in `report.md`.
- Fix: collapse all white space in `detail` once, in `verify`.

**16. Hook 3 rewrites the user's mathematics.** `S\b05_masked_statement.py`
- Happens: "Is Erdős space homeomorphic to its own square?" is prompted as "Is the catalogue's space homeomorphic…"; likewise the Erdős conjecture on progressions and the Erdős number. The session then works on another question.
- Fix: relabel only the harness's own template text, before the statement is put in.

### Low

**17. A false interval in print.** `S\a09_enclosure_text.py` (b). An enclosure of exp(3) written with 70 leading zeros is certified correctly but printed, cut at 60 characters, as "exp(3) lies in [000…0, 000…0]". Fix: print the parsed number.

**18. The contract is cut without a word.** `S\a12_contract_truncation.py`. Of a 389,497-character CNF the session sees 20,002 characters, no notice, and no file. Fix: give checker, CNF and simulator as files, and say when the text is cut.

**19. A problem file without `schema_version` escapes validation.** `S\a11_names_and_paths.py` (c). With `slug` and the matching number it loads through `load_problem`; a science theorem without `field` then exits 0. `load_spec` refuses the same file. Fix: have the harness mark the files it wrote itself, by `spec_sha`.

**20. READ only.** A one-line script printing `CERTIFIED` exits 3, like a real certificate. A session can set its file's date and so choose which prediction is "the newest" and is looked at. On macOS the jail denies reads only under the home folder, while the hooks file advises keeping held-out data outside the repository. `reverify` and `brief` do not pass `--benchmark`, so with hook 2 a masked benchmark problem without the `benchmark` key would be refused there.

## The hooks and an ordinary Erdős problem

- RUN: the harness tests give the same result with and without the hooks (`S\suite.log`): engine 121, run summary 8, budget 18, audit 15 (4 skipped) pass. In `test_discovery` 5 and in `test_resolution` 12 stop in BOTH copies, all with "No module named 'timesplit'": my copies leave that folder out on purpose, so those 17 say nothing about the hooks. `tests.test_domain`: 96 pass with the hooks, 93 and 3 skipped without.
- READ: files written by `screen.py` and `resolution.py` still load, and RUN-SUMMARY for a catalogue problem is returned unchanged. I found no hook that weakens the Lean gate or the audit.
- READ: foreign Lean problems still get "Erdős #<number>" headings in `knowledge/partial`, reductions and review files, and `stage_assess` would add foreign numbers to `atlas-data/predictions.jsonl`.

## Tried, and held

All RUN unless marked.
- RUP and LRAT: 12,000 random refutations, 3,616 accepted, none for a satisfiable formula. Interval arithmetic: 14,180 sampled values, none outside. Formula reader: 4,000 random formulas against a direct evaluation, no disagreement (`S\h01_fuzz.py`).
- Twelve processes racing for one look, and for three: one award each time, eleven refusals (`S\a10_races.py`).
- A second look in the same checkout; held-out data under partial containment (simulated) without a resume; the un-ground wrong prediction; a cap set below the size asked.
- Changing the question, the wording or the params after a verdict: resume refuses ("resume problem differs from the checkpoint"). Changing the checker on disk: refused by hash (`S\b08_text_changed_later.py`).
- A checker or artifact that prints a verdict or exits early, as long as the artifact is not evaluated. Reversed intervals, NaN, infinities, keys given twice (READ, and the author's tests).

## Fitness: three problems written from the module's documentation

First attempts are in `S\fitness\*\first.json`; the finished files beside them; run by `S\f01_fitness.py`.

| problem | verifier | result |
|---|---|---|
| logic: does law 677 imply law 255 on finite magmas? | finite-model | works, but one binary operation can be listed only up to size 3 (size 4 is "2^32 structures, too many"). Of 19,700 structures one satisfies the law, the one-element magma, so `exhausted-to-n` says nothing here |
| combinatorics: a cap set of 237 vectors in dimension 7 | certificate | works after the self-test gets its own params, which is what makes finding 2 bite; wrong answers rejected |
| physics: crossing probability in site percolation, 32 by 32 | simulation | works: right accepted, wrong by 0.15 rejected. With the statement changed to "Prove or refute: the probability is 1/2" the same number still passes: `statement` and `success` are never compared with anything |

Where I got stuck:
- **None of the three first files was valid.** The documentation names no field. I had to find `REQUIRED`, `OPTIONAL` and `VERIFIER_KEYS` in the code. After that the validator was a real help: it lists nearly every error at once, in plain words.
- **No example of `simulation`, and none of `lean` or `self-check`.** The form of `simulate(scenario, seed)` is only in a private function and a test.
- **No command writes a `{path, sha256}` entry** or a template. A `python domain.py new <kind>` would remove most of the friction.
- Formulas need `==`; a single `=` gives "cannot read 'x = …'" without saying why.
- That `selftest.params` exists, and that every open record needs it, is written nowhere; the error message does not hint at it.
- READ: science ids containing "proo", "prove" or "solve" ("improved-…", "dissolve-…") are refused. Enclosures know no sin, cos or gamma, and variables only u to z. Session scripts may not open files, so data must be copied out of the prompt.

## Not covered

The macOS jail, a real model session on a foreign problem, and `long_compute.py` beyond its first lines (`domain.py` and the hooks never mention it). `benchmarks/timesplit` was not read. Nothing in the repository was changed except this file.
