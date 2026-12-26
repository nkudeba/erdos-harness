# r4: review of the Python changes of 25 December 2026

Scope: `git log --since="2026-12-25 00:00" -- '*.py'` on `harness-loop`, with most attention on domain.py, evidence.py, the
harness.py hooks (web system prompts, `program_weak_rungs`, the domain hooks) and result_feed.py. I read no transcript, notebook
or residual of a time-split dev or test item. Every finding below was reproduced. The scripts are in
`C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\r4-review\`. None of them sends a network request, and none
writes to the repository.

Ranked by severity.

---

## 1. The novelty judge reads only the first 40 hits, and its "new" still counts as checked (weakens a gate)

**Where.** harness.py:4486 `papers = papers[:40]` (added in 182e298), read together with evidence.py:1243 `works()` and the
final rule at harness.py:4515. evidence.py:1354-1358 (`cut`, c93109f) does not catch it.

**What goes wrong.** `works()` interleaves the answers rank by rank. `sweep()` splits every query into pieces of 3 words for
each source that joins words (arxiv, zbmath, github-issues, github-repos, zenodo). With 4 queries of 5 or 6 words, a theorem
claim therefore yields about 40 lists, so the first 40 works are about the top hit of each (source, piece). Hits from rank 2
down never reach the judge. `report["complete"]` is still True. `cut` stays empty because every source returned everything
it holds. A judge's "new" therefore becomes the verdict, and with it `validated-new`.

This is the failure CLAUDE.md describes ("a scout read 12 of 22 Zenodo hits and called a question open; hit 19 answered
it"), now done by the harness itself. Requiring GitHub repositories and Zenodo (efbfbda) made it worse, because each new
source adds lists ahead of the hits that decide the question.

**Scenario.** Claim: "in G(3) every integer is attained". Zenodo answers the topic query with 22 records, and the decisive
record is hit 19. The other sources answer with unrelated records. The judge is a stub that says "known" exactly when the
prompt contains the decisive record.

**Reproduction.** `littrunc/repro_lit_truncation.py`, run in WSL from `~/hw` after `wsltest.sh` synced it. It replaces
`evidence.ask` with a stub and runs the real `evidence.look`, `LiteratureSearch` and `engine_literature_check`:

```
evidence.look: 1073 works; decisive record at position 825; complete=True cut={}
engine_literature_check: verdict='new'; papers shown to the judge=40; decisive shown=False
sources line: ok: answered: arxiv (8), zbmath (8), github-issues (8), github-repos (8), zenodo (8), openalex (4), problem-page (1). ...
```

(The stub answers 25 records per query, which is more than a real source usually returns. Even so, 40 lists fill the 40
slots with rank-1 hits alone.)

**Fix.** Never let a truncated list support "new". Either have the judge read every work, in batches of 40, keeping any
"known" or "routine", or set `rec["truncated"] = len(all) - 40`. Then turn `new` into `unchecked` whenever `truncated > 0` or
`report["cut"]` is non-empty, as harness.py:4515 already does for an incomplete report. Tell the judge "N of M works shown".

## 2. The checker self-test now passes a checker that only tests non-emptiness (weakens a gate)

**Where.** domain.py:1334-1340, the forged-setting mutants (b9636ab), and domain.py:1366-1372, where they are counted.

**What goes wrong.** b9636ab adds `forged NAME` mutants: every int under a key is negated and every list emptied. They are
counted in `near_misses` and `rejected` together with the `value` mutants. The pass rule is still "at least one rejected"
(`if not out["rejected"]`). The commit meant to name forged survivors, but its effect is to let a rejected forgery satisfy
the bar that a value corruption had to meet. A checker that rejects only an empty list now passes, although it ignores
every value. The forged survivors are listed in `survivors`, which nothing gates on.

**Scenario.** The checker is `return (bool(doc["edges"]), ...)`, with the known-bad artifact `{"n": 17, "edges": []}` (the
spec validates). The self-test passes, and `verify` awards `object-certified` to the complete graph K17, which is full of
4-cliques.

**Reproduction.** `selftest/repro_selftest.py <repo>` on Windows, plain-interpreter runner, comparing domain.py before
b9636ab with HEAD:

```
before b9636ab  ok=False why='it accepts all 11 corrupted copies of a valid artifact' rejected=0/11
HEAD            ok=True why='1 of 13 corrupted copies rejected' rejected=1/13
                verify(complete graph K17) -> status=object-certified detail='looks fine [self-test: 1 of 13 near misses rejected]'
```

**Fix.** Count the two families separately. Require at least one rejected `value` mutant, as before b9636ab. Then either
fail on a surviving `forged` mutant, or at least put the forged survivors into the verdict's `detail` and the report line.
Also drop the `[:12]` cap on names (domain.py:1334), or say in the docstring that only the first 12 keys in sorted order
are forged.

## 3. A Lean run on a problem beyond Erdős writes its triage text into the auto-pushed Atlas data (PII path; also pollutes calibration)

**Where.** harness.py:10026 `stage_assess` → harness.py:10035-10062 `record_prediction`, which has no `is_foreign` guard.
atlas_refresh.py:48-49 commits and pushes `atlas-data/predictions.jsonl`.

**What goes wrong.** For a foreign problem whose verifier is `lean`, `run()` goes on to the normal pipeline. `stage_assess`
then appends a row to `atlas-data/predictions.jsonl` holding the problem's internal number, which is a hash of the slug, and
`basis`: up to 300 characters of the triage model's free-text reason about the problem. The publisher commits and pushes
that file. domain.py's rules say a foreign problem "may be about people", and `write_brief` deliberately stops before
`atlas-data/briefs` for foreign problems (harness.py:13253); this path does not stop. The row is also settled later by that
run's exit, which mixes foreign problems into the catalogue's calibration. That part I did not run.

**Reproduction.** `prediction/repro_prediction.py` in WSL. `ROOT` is pointed at a temporary folder, and the reason text is a
stand-in for the model's output:

```
rows written to atlas-data/predictions.jsonl: [{"problem": "862555557", ..., "by": "triage/20261225-erdos862555557",
  "basis": "The respondents in the Leeds cohort (J. Doe's 2019 survey) answer...", ...}]
predictions.jsonl in the publisher's committed paths: True
```

**Fix.** In `record_prediction`, return early when `domain.is_foreign(self.problem)`, or write the row under the run
directory instead. A test should pin that no foreign run touches `atlas-data/`.

## 4. The hash guard in `run_log`'s filter is easy to get past (latent; I found no carrier today)

**Where.** domain.py:406 `code = re.compile(r"(?![0-9a-f]{16})[A-Za-z0-9_.:+-]{0,40}")`.

**What goes wrong.** The lookahead refuses only a value that *starts* with 16 lowercase hex characters. A 15-character
prefix of a sha256, the same prefix in upper case, or one behind a letter all pass, and so does any short name-like code.
I traced every `LOG_KEYS` field that a foreign run logs. The session labels are `r{n}s{i}`, `p{n}L{k}` and `gap-…`, the
lemma ids are forced to `L\d+`, and `name` is bucketed, so I found no value derived from the problem or the model that
reaches these keys today. A future `label=`, `status=` or `kind=` holding such a value would pass.

**Reproduction.** `runlog/repro_runlog.py <repo>`:

```
label='01332c876518a793'                         kept=False
label='01332c876518a79'                          kept=True
label='s01332c876518a793b7c1b8dfaf6d4b404ff5db0' kept=True
label='01332C876518A793B7C1B8DFAF6D4B40'         kept=True
label='JaneDoe'                                  kept=True
```

**Fix.** Keep an allowlist of values per key: an enum for `status`, `kind`, `outcome`, `purpose` and `mechanism`, and a
pattern such as `^(r\d+s\d+|p\d+L\d+|gap-[\w-]+)$` for `label` and `session`. Refuse any run of 8 or more hex characters
anywhere, in either case.

---

## Checked and found sound

- **`program_weak_rungs` (e3a48f9).** Read and traced, not executed. It counts consecutive weak rungs since the last
  extension: refused, `valid-known`, `valid-restatement`, `conditional`, or every lemma a USE. `max(stall + 1, weak)`
  survives the reset to 0 when the next skeleton is adopted (harness.py:7723). So two weak rungs in a row stop the program
  at the default `program_stall` of 2. A `validated-unchecked` rung resets the count, and that is fine: it is not known to be
  known.
- **Web system prompts (4f0eac8).** `complete_web` accepts `system`, and only `ClaudeCliBackend` defines it. A foreign
  problem's literature call drops `WEB_LITERATURE_ADDENDUM` and uses `FOREIGN_WEB_SYSTEM_PROMPT`. Both prompts forbid Lean
  repositories. Benchmark and masked runs get no web caller (`_web_caller` is not attached, and `_literature_search` returns
  None).
- **evidence.py `cut`.** `Answer.total` survives the cache (`_entry` and `_cached` keep `total`), so cut searches are reported
  for cached answers too. A source that filters its own list (cutoff drops) over-reports a cut: wrong but safe. `cut` gates
  nothing, which is how finding 1 gets through.
- **GithubRepos and OPEN_CLAIMS (efbfbda).** `incomplete_results` is `failed`, never `empty`. `is_empty` needs a total of 0
  and a complete list. A control query (mathlib4) confirms both hits and empties. A missing or failed github or zenodo
  answer makes a theorem `unchecked`, never `not-found`. The owner of a repository appears only in the record id and URL,
  and those are not logged: `line`, `tally` and `errors` carry counts and causes.
- **result_feed.py.** A run whose `problem_input` has a slug is never published. An id outside 1-1217 still goes through
  `atlas_ids.resolve` and is dropped when it does not resolve.
- **Domain hooks in harness.py.** `saves_as_solved` is stricter than the old `not open`, and foreign problems never reach
  `knowledge/solved`. `cap_exit` and `exit_code`: no kind other than Lean can return 0, and science is capped at 3.
  `run_domain` logs only session, kind, status and seconds. `_execute` scrubs the folder and home paths from checker output
  before it reaches the verdict text.
- **`domain._lean` and `claim_status`.** `_lean` requires a matching id, statement and `spec_sha`, exactly one direction
  clear, and an audit PASS. `claim_status` mirrors `audit_passes`, and with no audit the result is `not-audited`.
- **Finite models, enclosures, LRAT/RUP, held-out ledger.** Read, with no defect found in the time available. These were
  red-teamed in r3-domain.md; I did not re-attack them.

Not run: the full test suites (`tests.test_domain`, `tests.test_engine`). The only suite I ran was `tests.test_evidence`
in WSL, as part of the sync: 89 tests, OK.
