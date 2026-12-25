# r1: can the harness take a problem that is not an Erdős problem?

Scope: what the code does today with a problem from outside erdosproblems.com, and the smallest change that would make it
general. No code was changed and no model was called.

Line numbers are for `harness.py` with sha256 `a17f07bb84e87b55…` (03:18 on 2026-12-25). The file was being edited during
this review, so look symbols up by name if a number is off. Every check below was rerun on that version.

Labels:
- **[R]** run: the real functions, on a scratch copy.
- **[S]** run with a stub model and a stub Lean. This shows routing, names, prompts and files. It says nothing about how a
  real model or real Lean would behave.
- **[C]** read in the code, not executed.
- **[I]** inference.

Quarantine: no transcript, notebook or residual of a time-split dev or test item was opened.

## 1. Bottom line

1. **There is one way to be right, and it is Lean.** A record, a finite model or a prediction has no verifier. Such a
   problem ends as `infrastructure_error`, or as `proved` for some Lean sentence that only LLM judges tied to the question.
2. **A foreign problem can be filed as an Erdős problem.** The knot `7_4` is reported as Erdős #7.
3. **Certificates are graded by their author, and a failing one does not block a claim.** This hurts Erdős work too.
4. **The research engine is already nearly general.** It accepts free text where the Lean statement goes [R]. What blocks
   it is the code around it, so the fix is one small module and about eight narrow hooks, not a rewrite.

Do findings 2 and 3 first. They are small, they are honesty bugs, and they matter whether or not the harness is generalised.

## 2. What happens today, by problem class

| | (a) knot / group theory | (b) logic / TCS | (c) record or construction | (d) science |
|---|---|---|---|---|
| Problem file | loads; nothing is validated | same | same; no field for the best known value | same; no field for data, metric or baseline |
| Id | `knot-u74` dies; `knot_u74` half works; a number works or collides | same | same | same |
| Literature | prompt sends the model to erdosproblems.com/{id}; OpenAlex limited to mathematics | CS papers filtered out | same as (a) | physics, chemistry and biology filtered out |
| Formalization | mandatory; may be possible | mandatory; machines and models must be encoded in Lean first | mandatory, though a checker is the natural statement | mandatory, and there is no faithful Lean statement of an empirical claim |
| Search | bounded Python search, or skipped by a floor read from prose | same | best fit of the four, but the certificate must be small enough for `decide +kernel` | no scipy or pandas, and scripts cannot read files |
| Best honest end | a Lean proof | a Lean proof | "certified bound" from a check the model wrote | none exists |
| Worst end | filed under an Erdős number | same | `CERTIFIED` from `print('CERTIFIED')` | `outcome=proved verified=True` |

Stub trace of ten specs [S]:

| id | result |
|---|---|
| `"knot-u74"` | all 6 candidates fail (illegal Lean name), 3 formalize calls spent, `infrastructure_error`; a brief is still written |
| `"knot_u74"` | exit 0; saved as `knowledge/solved/Erdosknot_u74.lean`; never published |
| `"7_4"` | exit 0; publisher row `{'problem': 7, 'stage': 'mechanically_verified'}` |
| `"12"` (not Erdős #12) | publisher row `problem: 12`; writes `knowledge/solved/Erdos12.lean`, `atlas-data/briefs/12.md` |
| `"9001"`, `9002` | exit 0; never published, with no message |
| `"9003"` (single axiom, "checked to 10^10") | search skipped as futile |
| `"9004"` (3D Ising exponent) | `outcome=proved verified=True`, saved under `knowledge/solved/`, for the stub theorem `1 = 1` |
| `"273"` (not Erdős #273) | publisher row `problem: 273`; overwrites #273's brief |

In the `9004` row the stub faithfulness judge said "faithful". A real judge might well refuse. The point is that nothing
else in the code would.

## 3. Findings, ranked

### G1. No verifier except Lean, so non-Lean problems fail as infrastructure or pass as proofs

**Evidence**
- `run()` always calls `stage_formalize` (9537; also 9525 and 10209). If nothing compiles it raises `SystemExit` (8580),
  recorded as `infrastructure_error` [S].
- `stage_discover` returns `None` without `state["statement"]` (8116), so the engine cannot start from a question alone [C].
- `stage_verify` (9329) checks the Lean proof thoroughly, but the link from the English question to the Lean statement is
  LLM judgement: a crosscheck that ranks candidates and cannot reject them all, then one `faithful` call [C]. A reading
  marked `risky` is logged and does not block [C].
- The publisher's `OUTCOMES` (`result_feed.py:19`) and `run_summary_line` (14791) have no word for a non-Lean result [C].

**Consequence.** Classes (c) and (d) cannot succeed honestly. A theorem about a toy model of the Ising question comes out
with the same exit code as a proof of a conjecture.

**Fix.** Section 4. **Effort:** M (about 300 lines of new module, 60 of hooks).

**Test.** A spec with a certificate verifier finishes with no formalize call. For every non-Lean verdict in the table, the
exit code is not 0 and `verified` is not True.

### G2. Foreign problems are filed under Erdős numbers

**Evidence**
- `result_feed.summarize` (47-53): when the id is not all digits, it takes the first digits after `erdos` in the run path.
  Run directories are `<ts>-erdos{pid}` (7595), so `7_4` becomes 7 [S].
- Any id from 1 to 1217 is taken as a catalogue number [S]. No code checks `url` or any source field [C].
- `atlas_search_floor` (2195) looks the number up in `reviewed.json`. A foreign problem numbered 366 or 287 has its search
  skipped because of the Erdős problem's floor [R].
- `stage_brief` writes `atlas-data/briefs/{pid}.md` (about 12846) and folds in that number's Atlas findings [S].
- `stage_verify` (9407) saves to `knowledge/solved` when `not self.problem.get("open")`. **A missing `open` key means
  "already solved".** 16 of the 45 problem files lack the key; all 16 are Erdős files where that reading may be intended.
- `resolution.build_claim_lean_run` builds its problem without `open`, so a verified partial claim on an open problem
  would be saved as a solved problem and harvested for lemmas [C]. This affects the live campaign.
- Python reads `int("7_4")` as 74, so the same knot also resolves to Erdős #74 in `atlas_ids.resolve` [R].

**Consequence.** A false public record: "Erdős #7, mechanically verified". It also contaminates the Atlas and the lemma store.

**Fix**
1. Publish only if the spec says `source.catalogue == "erdosproblems"`. Delete the path fallback for new runs.
2. Give foreign problems an internal number from 20,000,000 up. `erdos_<digits>` regexes and directories then keep working,
   and no number collides with the catalogue or with the campaign's claim ids (10,000,000 + n·100 + k). People see the slug.
3. Save to `knowledge/solved` only when `open is False`. Add `"open": false` to the 16 files after checking each one, and
   `"open": true` in `build_claim_lean_run`.

**Effort:** S. **Test.** Ids `7_4`, `12`, `273` with a foreign source give publisher row `None` and touch no catalogue
file. A spec without `open` is refused. A claim run never writes `knowledge/solved`.

### G3. Certificates are self-graded, and a FAILED certificate does not stop a claim

**Evidence**
- `certificate_checks` (5001) runs a checker written by the same session that makes the claim. A script containing only
  `print('CERTIFIED')` is CERTIFIED [R].
- `CERTIFICATE_ADDENDUM` promises "A claim whose checker fails is treated as unproved" (4558). `engine_status` (5059) never
  looks at the check. With stub judges that accept, a claim whose checker **FAILED** came out `validated-new`, and
  `engine_complete` returned it as the complete answer [S].
- The judges are shown the checker's output, so they may catch it. Only `resolution.claims_for_lean(certified=True)`
  enforces it in code [C].
- The safety screen reads comments as code. `# energy of the system (N=32 spins)`, `# axiom system (S)`,
  `# a covering system (mod 12)` and `# default (T=1)` are each refused, and the refusal is recorded as FAILED [R].
- `stage_construct` (10349) has the same gap: Lean confirms `construct_check = true`, but nothing confirms that
  `construct_check` states the problem's property. `def construct_check : Bool := true` would pass the mechanical part [C].

**Consequence.** Bogus certificates pass and honest ones fail on wording. Enforcing FAILED before fixing the screen would
throw away good claims, so do both together.

**Fix**
1. Screen the parsed code (`ast`), or strip comments and strings before the token scan. Keep the import allowlist as it is.
2. Record `REFUSED` separately from `FAILED`.
3. In `engine_status`, FAILED or MISSING caps a claim that declares a certificate at `unjudged`.
4. Rename the model-written verdict to `self-checked`. Keep `certified` for operator-frozen checkers (section 4).

**Effort:** S (about 40 lines). **Test.** The five scripts above, plus accepting judges with each check verdict.

### G4. Non-numeric ids silently disable half the pipeline

**Evidence**
- `HYP_RE` (13304) needs `erdos_<digits>_hyp_`. On the same skeleton, id `9001` gives one hypothesis and sorry-free glue;
  `knot_u74` gives no hypotheses and glue marked as having a hole [R]. So every deductive skeleton is rejected, after the
  plan has been paid for [I].
- Also digit-only: operator guidance (7889, ignored without a message), the results library (8100 and 8227, `ValueError`
  swallowed), `cmd_regress` (13021), helper layout (2982), `learning.py:20`, `--problem <id>` (13530) [C, partly R].
- A JSON integer id raises `TypeError` where paths are built (10288, 10453, 12899), after the money is spent. The path
  expressions were run [R]; the whole stages were not.
- `_results_library_block` is defined twice (8089 and 8216); the second silently wins [C].

**Consequence.** The run looks normal and is much weaker.

**Fix.** The internal number from G2, plus validation at load: id is a string, a slug matches `[a-z][a-z0-9-]*`. No regex
has to change. **Effort:** S. **Test.** A slug problem reaches the deductive loop with its hypotheses recognised.

### G5. Prompts and literature assume Erdős and mathematics

**Evidence**
- About 30 prompt sites say "Erdős problem" or `erdosproblems.com #{id}`, among them formalize (1097), assess (1301), prove
  (1179), the faithfulness comparison (2547), intent (7373) and brief (12729). Every traced run sent them [S].
- `WEB_LITERATURE_ADDENDUM` (1574) tells the model to open `erdosproblems.com/{pid}`. For a foreign `12`, that is another
  problem's page and forum. `WEB_SYSTEM_PROMPT` (377) allows only that site, arXiv and MathOverflow.
- `_literature_search` (8328) hard-codes `primary_topic.field.id:26`. One live query, "protein folding structure
  prediction", returned three unrelated mathematics papers and a count of 3,326 [R]. The planned comparison with and without
  the filter did not complete: OpenAlex answered 429 to every other request.
- An empty search leads to `"settled": False, "why": "no works found"`. That is "we did not look" reported as "not settled" [C].
- `known_search_floor` (2164) reads magnitudes from prose: "all samples up to 6 x 10^23 particles" becomes a floor of 6e23 [R].

**Consequence.** For classes (b) and (d), "new" means "no mathematics paper found". Novelty claims there are worthless today.

**Fix**
- Relabel at `_outbound` (7911). The existing `mask_prompt` already removes every Erdős and erdosproblems mention from all
  33 templates tested, but leaves "Lean 4" in most [R]. A foreign non-Lean run needs a second substitution for the
  statement heading.
- `_outbound` does not see everything: the novelty web check (8346), the fallback reviews (12481, 12702), the retrospect
  (12986) and all system prompts bypass it [C].
- Take the OpenAlex field and allowed sites from the spec. Report `not searched` separately from `nothing found`.
- Skip prose floors for foreign problems; accept only a floor field in the spec.

**Effort:** S-M. **Test.** No Erdős text in any foreign prompt, web and system prompts included. Prompts for existing
Erdős problems stay byte-identical.

### G6. Science sessions cannot do science

**Evidence**
- `EXPLORE_MODULES` (2359) adds only numpy, sympy and networkx to the search allowlist. scipy, pandas and z3 are refused,
  and scripts may not open files, so a session cannot read a dataset [R].
- `sandbox_prefix` (1382) returns `[]` on Linux [R] and, by the same test, on any system but macOS [C]. Off macOS only the
  text screen protects a held-out set, and CLAUDE.md records that a name built at runtime gets past it.

**Consequence.** Held-out evaluation is impossible today, and on this machine it would not be trustworthy.

**Fix.** The harness, not the script, loads the training data and passes it in as a read-only module. The held-out file
never enters the sandbox: an operator-run scorer reads it after the prediction is frozen. **Effort:** M.
**Test.** A script that tries to reach the held-out path by any route gets nothing; the scorer refuses an unhashed prediction.

### G7. Smaller points

- **Windows.** `main()` uses `signal.SIGHUP` (15369), so native Windows fails with `AttributeError` before almost every
  subcommand [R]. `campaign.py`, `long_compute.py` and `result_feed.py` import `fcntl` [C]. WSL works.
- **The strongest tiers are Erdős-only.** `resolution.py prep` needs a formal-conjectures file, so screen, scout, deep and
  program never see a foreign problem [C].
- **`campaign.py` already has the right rule**: "empirical/literature evidence cannot be a proof dependency". Reuse it.
- **To check, outside this lens:** the publisher showed `outcome: running` for finished stub runs, perhaps because the brief
  is logged after `DONE` is written. Not confirmed on a real run.

## 4. The smallest general design

One new module, `domain.py` (about 300 lines), and narrow hooks. Existing Erdős problems take the same path as now.

### 4.1 Problem spec

```json
{
  "schema_version": 2,
  "id": "ramsey-like-record",
  "domain": "combinatorics",
  "source": {"catalogue": null, "ref": "Author, Title, 2025", "url": "https://…"},
  "statement": "…",
  "open": true,
  "question_kind": "find-object",
  "success": "an object of size >= 43 accepted by the checker",
  "known_best": {"value": 42, "direction": "max", "source": "…", "as_of": "2026-12-01"},
  "verifier": {"kind": "certificate", "checker": "checkers/x.py", "sha256": "…", "seconds": 600},
  "literature": {"openalex_fields": [26, 17], "sites": ["arxiv.org"]},
  "data": null,
  "assistance": []
}
```

- `domain`: math, logic-tcs, combinatorics or science. `question_kind`: prove, decide, find-object, optimise or predict.
- `open` is required: true, false or `"unknown"`. It is never defaulted.
- `success` is fixed before the run. `known_best` carries a source and a date, because a record is only a record against them.
- `data`, for science: training path, sha256 of the held-out file, metric, threshold, baseline, seeds, looks allowed (default 1).
- Old files load through a shim: a number from 1 to 1217 **and** an erdosproblems.com url means catalogue `erdosproblems`.
  All 45 current files qualify. Benchmark aliases and campaign claim runs carry synthetic ids and are written by code, so
  their two writers must pass an explicit `source` too, or the loader would refuse them. Anything else must use the new
  schema, or loading fails with a clear message.

### 4.2 Verifier interface

`verify(spec, artifact) -> {kind, status, scope, checker_sha256, artifact_sha256, trusted_base, log}`

- **The model supplies data, never the checker.** The operator writes the checker (or reviews a drafted one) and freezes
  its hash before the run. A changed hash voids the result.
- **A checker must earn trust first**: accept a known good artifact, reject a corrupted copy, reject an empty one.
- **`scope` is mandatory**: the range, size, encoding or conditions actually covered.
- Statuses come from this table in code, never from model text:

| Verifier | Accepts | Highest status | Never means |
|---|---|---|---|
| Lean + `audit.py` | a proof of the frozen statement | `proved` | that the statement is the question asked |
| SAT proof (DRAT/LRAT), independent checker | CNF + proof | `unsat-certified` for that CNF | anything about the problem, unless the encoder is frozen and reviewed |
| Certificate checker | an explicit object | `object-certified` (existence, or a one-sided bound) | optimality or a universal claim |
| Finite model | operation tables | `refuted-by-model`; `exhausted-to-n` with a checked coverage list | the infinite case |
| Exact or interval arithmetic | enclosures, exact identities | `enclosure-certified` | a limit or asymptotic claim |
| Held-out data | frozen predictions | `prediction-supported` / `prediction-failed` | a mechanism, a law or a proof |
| Simulation | code, seeds, parameters | `simulation-consistent` / `simulation-inconsistent` | a statement about nature |
| Checker written by the model | script | `self-checked` | certified |
| LLM judges only | text | `refereed-informal` | verified |

Class (b) needs **case manifests**. "Smallest single axiom" means one derivation plus an exclusion for every shorter
candidate. A manifest lists the cases, each with its own artifact, and a separate checker confirms that the list is
complete. Any undecided case keeps the result at `partial`, with the open cases named. Busy-beaver work has the same shape:
a step count for each halting machine, a non-halting certificate for each of the others.

Build the certificate, finite-model and exact-arithmetic kinds first. They need only the standard library, and the
coordinator's log says this machine started without Lean, so they are what can give machine-checked results here now. SAT
proofs need a proof-producing solver and a checker, which the operator must install.

### 4.3 Hooks

| # | Where | Change |
|---|---|---|
| 1 | `Harness.__init__` (7588) | `domain.load_spec`; internal number for foreign problems |
| 2 | `_outbound` (7911), plus the bypasses in G5 | relabel foreign prompts |
| 3 | `run` (9537), `stage_discover` (8116) | non-Lean verifier: skip formalize, give the engine the question and the verifier contract, then `domain.verify` |
| 4 | `engine_status` (5059) | a failed or missing certificate caps the claim |
| 5 | `result_feed.summarize` (47) | publish catalogue problems only |
| 6 | `stage_verify` (9407) | `knowledge/solved` only if `open is False` |
| 7 | `_literature_search` (8328) | field filter from the spec |
| 8 | `run_summary_line` (14791), brief | add `claim_status=` and `scope=`; `verified=` stays Lean-only |

For hook 3 the engine needs no new code path: `engine_run` completed a round with "(no Lean statement: free text)" in place
of the statement [S].

### 4.4 Rules that keep a finding from being dressed as a proof

1. Only Lean plus audit may give exit 0, `verified=True`, `proved`, or an entry in `knowledge/solved`. Everything else
   exits 3 (partial) with its `claim_status`.
2. A Lean theorem about a model of nature is a theorem about the model. In `science` its status is `proved-about-model`,
   exit 3, with the modelling assumptions listed.
3. Metric, threshold, baseline, seeds and analysis are hashed before any session starts. Changing one starts a new run.
4. The proposer never sees held-out data. Every look is logged and counted; after the allowed number the result is
   `exploratory`. No held-out run where `sandbox_prefix` returns `[]`, unless the file is off the machine.
5. A prediction must beat the stated baseline, not just the threshold.
6. Empirical evidence is never a premise of a proof (the existing `campaign.py` rule).
7. "New" requires a search in the right field. Otherwise it reads `novelty: not searched`.
8. Failures are recorded as fully as successes. `claimEligible` stays false for every foreign result until a human reviews it.
9. Briefs and summaries quote the status and scope from code. The model may explain them but not choose them.

## 5. Tests to write first, in this order

1. `7_4`, `12` and `273` with a foreign source are never published or filed under a catalogue number.
2. A missing `open` is refused, and a claim run never writes `knowledge/solved`.
3. A FAILED, MISSING or REFUSED certificate never yields `validated-new` or a complete answer.
4. `# energy of the system (N=32 spins)` in a checker is not a failure; real `os.system(` still is.
5. Over the whole status table, no non-Lean verdict gives exit 0, `proved` or `verified=True`.
6. Each verifier rejects a corrupted artifact, an empty artifact and a changed checker hash.
7. `print('CERTIFIED')` reaches at most `self-checked`.
8. Prompts for all 45 existing problems are byte-identical before and after.
9. A foreign run's prompts, web and system prompts included, contain no Erdős or erdosproblems text.
10. A slug problem's skeleton has its hypotheses recognised.
11. A second look at held-out data is recorded and downgrades the result.
12. The literature filter follows the spec, and a failed search reads "not searched".

Tests 1-4 cover bugs that exist now and can land without the design.

## 6. Order of work

1. G2 and G3 with tests 1-4 (S). Worth doing even if nothing else is.
2. `domain.py` with the spec, the status table and the certificate verifier, plus hooks 1, 3 and 8 (M).
3. One end-to-end pilot in class (c), on a **known** record with a small checker, to see that the path works and that a
   corrupted object is refused. Then an open one.
4. Finite-model verifier and case manifests, then a class (b) pilot (M).
5. Relabelling and the literature fields: hooks 2 and 7 (S-M).
6. Science last (M-L). It needs isolation this machine does not have.

Not recommended: renaming `erdos_` throughout, a plugin framework, or model-written checkers with an LLM reviewing them.

## 7. Not established

- No real model or Lean run was made. How often a real faithfulness judge would refuse a poor formalization is unknown.
- How much the mathematics-only filter hides is not measured; OpenAlex rate-limited the comparison.
- The engine's quality on non-mathematical questions is untested. It accepts them; that is all that was shown.
- The line estimates for the design come from reading. Nothing was prototyped.

Scratch scripts, temporary: `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\gen\` (`main.py`, `drive.py`,
`probe.py`, `eng.py`, `mask.py`, `oa.py`).
