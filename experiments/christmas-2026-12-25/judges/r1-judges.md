# r1: judging the judges

Scope: the research engine's validity, novelty and settles judges in `harness.py`, and what the repo's own data says about
their error rates. No model calls were made and no code was changed. Line numbers are for the tree as of 2026-12-25.

Labels used below:
- **[R]** reproduced offline by calling the real functions (script in section 6).
- **[C]** read in the code, not executed.
- **[D]** counted from files in the repo.
- **[I]** inference.

Quarantine: no transcript, notebook or residual of a time-split dev or test item was opened. Dev figures come from
`RESULTS.md` and result rows.

## 1. Bottom line

1. **The validity judges' false-accept rate has never been measured.** The repo shows no false accept, but only about 13-15
   accepted claims ever met an outside check, and those were picked for strength. Zero in 13 allows a true rate up to 21%
   (one-sided 95%).
2. **Status bookkeeping can promote a claim that no judge accepted in its final form.** Five separate paths do this, all
   reproduced. The worst: a valid *refutation* of a lemma makes everything resting on that lemma valid.
3. **The adversary adds almost nothing over the referee**: 1 extra catch in 90 judged claims, at the same price.
4. **Known false accepts are all about novelty**, and repeated judging did not fix them, because the error is shared recall.

Fix the bookkeeping first (hours, no model cost), then build the calibration set, then decide which judges to keep.

## 2. What the existing data says

### 2.1 Validity

Six `IDEAS.md` files under `experiments/idea-engine-2026-10-02/evidence/` (455 v1 and v3, 1203, 153, 156, 435-hardstep) hold
90 claims with both verdicts **[D]**:

| | adversary: not broken | adversary: broken |
|---|---|---|
| referee: valid | 60 | 1 |
| referee: invalid | 17 | 12 |

- Of 30 rejections the referee made 29 (97%, 95% CI 83-100%) and the adversary 13 (43%, CI 26-63%).
- Only 1 of 90 came from the adversary alone (CI 0-6%): #1203's U(c) claim, whose hypothesis fails for non-integer x.
- These are agreement figures, not accuracy. "Rejected" is not known to mean "wrong".
- A capture-recapture estimate gives about 31 real errors, so about 1 missed. It assumes the two judges err independently.
  They share model, inputs and lack of tools, so this is a floor and should not be quoted as an estimate **[I]**.

Pass rates **[D]**:

| population | passed | broken |
|---|---|---|
| 46 open-problem engine runs (last row per run) | 209 | 81 |
| build-track rungs, #873 and #691 | 60 | 2 |

The rung pass rate (97%, CI 89-100%) is far above the general 72%. Either the pre-checked lemmas make rungs sound, or the
assembled-rung judge has little power. The data cannot tell which.

**Accepted claims that later failed on validity: 0 documented.** The denominator is small:
- Lean-verified: #1125, #419 (twice), #769, #655 unassisted; #888, #457 and the #435 hard step with operator help.
- Checked by hand or numerically by an earlier operator: three constants (0.80024, 0.86429, 1.584), the #401 and #618 proofs,
  and #152's C9 and C7g1.
- Some items overlap, so I count 13-15. Upper bounds for 0 failures: 21% (n=13), 18% (n=15).
- The lean-claim tier attempted 7 more: **0 of 7 verified**, about $152 in total. All are partial certificates or caps, none is
  a refutation. That is no evidence either way. `resolution.py:1149` records only "verified" or "not verified", and a search
  of that file found no path that sends a Lean-side refutation back to the engine ledger.

**Rejected claims that were right: 3 documented, all caused by the harness and not by judgment:**
- #455 r1s3/C1: header `PROOF.` was not recognised, so the proof landed in BEYOND and was clipped.
- #455 deep C1: the proof section was not attached at first parse.
- #152 C9: broken because the lemmas it cites were not shown; it passed once they were.

**Real catches** (so the judges do have power): #455 exponent swap and off-by-one, #455 deep C2 and C4, #152 C5 sign error,
#1203 U(c), two search-floor raises on #273.

**Whole-problem direction is untested.** In calibration-train-v2r1, none of the 18 wrong-direction attempts claimed to be
complete, and 15 settling answers with known truth were all on the right side. "No referee was fooled" therefore has a
denominator of zero for complete proofs of false statements.

### 2.2 Novelty: at least 5 false accepts, plus one near miss

| item | judges said | reality |
|---|---|---|
| #1179 r1s3/C1 | new, significance 2 (4 of 4 on replay) | weaker than Erdős-Hall 1976 |
| #769 deep/C1 | significance 3, "new-math" twice | weaker than two posted 2026 claims |
| #32 line | new, significance 3 | claimed in arXiv:2610.14127 |
| #695 P(21) | record | already in OEIS |
| #1199 | open | settled by arXiv:2607.17333; $83 spent |
| #120 | stopped in time | would have been a sixth |

- The error is missing knowledge shared by every draw. Four identical replays gave four identical wrong answers.
- On 388 distinct targets rated by two judges on the novelty scale **[D]**, the verdict agrees 94% of the time (kappa 0.87) and
  significance 84% (kappa 0.73). High agreement plus shared errors means the second draw mostly buys false confidence.
- The one place where the second draw helps is the 14 of 388 `new`/`routine` splits (4%).

## 3. Ranked findings

### F1. A refutation stands in for the lemma it refutes [R] - P0, about 1 hour
- **Where:** `gap_close` (inside `engine_gap_phase`, 6374) sets `refutes` on a REFUTED result but also always sets
  `repaired_from`. `_claim_supersedes` (5081) falls back to `repaired_from`, so the refutation counts as a version of the lemma.
- **Reproduced:** C5 broken, C9 cites C5, the gap session proves "C5 is false" and the judges accept that. C9 becomes
  `valid-restatement` and `engine_complete` returns it. If the refutation repeats the lemma's statement (the engine's own
  convention), C9 is **never re-judged**: 0 referee calls. `engine_chain_text` then prints the counterexample as "LEMMA C5 (its
  corrected version C5g1)".
- **Why the tests miss it:** `test_a_refuting_gap_session_leaves_the_claim_conditional` scripts an adversary that breaks the
  refutation too, so the accepted case never runs. The unit test above it builds the claim without `repaired_from`.
- **Consequence:** the strongest possible evidence against a chain turns it into a "complete" one.
- **Fix:** `_claim_supersedes` returns None when `refutes` is set, and `engine_resolve` marks claims that cite a refuted lemma as
  `broken` ("rests on refuted C5"), not merely conditional.
- **Test:** the existing test with a judge that accepts the refutation. Also audit old ledgers for claims with `refutes`.

### F2. A cited REFUTED claim is shown to judges as true [R] - P0, about 1 hour
- **Where:** `engine_lemmas` (5171) returns only id and statement; `lemma_context` (5186) says "take each exactly as stated".
- **Reproduced:** C2 REFUTED "every maximal set has even size" (accepted). C1 argues "by C2, |A| is even". C1 stays
  `validated-new`, and the referee is told the false statement is given.
- **Fix:** carry the claim's status and print "[C2] is FALSE: ..." when it is REFUTED. Same in `engine_chain_text` (7237) and the
  lemma list in the gap prompt.

### F3. A narrowed repair lifts claims judged against the stronger lemma [R] - P0, 2-3 hours
- **Where:** `engine_resolve` (5124) accepts *any* valid version of a cited id. The gap phase re-judges a dependent after a
  lemma's statement changes only if that dependent was still broken or conditional when candidates were chosen, and by then
  `engine_resolve` has already lifted it.
- **Reproduced:** C5 "for all n >= 1" is broken; repair C5r says "for all n >= 10^6"; C9 uses n = 1. C9 becomes unconditional
  `validated-new`, although its stored `lemma_hash` no longer matches.
- **Fix:** in `engine_resolve`, compare the stored `lemma_hash` with the current one. On a mismatch the status is `conditional`,
  reason "lemma changed", until re-judged. The hash already exists, so this costs no calls in the normal case.

### F4. Many citations are invisible, so chains look unconditional [R] - P1, half a day
- **Where:** `CITE_RE` and `claim_citations` (5089).
- **Reproduced misses:** "C1-C3" loses C2. "Claim 2", "C_2", "C₂" and "claims 1, 2 and 5" yield nothing. Everything after the
  *last* end mark is dropped, so "Proof of the sub-claim. ∎ Now combine: by C2 and C5" cites nothing.
- **Cross-notebook:** `r1s1/C2` cited from the deep session is dropped if that session has no C2, and attributed to its own
  unrelated C2 if it has one. Deep and marathon sessions are told to reuse earlier notebooks, so this is a normal pattern.
  A deep theorem resting on a *broken* r1s1/C2 stays `validated-new`.
- **How often [D]:** 4 of the 60 accepted claims mention another notebook. In 1203 `deep/C1`(d), "follows from (b) and
  r1s1/C1" is a real dependency (and r1s1/C1 was valid). I found no accepted claim made wrong by this.
- **Fix:** accept `session/Cn`, ranges, subscripts and "Claim n"; resolve cross-notebook ids over the whole ledger; treat the last
  end mark as final only if under about 300 characters follow it. Better: have sessions write a `USES:` line and flag any
  difference from the parsed list.

### F5. Verdict parsing loses rejections but not acceptances [R] - P1, 2 hours
- **Where:** `json_tail_any` (3445) uses strict `json.loads`. An accept is `{"valid": true, "first_error": null}` and always
  parses. A reject must describe an error, and one LaTeX backslash (`\sum`) makes it invalid.
- **Reproduced:** such a reject returns `{}`, giving status `unjudged`, no objection text, not fixable, never repaired. If an
  earlier example block exists in the reply, the parser falls back to it, and **a rejection reads as an acceptance**.
- **How often [D]:** only 2 `unjudged` claims in the 46 runs, so it is rare so far.
- **Related [R]:** `engine_status` (5019) ignores contradictions. `valid: true` with a non-null `first_error`, and `broken: false`
  with `severity: "fatal"`, both pass.
- **Fix:** escape lone backslashes and retry; never fall back past a malformed last block; treat a contradiction as unjudged; ask
  once more for a clean verdict when one is unjudged.

### F6. The prompts tell the judge the answer [C, R for the program case] - P1, 1 hour plus calibration
- NOVELTY_PROMPT (from 4196): "two referees found no error". SETTLES_PROMPT (from 4220): "Its proof has passed a referee and an
  adversary; do not re-check the proof."
- `_claim_text` (5202) puts the author's pitch in every validity prompt: "the team says it goes beyond the known results as
  follows ...".
- `program_assemble` (6881) sets that pitch to "a complete argument assembled ... from lemmas each of which passed a referee and
  an adversary". The referee *and the adversary* of the program's final theorem both read this.
- **Fix:** drop `beyond` from referee and adversary prompts; give it to the novelty judge only. Let the settles judge say
  "I noticed an error". Whether the leak changes verdicts is unmeasured; use it as an arm of the calibration.

### F7. The adversary and the second draws are not independent evidence [D, C] - P1, decide by calibration
- Referee and adversary are the same model with the same text. `complete` (371) runs with `--tools ""`, yet the prompts ask them
  to "recompute every calculation" and "test the key lemmas on small cases". They can only do that in their heads.
- 16 of the 60 accepted claims mention computation in the proof (keyword match) **[D]**. No judge can re-run it.
- **Fix:** give the adversary's budget to a judge that differs in kind: one that writes a script testing the statement and each
  numeric claim on small cases, run in the existing sandbox.

### F8. Repeated judging until something passes [C] - P2, half a day
- A claim can be judged at first, after one repair, after each of 2 gap rounds, and again with lemmas in view. Program lemmas are
  attacked afresh each cycle. The first pass is final and earlier rejections are not shown.
- The guard meant to stop this compares two free-text objections for exact equality (`_objection(new) == _objection(cur)`), so it
  practically never fires.
- **Size [I]:** if a flawed claim passes one look with probability 10%, four independent looks pass it 34% of the time, and
  eight 57%. Real looks are correlated and proofs do change, so these are upper-end figures.
- **Fix:** store the number of looks and every past objection. After a rejection, the next judge must say whether each earlier
  objection is answered. From the third look, require two passes.

### F9. The highest-stakes claim skips the literature check [C] - P1, 1 hour
- `engine_program.finish()` calls `literature_check` for build-track rungs (6978) but not for the settle-track final (6993), the
  claim that says the whole problem is solved. Given section 2.2, that is where a memory-only "new" does most harm.
- **Related [R]:** the literature check demotes by writing `status`, but `engine_resolve` restores `own_status`. A claim demoted
  *after* its first resolve returns to `validated-new`. This affects old rungs re-checked at 7004.
- **Fix:** check the settle-track final too, and write demotions to both fields.

### F10. Repairs are judged without their lemmas [R] - P1, 30 minutes
- `engine_repair` (5048) calls `engine_validate` with no `lemmas`, and the repair prompt does not show them either. This is the
  #152 C9 false-reject cause again, on the repair path.
- **Fix:** pass `engine_lemmas(...)` to both, and store `lemma_hash`.

### F11. Silent truncation before judging [R] - P2, 2 hours
- `parse_claims` (4832) cuts statements at 3000 characters with **no marker**. In the test the conclusion disappeared.
- Proofs over 24,000 characters lose the middle (with a marker), and attached certificate text shares that room.
- Headers `Proof:`, `**Proof.**` and `PROOF of (a):` are not recognised, so the proof goes into BEYOND, which is capped at 1500.
  This happened to #455 r1s2/C3: stored proof length 0, proof text in BEYOND, accepted by both judges.
- **How often [D]:** the longest of 122 proofs in the evidence files is 8,435 characters, so the 24,000 clip has not bitten there.
  Assembled chains are longer and were not available to me.
- **Fix:** accept the header variants; mark every cut; refuse to accept a claim with an empty proof or a cut statement.

### F12. Long chains need per-piece error rates nobody has shown [I] - P2
- #873's line has 52 valid rungs and the two lines have 131 "established" lemmas, none Lean-verified. `program_assemble`
  hard-codes lemmas as `valid-unrated`, with no link to later changes in their source.
- If 2% of accepted pieces are wrong, a 20-piece chain is sound 67% of the time and a 61-piece chain 29%. At 0.5%: 90% and 74%.
- **Fix:** print the chain length and that figure beside each rung. Send the most reused lemmas to Lean or scripts first.

### F13. A corrected lemma can be refused as "already refuted" [R] - P2, 30 minutes
- `_norm_statement` (6697) drops relation and quantifier symbols: "f(n) ≤ 3 for all n" equals "f(n) ≥ 3 for all n", and
  "∀ε ∃N, a_N < ε" equals "∃N ∀ε, a_N > ε".
- After "f(n) < 3" is refuted, `program_resolve_plan` (6769) rejects a plan using the corrected "f(n) ≤ 3". This is a false reject
  of exactly the repair one wants.
- **Fix:** map relations and quantifiers to words before stripping symbols.

### Checked and sound
- A missing or failed verdict gives `unjudged`, never accepted.
- Both settles judges must agree. A judge that does not answer withholds "new".
- Program lemmas are judged against the lemma's own statement, so a weaker result cannot establish one.
- Circular citations stay conditional.

## 4. The calibration instrument

Home: `benchmarks/judges/validity/`, beside the existing `judge_eval.py` pattern.

### 4.1 Items: 80 base claims, two versions each

Each base claim gives a **sound** and a **flawed** version, in the engine's own format (STATEMENT, STATUS, TYPE, PROOF).
Split by base claim: 40 for development, 40 held out and opened once per protocol decision.

| source | count | why the truth is known |
|---|---|---|
| Lean-checked lemmas (`knowledge/lemmas.jsonl`, 93; `knowledge/solved`, 19 problems) | 30 | the statement is certified; the informal proof is written from the Lean steps |
| Fresh variants of textbook lemmas with altered constants or hypotheses | 30 | script check on small cases plus a short proof; cannot be recalled |
| Engine claims from train or open problems with a checkable core | 20 | re-derived by script; real style and length |

None of the problems in the first row is a dev or test item in `pool.json` (checked).

**Flaws, 10 bases each, one flaw per item:**
1. quantifier swap
2. off-by-one or missed boundary case
3. uniformity (a constant that depends on the parameter)
4. circular lemma
5. cited theorem with an unmet hypothesis
6. false computational claim ("checked to 10^6")
7. wrong asymptotic or lost log factor
8. lemma used beyond what it states, inside a chain (this also exercises F2-F4)

In about half, the statement stays true and only the proof is broken; in the rest the statement becomes false. Record which,
because a judge that only tests the statement passes the first kind.

### 4.2 Making it, and hiding it
- **Edit both versions.** The sound version also gets one local rewrite that preserves validity. Otherwise "was edited" is the tell.
- **Three roles, separate contexts:** a writer, a corruptor, and a checker who confirms the flaw. Where the statement is false, a
  script must exhibit the counterexample. Drop an item when the checker disagrees; do not argue it into the set.
- **Store the key away from the judges.** Items get random ids in `items.jsonl`. The key (truth, type, flawed step) stays *outside
  the repo tree*, with only its SHA-256 in LOG.md before judging. This matters today: judges run as subagents can read files.
  Run them without tools, except in the script protocol, where they get an empty sandbox.
- **No hints:** no "test" or "calibration" wording, never both versions in one context, shuffled order, share of flawed items not
  disclosed.
- **Tell check before use:** a classifier on length and wording, and a model asked "was this text edited?", must both score near
  chance (AUC under 0.6). Otherwise rebuild.
- **Live canaries:** slip one known-flawed claim into real engine batches now and then. This is the only check on field conditions.

### 4.3 Scoring
- **False accept:** flawed and accepted. **False reject:** sound and rejected.
- **Lucky reject:** flawed and rejected for a reason that is not the planted step or a consequence of it. Report separately. A judge
  that rejects everything looks perfect without this.
- **No verdict:** its own column, never merged.
- Exact binomial intervals, by flaw type and proof length. Treat the base claim as the unit when versions are pooled.
- Compare protocols on the same items with McNemar's exact test.

What the sample size buys (computed):

| flawed items | misses | one-sided 95% upper bound on false accepts |
|---|---|---|
| 40 | 2 | 15% |
| 80 | 6 | 14% |
| 80 | 2 | 8% |

Power to separate protocols that disagree on 14% versus 2% of items: 30% with 40 items, 58% with 60, 75% with 80. Forty items can
reject a bad judge but cannot rank two decent ones. Per-type results (10 items) are descriptive only.

### 4.4 Protocols
Run all on the development half, equalise by cost, and take at most three to the held-out half.

| | protocol | question it answers |
|---|---|---|
| A | single referee | baseline |
| B | referee + adversary | current practice |
| C | two referees, either rejects | is B better than simply asking twice? |
| D | "find the first wrong line", with a verdict for every step | does forced localisation help? |
| E | blind re-derivation: prove or refute from the statement alone, then compare | is independence worth the price? |
| F | script spot-check of the statement and each numeric claim | does a different kind of evidence help? |
| G | cross-examination: judge asks 3 questions, a fresh "author" answers, judge decides | does it expose gaps, or persuade? |
| H | A without the BEYOND line and "passed" wording | size of the F6 leak |
| I | original against flawed, side by side | **diagnostic only**: shows whether the flaw is visible at all |

### 4.5 Decision rule (write into LOG.md before the first call)
1. **Gate:** a protocol is usable if, on held-out items, the upper bound on false accepts is at most 15% and false rejects are at
   most 20%.
2. **Choose** the cheapest usable protocol. Replace it with a dearer one only if McNemar gives p < 0.05, or if it catches at least
   a third of the cheaper one's misses at no more than twice the cost.
3. **Keep the adversary** only if B beats C at equal cost. My prediction: it does not, and A + F wins.
4. **If none is usable,** the engine must stop calling claims "valid" on judges alone. Say "not refuted by a referee".
5. Re-run A on a model change. All earlier data is Opus 5.5 or older; today's judges are Opus 5.6.

Turning rates into trust: about 35% of claims reaching the judges are flawed (30 of 90 were rejected). With 10% false rejects, a
20% false-accept rate means 11% of accepted claims are wrong, 10% means 6%, and 5% means 3%. None is good enough for a 20-step
chain. Text judges can filter; only Lean or scripts can certify.

### 4.6 What would make it misleading
- **Planted flaws are easier than natural ones.** Natural errors sit where the author was also confused. Report the 30 real rejected
  claims as a separate "wild" set, but only those whose error a script or second derivation confirms; their labels came from the
  judges being tested.
- **"Sound" items that are not.** The Lean check covers the statement, not my informal proof. Re-examine every rejected sound
  item before counting it as a false reject.
- **Same-family blind spots.** A corruptor from the same model plants flaws that model can see. Use scripted corruptions
  (swap a sign, shift a bound) for at least a third.
- **Ceiling.** If A catches over 95% on development, the items are too easy. Harden *all* types; do not keep only A's misses, which
  would bias the comparison against A.
- **Share of flawed items.** Half here, about a third in the field, and a judge may adapt. Use the canaries to check.
- **Tuning to the set.** Prompt edits use the development half only. Retire held-out items once used for a decision.
- **Length.** The evidence proofs have a median of 859 characters. Results will not transfer to a 20,000-character chain without
  long items.
- **Novelty is not covered.** It needs its own set: known results reworded, with the source dated. There the thing to test is
  search, not more judges.

### 4.7 Cost
Judging one claim (referee, adversary and, when both pass, novelty) averaged $0.31 over 11 claims in the #455 evidence.
Protocols A-D over 80 development versions is 480 single calls (A 80, B 160, C 160, D 80). Build 20 bases first, run the tell
check and protocol A, and stop there if either fails.

## 5. Suggested order
1. F1, F2, F3, F10: small, offline-testable, and they stop false promotions.
2. F5, F9, F4, F13.
3. Re-run `engine_resolve` over the saved ledgers with the fixes and list every claim whose status changes. No model calls. If any
   reported result moves, record it.
4. Calibration pilot (20 bases), then the full set, then F6, F7 and F8 by its results.

## 6. Reproduction (offline, from any scratch directory)

```python
import sys; sys.dont_write_bytecode = True
sys.path.insert(0, "C:/Users/nkude/workspace/erdos/erdos-harness")
import harness as h

def C(i, st, pf, v, status="PROVED", s="deep", **k):
    return {"session": s, "id": i, "status": status, "statement": st, "proof": pf, "validation": {"status": v}, **k}

# F1: C9 must not be valid
led = [C("C5", "every X is Y", "...", "broken"), C("C9", "THEOREM", "By C5.", "valid-restatement"),
       C("C5g1", "every X is Y", "counterexample", "valid-routine", "REFUTED", repaired_from="deep/C5", refutes="C5")]
h.engine_resolve(led); print(led[1]["validation"]["status"], h.engine_complete({"ledger": led})["id"])

# F2: the judge is told a refuted statement is given
led = [C("C2", "every maximal set has even size", "n=5", "valid-routine", "REFUTED"), C("C1", "main", "By C2.", "validated-new")]
h.engine_resolve(led); print(led[1]["validation"]["status"], h.lemma_context(h.engine_lemmas(led[1], led)))

# F3: C9 used n = 1
led = [C("C5", "for all n >= 1, P(n)", "x", "broken"), C("C9", "THEOREM", "By C5 with n=1.", "validated-new"),
       C("C5r", "for all n >= 10^6, P(n)", "y", "valid-routine", repaired_from="deep/C5")]
h.engine_resolve(led); print(led[1]["validation"]["status"])

# F4
for p in ("By C1-C3", "By Claim 2", "by C_2", "Sub-claim done. ∎ Now combine C2 and C5."):
    print(p, h.claim_citations({"id": "C9", "proof": p, "statement": "T"}, {"C1", "C2", "C3", "C5", "C9"}))

# F5: a rejection becomes {} and then an acceptance
bad = '```json\n{"valid": false, "first_error": "\\sum_n 1/n diverges", "fixable": true}\n```'
ok = '```json\n{"valid": true, "first_error": null, "fixable": false}\n```'
print(h.json_tail_any(bad), h.json_tail_any("Format:\n" + ok + "\nVerdict:\n" + bad))

# F9 (demotion undone) and F13
x = C("C1", "t", "p", "validated-new"); h.engine_resolve([x]); x["validation"]["status"] = "valid-known"
h.engine_resolve([x]); print(x["validation"]["status"])
print(h._norm_statement("f(n) ≤ 3 for all n") == h._norm_statement("f(n) ≥ 3 for all n"))
```

F1 was also reproduced through the real `engine_gap_phase` with the test suite's `FakeCall` and `FakeSession`, and F10 through the
real `engine_repair`. On Windows, importing `tests/test_engine.py` needs a stub `fcntl` module, because `campaign.py` imports it.

## 7. Not established
- Whether any past reported result was affected by F1-F5. Raw `runs/` ledgers are not on this machine.
- Whether the prompt leaks (F6) change verdicts.
- Whether the two rejected complete proofs in calibration-train-v2r1 (#435, #997) were right.
- True false-accept and false-reject rates for validity. That is what section 4 is for.
