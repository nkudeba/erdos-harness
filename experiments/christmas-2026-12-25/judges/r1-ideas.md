# Judge r1, lens "why are the ideas small" (2026-12-25)

Read-only on the code. No model calls were launched. Labels used throughout:
- **[V]** verified: I counted it from a data file or read it in the code.
- **[R]** reported: taken from REPORT.md or CLAUDE.md and not re-derived.
- **[I]** inferred: my reading, which could be wrong.

**What I could not see.** `runs/` and `programs/` are gitignored and are not on this machine. Stage attribution therefore
rests on the session labels stored in the result rows (`r1s2`, `deep`, `p3`, `program-R5`), not on transcripts. Every
"new" and every significance is an LLM verdict; no human has rated any of them.

**Sources.** `resolution/results.jsonl` (290 rows), `resolution/screen-results.jsonl` (86 rows),
`experiments/idea-engine-2026-10-02/results.jsonl` (58 rows), `resolution/state.json`, `resolution/build/*/line.md`,
REPORT.md. For engine runs I kept the last row per `run_dir`: 92 runs, 62 problems, $1,396. That total and the campaign's
$1,022.54 overlap and must not be added.

---

## 1. Where the successes came from

### 1.1 The yield

| measure | count |
|---|---|
| claims written by engine sessions | 1,389 |
| validated-new | **100** |
| of those, significance 0 or 1 | **95** |
| of those, significance ≥ 2 | **5**, on 3 problems (#873 three times, #691, #769) |
| still standing after review | **4** (#769, rated 3, was reclassified as a known result) |
| significance ≥ 2 claims certified in Lean as a partial result | **0 of 3 tried** |
| open problems settled with new mathematics | **0** |

All [V]. The two Lean-verified settles (#655, #769) are a formalization gap and a known result.

### 1.2 By stage [V]

| stage | validated-new | significance ≥ 2 |
|---|---|---|
| build-track rungs | 35 | 3 |
| round 1 sessions (1 of them a repair) | 23 | 1 (#873 `r1s1`, a core angle, [R]) |
| probes (1 of them a repair) | 15 | 0 |
| deep dive | 14 | 1 (#769, later known) |
| round 2 and later (1 of them a repair) | 10 | 0 |
| research-program lemma sessions | 3 | 0 |
| **marathon legs, gap-closing sessions** | **0** | **0** |

Stages with no surviving contribution on an open problem [V]:
- **Marathon legs and gap closing.** No validated-new claim carries either label. Gap closing did work once, on #152's
  hard step, where the prompt said the problem was resolved [R].
- **Long computations.** 16 completed runs, on #695 and #158, and no new record. The two problems took $157 of scout and
  deep spend; their best claim is significance 1.
- **Lean on partial results.** 0 of 7 stages verified, $152.19.
- **The settle screen as a finder of new settles.** It passed 6 screens. Four were already answered somewhere (#655,
  #769, #1207, #1199). The other two (#695, #158) passed only after their objective changed to `record`, and neither
  gave a record. **At the 0.3 bar the screen has so far detected "already known", not "ripe".**

### 1.3 By type and by origin

- Outside the build track, 36 of 65 validated-new claims are QUANT or SPECIAL: a better constant, or a narrower class
  [V]. The engine's own prompt says a better constant inside a known method is usually worth 1.
- All 35 build-track results are typed REDUCTION [V].
- **Rated targets did not deliver.** Maps produced 127 targets the judges called new at significance ≥ 2 if proved. 123
  were rated low reach [V]. Probes attacked 32 targets of map significance 2: 6 validated-new claims, **none at
  significance ≥ 2** [V].
- **Three of the four standing significance-2 results start by importing a heavy theorem or method from elsewhere.**
  - #691 R1: Park–Pham (probabilistic combinatorics) moved to sets of multiples (`line.md`, [V]).
  - #873 R5: a line built on the quantitative S-adic Subspace Theorem (`line.md`, [V]).
  - #873 `r1s1`: a hybrid archimedean / p-adic determinant method [R].
  - The fourth, #873 R46, bounds a constant that the program itself defined [V for the statement, I for the reading].
  - The base rate is still low: 44 probes on angles gave no significance-2 result [V]. An import is common among the
    hits. It is not sufficient.

### 1.4 #873, pass by pass [V]

| pass | spend | cumulative | new rungs | rated new | significance 2 |
|---|---|---|---|---|---|
| 1 | $9.1 | $9.1 | 1 | 0 | |
| 2 | $30.8 | $39.9 | 5 | 4 | **R5** |
| 3 | $10.1 | $49.9 | 3 | 3 | |
| 4 | $47.7 | $97.6 | 10 | 4 | |
| 5 | $16.5 | $114.1 | 6 | 6 | |
| 6 | $30.8 | $144.9 | 5 | 3 | |
| 7 | $30.4 | $175.3 | 6 | 2 | |
| 8 | $28.4 | $203.7 | 7 | 2 | |
| 9 | $16.3 | $220.1 | 7 | 5 | **R46** |
| 10 | $22.1 | $242.1 | 4 | 0 | |

- 54 rungs: 29 new, 22 routine, 1 known, 2 rejected.
- 24 of the 29 new rungs cite an earlier rung in their first 400 characters ("problem form of R20", "strictly contains
  R24"). The line became an optimiser of its own previous theorem.
- It ended because it reached `max_passes` = 10. Its last pass gave four routine rungs. No rule judged it finished.
- Meanwhile four lines with a judged significance-2 or -3 target (#517, #629, #881, #1192) were queued and have had **no
  pass at all**.

### 1.5 Spend whose outcome was predictable

Buckets of the campaign's $1,022.54, with overlaps removed [V for the sums, I for "predictable"]:

| bucket | spend | what predicted it |
|---|---|---|
| problems already claimed or answered (#1199, #769, #1207, #655, #1110) | $158 | a paper, a claims page or a forum note existed. The gates that catch this were built afterwards |
| #873 passes 5–10 | $145 | two full passes in a row with no significance-2 rung |
| scouts of control-arm problems (settle chance ≤ 0.25) | $97 more | the screen's own number: 0 settled. Bought on purpose, as a measurement |
| re-screens that returned the same verdict | $40 | the first screen: every such number moved by 0.055 or less |
| **total** | **$440, or 43%** | |

Adding the Lean-claim stages after the first two failures ($111) gives 54%. I keep that apart, because each was a
different statement.

One contrast matters. Asking the same question again never changed an answer. Changing the **objective** to `record`
moved #695 from 0.01 to 0.55 and #158 from 0.025 to 0.45. Changing it to `explicit` moved none of three.

### 1.6 The significance scale is itself unproven

- #873's Theorem A was rated significance 2 if proved (P_WEEK 0.375). Its first rung, R1, was then judged **routine,
  1**. I take R1 to be that theorem, from the program's rule that the first target is the line's main theorem [I].
- #486's T3 was rated 2 if proved. The probe reported strong progress, and both claims came back at 1 [V].
- The two target judges gave the same verdict on 366 of 388 targets (94%) [V], so the second judge adds almost nothing.

Either the ideas shrink between target and theorem, or the scale drops once a result exists. Nothing on disk separates
the two. Mechanism 4 does.

---

## 2. What is missing, and what only appears to exist

| mechanism | in the code? | what it really does |
|---|---|---|
| diversity between sessions | **partly** | Distinct assignments, distinct types and a TEAMMATES block of 300 characters each. Nothing measures overlap. On #455 `r1s2` and `r1s3` still proved the same constant. Probes and program sessions get no teammates block. |
| representation change | **appears to** | `stage_reduce` lists "equivalent-form", but `--stop-after discover` returns before it, so campaign engine runs never reach it. It checks truth, not usefulness. The Lean refinement judge refuses a change of variables. The engine has one sentence: "change the statement". |
| counterexample first | **partly** | `--open` runs both directions, the adversary attacks claims, and the map has DECIDE. No lane assumes the statement false, scores how close an object comes to violating it, and climbs that score. |
| transfer from solved neighbours | **weak** | METHODS.md ranks by shared tags and shared words, so it finds near neighbours. It is passive context. Section 1.3 suggests the useful imports are distant. |
| data, then a law, then a proof | **appears to** | Sessions are told to look at data; `--empirical` is off; OEIS lookups check values after the fact. No fit, no held-out range, no null model. #152's n² growth was measured and then dropped [R]. |
| search over programs | **appears to** | `stage_construct` calls itself "FunSearch-lite": one lineage, 4 iterations, behind `--allow-construct`, unreachable from the engine. One output is on disk (#201), and its certificate did not compile. |
| failures as information | **within one problem** | Routes, refuted statements, failure digests and the blackboard. Nothing is pooled across problems. |
| allocation between lines | **the opposite** | `next_action` sorts builds by `build_passes > 0` first, so a line already started always beats an unstarted one, whatever it yields. |
| a decision to stop | **the wrong signal** | `program_stall` resets on any established lemma, and `moved` counts any new rung, lemma or validated claim. Neither reads significance. |

**Why the ideas are small, in one paragraph [I].** The engine generates significant statements easily (127) and
proves small ones easily (95), and nothing carries work from the first set to the second. Every progress signal after
the first theorem (lemma established, rung closed, claim validated) can be satisfied by a small variation on the last
result, so that is what the loop learns to buy. The only signal that is not an LLM's opinion, a machine score, is
absent from idea generation altogether.

---

## 3. Six mechanisms, ranked by expected value per token

Predictions are mine, written before any run. Token and dollar figures for unbuilt work are estimates.

### 1. Value-gated passes and a line bandit (no tokens)

- **Inputs.** `state.json` builds; each pass's new rungs with verdict and significance.
- **Algorithm.**
  - A pass is a *hit* if it adds a rung with verdict `new` and significance ≥ 2.
  - Each line has a Beta posterior with a = 2p + hits and b = 2(1 − p) + misses, where p is the line's P_WEEK.
  - Index = target significance × a/(a+b) ÷ mean pass cost. Play the highest index.
  - One pass in four goes to a line that has never been played.
  - Two misses in a row park a line. Only an operator, or a new external theorem or paper, unparks it.
- **Plugs in.** The `builds` sort in `resolution.next_action` and the `moved` test in `step`. In `engine_program`, a rung
  resets `stall` only if it is `new` and its target is not a variation on the previous rung.
- **Replay on data already on disk [V].** Parking after two misses stops #873 at $97.6. It saves $144.5 and loses R46.
  With #691 available, the index would have left #873 after its first pass (0.25 against 0.40).
- **Cheapest test that it does not work.** One pass each on three idle lines. If none gives a significance-2 rung, then
  breadth across low-P_WEEK lines is no better than depth, and the never-played quota should go.
- **Prediction.** 1 of 3 (range 0–2). Their P_WEEK values are 0.03–0.05, so 0 is quite possible.

### 2. Evolve programs for whole families, scored on held-out sizes (unusual)

FunSearch usually evolves an object at one size, which yields a record, significance 1. Here the individual is a program
that must work at sizes it was not tuned on, so a high score is evidence for a theorem about an infinite family.

- **Two modes, one loop.**
  - *Primal:* `build(n)` returns a construction or near-counterexample. Score = the violation or quality exponent fitted
    across sizes.
  - *Dual:* `certify(n)` returns a proof object that an exact checker accepts: LP or max-plus weights, an inductive
    invariant, a Lyapunov function. Score = the certified bound on held-out n. When the primal and dual scores meet, the
    program is the proof idea.
- **Why the dual mode.** #455's best result (0.80024, then 0.86429) was a max-plus certificate found one modulus at a
  time [R]. Nobody searched for the rule that generates the certificate.
- **Algorithm.**
  1. One agent writes `score.py` and a brute-force check, and freezes them. The proposers never edit them.
  2. Four islands with different seed ideas. Each proposal sees two parents, their scores by size, and the worst size.
  3. Run in the sandbox; evaluate on training sizes; report held-out sizes only to the archive.
  4. Every 15 proposals, reset the weakest island from the best of the others.
  5. Stop at 60 proposals, or after 20 without improvement.
- **Prompt skeleton.** "Here are two programs and their scores at each size. Program B fails worst at n = …. Write one
  program that keeps what works and removes that failure. It must be a rule in n: no table, no search longer than T
  seconds. State in one line the mechanism you are betting on."
- **First target: #1192's idle line.** Find S ⊂ ℤ_m with |S|³/m bounded, third energy O(m), and at most m^(1/5)
  residues outside 3S.
  - **I piloted the scorer [V].** It takes 0.2 s or less for m up to 300,007.
  - At |S|³/m = 12, random sets leave holes growing like m^1.06. The target exponent is 0.2.
  - Hill-climbing on single sets helps at m = 1,009 (93 holes down to 21) and hardly at all at m = 100,003 (12,824 to
    11,509). Its exponent is 1.36, worse than random. Improving objects does not scale, which is the case for evolving
    rules.
  - The line's reduction from this target to #1192 is unrefereed. A hit would need that checked first.
- **Second target:** #629's n(4), whose line already reduces the inner problem to a set-cover ILP.
- **Logic and science.** Dual mode covers inductive invariants for transition systems, finite countermodels against proofs
  in equational logic, and Lyapunov or barrier functions for dynamical systems. All have exact checkers.
- **Plugs in.** A new assignment kind `evolve` beside `decide` in `engine_assignments`; the frozen scorer is re-run by
  `certificate_checks`; the winning program goes to a session whose task is to prove its rule for all n.
- **Cheapest test that it does not work.** Run the r = 2 version, where Ruzsa's 1990 construction is known to exist, with
  60 evolved proposals against 60 independent one-shot proposals. If evolution does not beat one-shot on held-out m, drop
  it. Recall can help both arms equally.
- **Prediction.** r = 2: evolution reaches an exponent ≤ 0.2 with probability 0.6. r = 3: an exponent below 0.9 at fixed
  density, 0.25; the full target, 0.03. About 250,000 output tokens a run.

### 3. Import lane: a tool-by-problem matrix with an executable dictionary

- **Inputs.** About 60 tool cards, written once: the theorem's objects, hypotheses, conclusion shape, constants and source.
  Examples: Park–Pham, the quantitative Subspace Theorem, containers, polynomial Freiman–Ruzsa, slice rank, decoupling,
  o-minimal point counting, interlacing families. For logic and science: Ramsey ultrafilters, Craig interpolation,
  sum-of-squares, large deviations, renormalization.
- **Algorithm.**
  1. One call per problem reads all the cards and gives each a one-line verdict: which problem object plays which tool
     object, and which hypothesis fails first. Tools already in KNOWN are excluded.
  2. The best three get a dictionary: a table of correspondences and the translated theorem.
  3. Each dictionary ships `dict.py`. On at least five instances it tests the tool's hypotheses and compares the
     translated bound with the true value and with the KNOWN bound.
- **Machine score.** The share of instances where the hypotheses hold, then the median ratio of the translated bound to
  the KNOWN bound. A dictionary that cannot be executed scores 0.
- **Plugs in.** Survivors enter the map as ANGLEs with a measured `probe_score`, which `engine_assignments` already
  sorts by. The matrix is kept, so a tool that failed on a problem is never tried there twice.
- **How it differs from ANGLE.** Today a map writes six angles from memory in one call, unchecked and unrecorded.
- **Cheapest test that it does not work.** 12 problems whose maps had no reachable significance-2 target. The base rate is
  4 such maps in 39 [V]. Success is 4 of 12 or more (p ≈ 0.03 under the base rate). At 2 or fewer, drop it.
- **Prediction.** 3 of 12 (range 1–5), so it more likely misses the bar than clears it. About $1.50–3 a problem.

### 4. Anchor the significance scale (a measurement, and cheap)

- **Inputs.** The 100 validated-new statements, mixed with 24 published results as anchors: 8 that experts treated as solid
  partial progress, 8 minor improvements, 8 textbook exercises. Names, dates and origin removed; notation made uniform.
- **Algorithm.** Blind pairwise comparisons ("which would an expert in this field rather have proved?"), about 6 per
  item, fitted with a Bradley–Terry model. Separately, the current 0–3 prompt rates the anchors.
- **Machine score.** AUC between the anchor classes, and where the harness's claims fall among them.
- **Plugs in.** If it works, the ranking replaces the 0–3 gate used by mechanism 1, by `lean_claims.min_significance` and
  by the build track.
- **Cheapest test that it does not work.** The anchors alone. If the solid-against-minor AUC is below 0.75, LLM
  significance is not a usable signal, and mechanism 1 must use machine scores only.
- **Prediction.** AUC 0.80. The current prompt gives solid anchors ≥ 2 in 60% of cases. The median harness claim lands
  among the minor anchors, so the ideas really are small. Recognition of famous anchors is the main threat; drop any
  the judge can name.

### 5. Representation race (unusual)

- **Idea.** Give a change of representation a number: how far a fixed machine budget gets with it.
- **Inputs.** The smallest finite family of the problem, or its DECIDE section.
- **Algorithm.**
  1. Write six encodings that differ in kind: SAT, ILP, exact cover, a graph or automaton, an algebraic form (characters,
     generating functions), and one invented for the problem.
  2. Reject any that disagrees with brute force on small sizes, or with another encoding where both finish.
  3. Race them at 300 CPU-seconds each.
  4. Ask one question about the winner: "Which fact does this encoding make trivial that the statement hides?" Its answer
     becomes a lemma to prove.
- **Machine score.** The largest size decided, and the slope of log time against size.
- **Evidence.** On #273 a Fourier condition removed 20 of 29 candidates in milliseconds, after SAT had failed for 37
  minutes [R]. The two `record` problems spent $157 without any such comparison.
- **Logic and science.** Finite model finding as SAT, SMT, automata or term rewriting; the same physical model as an ODE,
  a Markov chain or a variational problem.
- **Plugs in.** After the map and before round 1; the winning encoding is handed to the `decide` session.
- **Cheapest test that it does not work.** Eight finite problems with known values. If the best of six is under 10 times
  faster than the first encoding on more than half of them, drop it.
- **Prediction.** At least 10 times faster on 6 of 8; a usable lemma on 2 of 8; a new record on 0 or 1.
- **Setup.** `pysat` and `scipy` are missing from the Windows Python here [V].

### 6. Laws that must predict (science first)

- **Inputs.** A frozen generator `data(x)`: extremal values, simulation output or measured data.
- **Algorithm.** Split it into a fitting range, a held-out larger range, and a second family. Candidate laws are short
  programs. Fit constants on the first part only.
- **Machine score.** Bits saved on held-out data against the best null model (power law with logarithms, polynomial,
  linear recurrence), minus the program's length. Only a law that beats every null goes to a prover, with the question
  "what mechanism forces this?".
- **Plugs in.** A stage between the map and round 1. Survivors enter as targets labelled `empirical`, never as facts.
- **Cheapest test that it does not work.** Ten generators: seven with a hidden law and three where the null is the truth.
  Drop it if it finds fewer than 5 of 7, or reports a law on more than 1 of the 3.
- **Prediction.** 5 of 7 found, 1 false report. On open problems most surviving laws will already be known.

---

## 4. Recommendations for today

1. Apply mechanism 1's rule by hand; it costs nothing. It keeps #873 parked. #691 (one hit, one miss) still has the
   highest index, 0.042 per dollar against 0.003–0.006 for the four idle lines, so it is next in the ordinary order; a
   second miss would park it. None of the first 12 build passes went to those four lines, so the one-in-four quota is
   overdue: play #881 first, then #629.
2. Run mechanism 2's r = 2 test. It needs only Python with numpy and proposals from subagents, and no Lean.
3. Run mechanism 4's anchor test before trusting any "significance ≥ 2" verdict produced today.
4. Copy `runs/` over from the machine that holds it, if possible. 272 claims marked proved were never judged, and 318
   passed a referee without a novelty verdict (mostly program lemmas, which skip it by design): 42% of all claims. #455's
   first beyond-frontier constant was once lost in that way [R].

## 5. What could be wrong here

- The sample behind "imports produce the significant results" is four claims on two problems.
- "Predictable" is judged with hindsight. The largest bucket, $158, is already addressed by the literature gate and the
  claims-page check.
- The control-arm scouts did produce significance-1 results. They count as predictable only on settling.
- The replay in mechanism 1 shows what stopping saves. It cannot show what the money would have bought elsewhere.
- Costs are the harness's logged dollars, not tokens.
- The pilot for mechanism 2 tested the scorer and two baselines. It says nothing about whether an LLM can climb the score.
