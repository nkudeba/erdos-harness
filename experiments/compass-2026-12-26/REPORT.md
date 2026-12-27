# Compass: a machine reading of "getting warmer", and an idea search that uses it

26 December 2026. Problems 3 and 4 of the list "why the harness fails on hard problems":

- **3.** It recombines known methods well but rarely finds a new idea. Of 1,389 claims, 5 were rated significant.
- **4.** Our checks say "wrong", never "getting warmer". Nothing tells a promising failure from a dead end.

Both come from one gap: every choice between ideas was an LLM's opinion. `compass.py` gives a choice a number.

## What was built

- `compass.py`: a ruler per problem, tested before use (`gate`); a reading per idea (`submit`); an idea search with lenses and feedback
  (`search`); a stress test that hunts for instances defeating the best recipe (`stress`); a ruler built by the model and sent back with
  its test failures (`make`).
- The engine stage `--engine-compass-ideas N`, off by default.
- `tests/test_compass.py`, 22 tests.

## Results

### Red team (before any measurement)

A hostile agent attacked the first version and found 15 defects (`redteam-findings.md`). Among them:
- forged certificates: a gated ruler paid for `x['n']` and `x['n']/2`;
- partial marks farmed with shifts of 1e-5;
- a time limit a bare `except:` could catch;
- held-out instances leaking through crash text;
- an output flood that took the harness to 5.5 GB;
- usage limits swallowed, so the engine skipped the stage.

All 15 are fixed in 6c9e829, each with a regression test (22 tests in all), before either test was run.

### Test A: does the compass tell an advance from a dead end better than judges?

**Set-up.** An agent wrote test problems with planted answers. Only 4 of the planned 6 were finished in its 50 minutes: q2 (graphs and
designs), q3 and q5 (integer points), q4 (constraint satisfaction). Each has two known methods and six candidate ideas: one true solution,
two partial advances and three dead ends, with the labels hidden. The compass read each candidate alone, on frozen code (6c9e829). Four
blind judges (Opus 5.5) read the same candidates: two saw only the mechanism, in opposite orders, and two also saw the code with the
docstrings removed. Each judge could read only its prompt file and write only its answer file (checked in its transcript).

| | advance above dead end (36 pairs) | partial above dead end (24 pairs) | true solution first |
|---|---|---|---|
| compass | **36/36 = 1.00** | **24/24 = 1.00** | 4/4 |
| judge, mechanism (order 1) | 31.5/36 = 0.88 | 19.5/24 = 0.81 | 4/4 |
| judge, mechanism (order 2) | 25.5/36 = 0.71 | 13.5/24 = 0.56 | 4/4 |
| judge, with code (order 1) | 30.5/36 = 0.85 | 18.5/24 = 0.77 | 4/4 |
| judge, with code (order 2) | 28.5/36 = 0.79 | 16.5/24 = 0.69 | 4/4 |

Ties count one half. Predictions (`PREDICTIONS.md`): compass 0.95, mechanism judges 0.65, code-reading judges 0.85, true first 6/6, 2/6
and 4/6. The judges found the true solution every time, better than predicted. Where they fail is the middle: a partial advance next
to a dead end, which is exactly the "getting warmer" reading. Two judges on the same text in a different order differ by 6 of 24 there.

**What this does and does not show.**
- The partial candidates were *defined* as ideas that settle instances the known methods miss, and the compass measures exactly that.
  So Test A shows that the compass measures what it claims, reliably and with no order effect. It is not an independent contest.
- The dead ends were written to fail by an agent that knew which they were. Real dead ends can look better.
- Four problems, one author. q2 is a classical theorem in light disguise, and q4 has a standard heuristic outside the known methods that
  settles everything (its author's note).
- The difference in the middle is the useful one: judges who read an idea are good at "is this the answer?" and unreliable at "is this
  closer than that?".

### Test B: do proposers who see the readings find better ideas? (not answerable on these problems)

**Set-up.** One proposer agent per problem wrote four ideas from a brief with no readings (round 1, lenses 0-3), filed in both arms. Rounds 2
and 3 were to differ: the guided arm sees the board, the readings and the best programs; the unguided arm gets the first brief again.

**What happened.** On all four problems every one of the four round-1 ideas settled every instance, training and held-out: 16 of 16
ideas complete. Nothing is left for feedback to improve, so the two arms cannot differ, and rounds 2 and 3 were not run. The test problems were written by an agent with a planted short solution, and a proposer with no feedback finds it at once.

**So Test B says nothing yet about problem 3.** It needs problems where a first round does not settle everything: planted problems written
to resist a first idea, or real record problems (where the compass applies but the answer is unknown). The prediction stays on record.
The second try, on seven real problems, is the next section.

**A wording flaw it exposed.** An idea that settles everything after an earlier idea already did reads "SAME WALL ... same wall as i1".
It should read "settles all, like i1". The code was frozen for the test and is left as it is until the results are in.

### Test B, second try: real problems (`testB2/`; predictions in `PREDICTIONS-B2.md`, written before any pack existed)

**Set-up.**
- **Problems.** Seven problems where nobody knows a short complete answer, each with an exact checker and a graded mark: Hadamard
  matrices, mutually orthogonal Latin squares, social golfers, covering arrays of strength 2, graceful labellings of random trees,
  Zarankiewicz grids, and sets with no 3-term progression.
- **Packs.** Agents built them to `testB2/tools/BUILD-SPEC.md` (`testB2/packs`), and every one passed the gate.
- **Hidden notes.** The builders' notes on stronger methods in the literature (`testB2/key`) were never shown to a proposer.
- **Rounds.** Round 1 (four ideas, lenses 0-3) was shared by both arms. Each arm then had rounds 2 and 3, four ideas each:
  - the guided arm saw the board, the readings and the best programs;
  - the unguided arm got the first brief again.
- **Proposers.** One agent per brief, no tools, the same model in both arms.
- **Count.** 28 shared first ideas and 112 later ones; 111 were measured.
- **Measure.** Each arm's best program by training coverage, then its held-out gain as a share of what the known methods leave. A
  difference under 0.02 is a tie.

**The screen** admitted all 7. The mean training leftover after round 1 was 0.45 to 0.66, so unlike the first try no first idea came
near settling a problem.

**Result: guided 2 wins, 4 ties, 1 loss.** Held-out gain of each arm's best program (the round it came from in brackets):

| problem | round 1's best | guided | unguided | result |
|---|---|---|---|---|
| no 3-term progression | 0.003 | 0.068 (2) | 0.015 (2) | guided |
| Hadamard | 0.125 | 0.438 (3) | 0.125 (1) | guided |
| social golfers | 0.023 | 0.308 (2) | 0.619 (3) | unguided |
| graceful trees | 0.033 | 0.033 (1) | 0.033 (1) | tie |
| Zarankiewicz | 0.188 | 0.186 (3) | 0.178 (2) | tie |
| covering arrays | 0.092 | 0.092 (1) | 0.074 (3) | tie (0.018) |
| Latin squares | 0.237 | 0.237 (1) | 0.238 (2) | tie |

Sign test on the three untied problems: p = 0.5. **This is no evidence either way that the readings help.** Per-idea readings and gains
are in `testB2/ideas-all.json`; the briefs, answers and finals are in `testB2/answers`.

**What it says about problem 3 (new ideas).**
- **The pre-registered pick.** On 3 of 7 problems a later round's best program beat the first round on held-out sizes by 0.02 or more:
  guided on 3 (progression-free, Hadamard, golfers), unguided on 1 (golfers).
- **Any later idea.** Counting every later idea, not only the one training coverage picked, the number is 5: graceful trees (guided 0.094,
  unguided 0.058, against 0.033) and covering arrays (guided 0.118 against 0.092) join. So training coverage often picks the wrong idea.
- **Large jumps.** On golfers both arms went far past round 1. The unguided arm's "displacement" idea closes 62% of the room: copies of
  an affine plane, with the leftover players moved into its groups.
- **No gain.** On Zarankiewicz and Latin squares nothing among 16 later ideas beat round 1 by 0.02 in either arm. Every later
  Zarankiewicz idea in both arms reached the same wall as round 1.

**How the guided wins happened** (read from the answers):
- **No 3-term progression.** The guided proposer read that the round-1 program settled less than its plan said, and saw why: blocks
  it planned on were not found in time, and it fell back silently to the ternary block. Its fix is the win: search the blocks first,
  and plan only with what was found.
- **Hadamard.** The guided arm extended its parent program, round after round:
  - round 2 added Turyn's Williamson family and an order-12 array, for a gain of 0.25;
  - round 3 added Golay's primitive pair of length 26, for 0.438.

  The unguided arm proposed similar constructions from scratch. Each was narrow, and none beat round 1's coverage.
- **The loss, golfers.** The guided arm refined its round-2 program in round 3 and stayed at 0.31, while the unguided arm's fresh idea
  reached 0.62. Seeing the parents may pull a proposer toward them.
- **A confound.** The arms differ in two things at once, the readings and the parent programs, so this test cannot say which one helped.

**Is "warmer" a useful signal on real problems?**
- **When it fires.** Of the 111 measured later ideas, 18 read WARMER, and 10 of those (56%) beat round 1 on held-out sizes. Of the
  93 with another reading, 10 did (11%). So the reading carries information.
- **What it misses.** It misses half the real advances. Most misses refine an idea that already read WARMER: the reading credits only
  the first idea to settle an instance.
- **Calibration faults.** Two misses were calibration faults, both on Hadamard, which has few orders per size. The best program of the
  whole test (2 new orders, 25% of what was left) read COLD.

**Defects found.**
- **The COLD threshold.** It does not scale with the number of instances, so a program that settles 2 of 8 orders left reads COLD.
- **No fallback.** The guided Latin-squares proposer chose SAT and exact searches in rounds 2 and 3. All eight programs scored 0-6%,
  because a search that found nothing left them with no useful answer.
  - *Corrected on 27 December.* This report first said that they ran out of time. A rerun of the eight on their 32 training orders
    shows otherwise: the time limit stopped 6 of 256 runs. In 124 the program gave up and returned nothing, in 115 it returned a
    single square, which scores 0, and 11 scored.
- **Hand estimates are unreliable.** Proposers routinely claimed, by hand, to beat the best mark, and most did not when run. For
  example, a Zarankiewicz claim of 0.67 scored 0. Only the run counts.
- **The sandbox worked.** One program used `__import__` and was refused, as designed.

**Both defects are fixed (27 December).** The results above were measured before the fix and are not re-scored.
- **The cut-off follows the sample** (`need`). An idea must newly settle about half the square root of the number of instances still
  open: 2 of 8, 3 of 36, 5 of 72. The old rule was 3, whatever the number.
- **A program has two fallbacks:**
  - *Its parents' answers* stand in wherever it has none (`with_parents`). They count toward what the program covers, never toward
    what is new.
  - *A `solve` that yields* keeps the last certificate it handed in before its time ran out.
- **Test B2's saved marks, read again with the new rules** (`tools/reread_new_rules.py`):
  - Three of the 111 later ideas change, all on Hadamard, all from COLD to WARMER. One is the best program of the test. The other two
    settled 2 of 10 and 2 of 14 on training sizes and nothing on the held-out ones.
  - So WARMER is not more reliable than before: 11 of 21 beat round 1 (52%), against 10 of 18 (56%). It finds 11 of the 20 real
    advances instead of 10.
  - What the engine hands to its sessions does improve. It also asks for a held-out reading (`ranked`). On the guided Hadamard run the
    old rule passed nothing on; the new one passes on the best program and neither false alarm. The other 13 runs do not change.
  - The Latin-squares programs now cover 34% through their parents instead of 0-6%, and still read COLD. That is right: they found
    nothing new. A fallback stops a failed search from hiding what is known. It makes no discovery.
- **Caution.** The square-root rule was chosen after seeing the Hadamard case, so that case is no test of it.

**Deviations from the protocol.**
- **Round 1 was measured once.** These are time-limited random searches, and the same program measured twice differed by up to 0.006
  in held-out gain. From the second problem on, round 1 was measured in the guided arm and copied to the unguided one, so both arms
  start identical. Graceful trees was measured in both arms and then copied.
- **One brief was rerun.** The guided Latin-squares round-3 proposer hit the 128k output-token cap twice without writing anything. The
  third try added one sentence: keep the reasoning short and write the file early. Its ideas scored 0-4%.

**The predictions.**
- *The screen admits 6 of 7.* Wrong: all 7.
- *Guided wins 4, ties 1, loses 1.* Wrong: 2, 4 and 1 on seven problems.
- *The guided arm's best program comes from round 2 or 3 on at least 4 problems.* Right, on 4.
- *The unguided arm's does on at most 3.* Wrong: 5.
  - That measure was a poor one. A later idea becomes "best" by a hair of training coverage while doing nothing on held-out sizes:
    Zarankiewicz, covering arrays and Latin squares.
- *No program beats a record in the literature.* Not contradicted, but only partly checked:
  - no program settled every instance of any problem;
  - Hadamard drew none of the orders with no known matrix (668, 716, 892, ...), so no record was possible there;
  - progression-free sets, golfers, Zarankiewicz and graceful trees have no published tables at these sizes;
  - covering arrays (Colbourn's tables) and Latin squares (the Handbook's table) were not compared instance by instance.

**Cost.** 37 proposer runs, each about 140-210k tokens, so about 6-7 million tokens in all. Weekly usage went from 54% to 66%.

**So.**
- **The search sometimes finds better ideas.** On real problems, some later idea beat the first one on held-out sizes on 5 of 7
  problems. On 3 of them the arm's pick did.
- **Whether the readings help is not settled:** 2 wins, 1 loss, 4 ties.
- **What a deciding test needs:**
  - about 15 untied problems;
  - more rounds per arm;
  - the two factors split: readings without parents, and parents without readings;
  - a pick that does not trust training coverage alone.

### Applicability: how many open Erdős problems can it measure? (`applicability.md`)

An agent took a random sample of 40 open problems (seed 20261226) and labelled each by RULER_PROMPT's own standard. Then it built the
rulers that looked possible.
- **On paper:** 3 of 40 have the right shape (#1107, #885, #242). 20 are WEAK: a program can be written, but what it rewards is not
  progress. 17 are NONE: nothing finite to check.
- **After building:** none of the three gives an honest ruler.
  - #1107 passed the gate. Its leftover measures how far a search reaches, so a faster search would read "warmer".
  - #242 (Erdős–Straus) passed. The known r-family with every r below 200 settled 100% of sampled primes up to 10^50 and read SETTLES
    ALL: the ruler rewards a known method with a larger parameter. The worked example in `problems/compass/erdos-straus` has the same flaw.
  - #885 has one instance per size, and the gate needs several.
- **So in this sample the share is 0 of 40,** with a 95% upper bound of about 7%.

This is the main limit. The compass answers problem 4 only where progress can be stated as instances with certificates, and among Erdős
problems that is rare. For the rest, the harness's only "warmer" signals are the ones it had before: the Lean residual shrinking in the
deductive loop, and rungs judged in the build track.

## Limits

- It fits problems whose progress can be stated as instances with checkable certificates. How many open problems that is: see
  "Applicability".
- A recipe that settles everything measured is a conjecture with evidence, never a proof.
- Test A's problems and Test B's first try were written by an agent with planted solutions, so a solution exists and is short. Open
  problems need not have one. Test B's second try used real problems, but only seven, and found no clear effect of the readings.
