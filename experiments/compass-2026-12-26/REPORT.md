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

**What happened.** On q4 and q5 every one of the four round-1 ideas settled every instance, training and held-out (q4: 21 of 21 left,
q5: 17 of 17). Nothing is left for feedback to improve, so the two arms cannot differ, and rounds 2 and 3 were not run there. (q2 and q3: see
below when filed.) The test problems were written by an agent with a planted short solution, and a proposer with no feedback finds it at once.

**So Test B says nothing yet about problem 3.** It needs problems where a first round does not settle everything: planted problems written
to resist a first idea, or real record problems (where the compass applies but the answer is unknown). The prediction stays on record.

**A wording flaw it exposed.** An idea that settles everything after an earlier idea already did reads "SAME WALL ... same wall as i1".
It should read "settles all, like i1". The code was frozen for the test and is left as it is until the results are in.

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
- The test problems were written by an agent with planted solutions, so a solution exists and is short. Open problems need not have one.
