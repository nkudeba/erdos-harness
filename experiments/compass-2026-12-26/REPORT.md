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
