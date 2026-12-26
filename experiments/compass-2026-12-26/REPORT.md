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
- `tests/test_compass.py`, 15 tests.

## Results

(filled in below as the tests finish)

## Limits

- It fits problems whose progress can be stated as instances with checkable certificates. How many open problems that is: see
  "Applicability".
- A recipe that settles everything measured is a conjecture with evidence, never a proof.
- The test problems were written by an agent with planted solutions, so a solution exists and is short. Open problems need not have one.
