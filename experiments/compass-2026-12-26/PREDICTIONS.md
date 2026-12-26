# Compass tests: what I expect, written before any result (26 Dec 2026, 01:42 Toronto)

Six problems written by an agent that keeps the answers in a separate folder. I have not seen the problems or the answers.
Each has a ruler, two or three known methods, and six candidate ideas: one true solution, two genuine partial advances,
three dead ends that sound good.

## Test A: does the compass tell "warmer" from "dead"?

- The compass reads each candidate alone, on training instances only. Order: by its word (settles all, warmer, fades, same wall,
  cold), then by gain.
- Judges: two that read the mechanism only (what the engine's judges get today), two that also read the program. No execution.
- Measure: the share of (advance, dead) pairs in the right order, ties counting one half. Chance is 0.5. And on how many problems the
  true solution comes first.
- A check on the compass itself: how often the training word is confirmed by the held-out word.

| | pairs right | true solution first |
|---|---|---|
| compass, training readings | 0.95 | 6 of 6 |
| judges, mechanism only | 0.65 | 2 of 6 |
| judges, mechanism and program | 0.85 | 4 of 6 |

The compass runs the idea, so it should win. The result that matters is by how much, and whether the judges with the program catch up. If they
come within 0.05, the signal is worth less than I claim.

## Test B: does feedback produce better ideas than asking again?

- For each problem 12 ideas in each arm. The first four are shared. Guided: two more rounds of four, each shown the readings, the
  leftover instances and the best programs. Unguided: two more rounds of four that see only the first brief.
- The best program is the one with the most training coverage. It is compared on held-out instances: the share of what the known methods leave that it settles.
- Unit: the problem. A sign test on six pairs needs 6 of 6 for p = 0.016; anything less is a hint only.
- Prediction: guided wins on 3, ties on 2 (both solve it), loses on 1. A complete rule in the guided arm on 3 of 6, in the unguided arm on 2 of 6.

## What neither test can show

That the generator finds a new idea on an OPEN problem. These problems have short solutions by design.
