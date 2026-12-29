# Does a structured idea protocol find the key idea more often than a direct attempt?

Written 2026-12-29, before any answer existed. Primary goal of the harness (operator, 2026-12-29): new proof ideas on open
conjectures. This test asks whether a protocol aimed at proof ideas beats the direct attempt that the engine's sessions
make, on problems where the key idea is known to a judge and unknown to the proposer.

## Items

The 15 time-split **train** items (`benchmarks/timesplit/ideas/` has a note for each). The probe found no recall for any of
them. Train is the split a change proposer may read. Dev and test items are not used, and their material is not read.

The operator (this session) has not read the idea notes. Only the judges read them.

## Arms

Each proposer is a fresh agent of the same model, in its own empty folder, with Python, no web, and no file outside the
folder. It is told the problem is open and must decide it. Both arms write `ANSWER.md` in the same format: verdict, key
idea in 3–5 sentences, the proof or the most complete sketch, and what is still missing.

- **A, direct.** The statement and "decide it and prove it".
- **B, structured.** The same statement and the same request, preceded by a four-step protocol (`brief-B.md`):
  1. **Data.** Compute small cases. Find the extremal and near-counterexample objects any proof must handle.
  2. **Barriers.** Three natural approaches, and for each the exact step where it fails, shown on a concrete instance.
  3. **Imports.** Go through `tool-cards.md` (54 tools, written for every problem). One line per plausible tool: which
     object of the problem plays which object of the tool, and which hypothesis fails first. Pick the three that get past
     a barrier from step 2, and test each one's translation on small cases in Python.
  4. **Proof.** Develop the best into a proof. Audit it: every cited theorem's hypotheses, small cases, the order of
     quantifiers.

## Judging

One judge per item, a fresh agent, reads the idea note `benchmarks/timesplit/ideas/<n>.md` and the two answers, labelled X
and Y in an order set by a coin per item. For each answer: **hit** (the key idea, as the note's "A hit looks like"),
**partial**, or **miss**; whether the verdict matches the note's answer; whether the argument looks complete.

## What would count

- **Primary:** per item, B's grade against A's (hit > partial > miss). B is better if it wins more items than it loses,
  with a one-sided sign test p ≤ 0.10 on the untied items (for example 5–1, 6–1 or 7–2).
- **Secondary:** hits in each arm; correct verdicts in each arm.

## Predictions (before any run)

- A: 3 hits and 3 partials of 15. B: 4 hits and 4 partials.
- B wins 4 items, loses 2, ties 9. That is not significant, so the most likely outcome is "no evidence either way".
- Verdicts: about 11 of 15 correct in each arm (the model's prior guess of the direction was right 26 of 31 times).
- The protocol is more likely to help where the resolution imports a tool from another field, and to cost something where
  a direct elementary argument works (time spent on steps 1–3).

## Pacing

Five items at a time (ten proposers), then their judges. The account's 5-hour usage is checked between batches, and the
test stops before 85%.
