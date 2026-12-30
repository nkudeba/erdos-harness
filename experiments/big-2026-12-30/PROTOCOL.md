# Big problems, 30 December 2026: protocol

Operator, 2026-12-30: "Solve something big and meaningful. Iterate on the harness until it gets there."

Written before any attempt exists. What follows changes as the loop learns; each change is dated below with its reason.

## What rounds 2–4 taught (experiments/proof-ideas-2026-12-29/RESULT.md)

- Soundness is not the bottleneck: 28 of 30 direct attempts were sound under hostile referees.
- Problem choice is.
  - The Erdős problems that were open and unclaimed in December 2026 were crowded with AI work.
  - The two we went deep on, #1060 and #1056, sit behind walls. #1060 needs prime values of nonlinear polynomials
    (Bunyakovsky-type), which our own barrier theorem says. #1056 needs many independent relations at one prime.
  - So every round ended in barriers and records. Those are real, but they are not resolutions.
- Independent attempts converge on the crowd's first idea, unless they are handed the frontier and a distinct lens.

## Changes in this run

1. **Wider, better targets.** Triage curated lists by experts, not only erdosproblems.com: Ben Green's 100 open problems,
   Erdős prize problems, the Kourovka Notebook and other combinatorics lists, and TCS/logic lists
   (`triage/A-green.md`, `B-erdos.md`, `C-lists.md`, `D-tcs.md`).
2. **A wall test before any attempt.** A problem whose resolution would imply or need a famous open conjecture, or
   that runs into a known barrier theorem, is rejected at triage. Rounds 2–4 found the wall only after attacking.
3. **Screen by attempting.** The direct attempt is the harness's strong arm: 14 of 15 on problems resolved in 2026. So
   the screen is one direct attempt per shortlisted problem, not an opinion. A hostile referee reads each one. Traction
   means a sound result beyond the public frontier that points at the full problem.
4. **Depth where there is traction**, in rounds:
   - each brief carries the frontier itself (statements and key lemmas quoted from the sources), not a summary;
   - each attempt gets a distinct lens; one attempt per round tries the other direction (disproof);
   - **the crux step:** after each round, a synthesis names the one statement that would finish the problem given
     what is proved, tests it numerically, and the next round attacks it, with one attempt trying to refute it;
   - attempts may compute (Python sandbox) to find the structure before proving it.
5. **Checks as before:** a hostile referee with no notes on every claim, writing their own checks; a novelty search by
   topic words before calling anything new; Lean for a complete answer where the statement allows; Atlas for every
   Erdős update.

## What counts

- **Success:** a refereed, novelty-checked proof or disproof of a problem on one of the curated lists. Lean-checked if
  feasible. It is not a resolution until a human has reviewed it, and reports will say so.
- **Partial:** a sound result beyond the public frontier that a list's author would count as progress.
- Records, witnesses and barriers are reported, but they are not the goal.

## Pacing

- Stop launching at 85% of the 5-hour window. Keep the weekly limit below about 80% (it resets 5 January 2027).
- Every outcome is recorded in this folder, and Erdős outcomes in the Atlas. Each commit is pushed.

## Predictions (written before the first attempt)

Filled in after triage, before the screen: for each shortlisted problem, P(settled in this run).
