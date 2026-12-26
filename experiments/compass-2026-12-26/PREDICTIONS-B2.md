# Test B, second try: harder problems. Written before any pack exists (26 Dec 2026, 15:05 Toronto)

Why a second try. In the first Test B every one of 16 first-round ideas settled every instance of its problem, so feedback had nothing
to improve (REPORT.md, "Test B"). The planted problems had short solutions. This time the problems are real ones, where nobody
knows a short complete answer.

## The problems (planned; a builder may drop one that cannot pass the gate)

Seven problems with an exact check and instances of growing size. Five are scored on a graded scale, where 0 is what a trivial answer
reaches and 1 is a bound nobody reaches, so a better idea always has room to show:

| pack | instance | certificate | score |
|---|---|---|---|
| hadamard | an order 4m | a Hadamard matrix | settled or not |
| mols | an order n that is not a prime power | mutually orthogonal Latin squares | how many, on a graded scale |
| golfers | groups g of size s | a schedule where no two players meet twice | weeks, against the upper bound |
| covarray | k columns, v symbols | a covering array of strength 2 | rows, against the lower bound |
| graceful | a random tree | a vertex labelling | distinct edge differences |
| zarank | an m by n grid | a 0-1 matrix with no 2 by 2 all-ones rectangle | ones, against the Reiman bound |
| ap3free | a range [1, N] | a set with no 3-term arithmetic progression | size, against a stated scale |

Known methods are faithful versions of methods in the literature, weakest first. Stronger methods exist in the literature for every
problem; proposers are not told which.

## The screen, fixed now

Round 1 is shared by both arms: one proposer, four ideas, lenses 0-3, filed in both arms. A pack goes on to rounds 2 and 3 only if,
after round 1, the mean training leftover (1 minus the best mark, averaged over sizes) is at least 0.10. The screen uses round 1 only,
which both arms share, so it cannot favour either arm.

## Test B, unchanged from PREDICTIONS.md except the tie margin

- Guided: rounds 2 and 3 (lenses 4-7, then 8-11) see the board, the readings and the best programs. Unguided: the same lenses, the first
  brief only.
- Each arm's best program is the one with the most training coverage, round-1 ideas included. Measure: its held-out gain, as a share of
  what the known methods leave.
- A difference under 0.02 is a tie. Unit: the problem. A sign test; 6 of 6 or 7 of 7 is needed for p < 0.05, so with this many problems
  the result is a hint at most.
- Proposers use no tools; they read the brief and write their ideas. Same model in both arms.

## Predictions

- The screen admits 6 of 7 packs. Hadamard is the one at risk, because a first-round proposer knows Paley and Kronecker products.
- On the admitted packs: guided wins on 4, ties on 1, loses on 1.
- In the guided arm the best program comes from round 2 or 3 on at least 4 packs; in the unguided arm on at most 3.
- No program in either arm beats a record in the literature. These are real problems; a record would need a new idea, which is what is
  being measured, and I expect none.

What this cannot show: that guidance finds new mathematics on an open problem. A win here means feedback helps a search climb further on
problems where the climb is long. That is problem 3 in part.
