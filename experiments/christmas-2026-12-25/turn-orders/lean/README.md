# Lean proofs for the behind-first picking game

`TurnOrders.lean` formalises sections 1, 2A and 3 (Lemma 1 and Theorem 2 only) of `../RESULTS.md`.
Written and compiled on 2026-12-25 with Lean 4.32.0-rc1 and Mathlib. It has no `sorry`, no `native_decide`, no added axioms and no `set_option`. No human has reviewed it.

Lean checks the proofs. It does not check that the definitions say what the paper says: a person has to read those. They are the `def`s in parts 1 and 4 of the file, each with a comment.

## What is proved

| Lean name | In plain words |
|---|---|
| `lemma1` | One round, n >= 2, values not increasing inside round r, players picking in increasing order of gain with ties broken in any way: \|D_r - δ_r\| <= D_{r+1} <= max(δ_r, D_r - g_r). |
| `theorem2` | For every R >= 1 there is a round r < R with D_R <= δ_r - (g_{r+1} + ... + g_{R-1}). |
| `theorem2_max` | The same, written as a maximum over r < R. |
| `counterexampleA_values` | For v_0 = 2, v_k = 1 - k/M (k >= 1), M = nR, n >= 2, R >= 2 and any tie-breaking: D_R > 1/n, and the last spread is (n-1)/(nR). |
| `counterexampleA_ratio` | So D_R > R/(n-1) times the last spread. |
| `counterexampleA` | For every n >= 2 this profile is positive, strictly decreasing and of the form (19) for every β in [0,1), and no constant C gives D_R <= C (v_{M-n} - v_{M-1}) for all large M = nR. |
| `conjecture18_false` | Conjecture 18, as section 1 of `RESULTS.md` states it, is false. |

Checks of the definitions, also proved:
- A game played by the paper's rule exists for all values (`exists_behindFirst`), and it is unique (`behindFirst_unique`). So the refutation is not about an empty set of games.
- The paper's order is Mathlib's stable sort (`sortsTiesByIndex_iff`).
- `D` and `g` are attained and are the extreme values they should be (`exists_sub_eq_largestMinusSmallest`, `sub_le_largestMinusSmallest`, `exists_gap_eq_g`, `g_le_gap`).
- A game computed by hand: values 16, 9, 4, 1 with two players give gains 17 and 13, so D_2 = 4 (`example_16_9_4_1`).

## How to compile

In WSL, with the project `~/formal` (Mathlib already built). It takes about 25 seconds to a minute.

    cp /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/turn-orders/lean/TurnOrders.lean ~/turnsL/
    cd ~/formal && lake env lean ~/turnsL/TurnOrders.lean

The only output is the axioms list, the same for all seven theorems above:

    'TurnOrders.lemma1' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.theorem2' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.theorem2_max' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.counterexampleA_values' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.counterexampleA_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.counterexampleA' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.conjecture18_false' depends on axioms: [propext, Classical.choice, Quot.sound]

These three are the standard axioms of Lean and Mathlib.

## How faithful the definitions are

The source for the conjecture is the restatement in section 1 of `RESULTS.md`, not the paper's page. I did not open the paper. If that restatement is wrong, `conjecture18_false` refutes the wrong statement.

Choices and differences:
1. **Numbering.** Players, positions, items and rounds all start at 0. The proof of Lemma 1 in the text numbers players from 1.
2. **Orders.** `σ r i` is the player who picks at position i of round r. The game is defined for any orders. The rule is a separate condition on the first R rounds: `BehindFirst` (ties by index, the paper's rule) or `BehindFirstAnyTies` (any tie-breaking). Lemma 1, Theorem 2 and the two explicit statements about A hold for any tie-breaking. The conjecture uses the paper's rule.
3. **Profiles.** A profile is a function v M k. Values with k >= M are unconstrained and unused. Lemma 1 and Theorem 2 use a single sequence v k and need no M.
4. **"f'' in L^1(0,1)"** is read as: f' is continuous on [0,1] and is the integral of an integrable function. In A, f(x) = 1 - x, so any other reading holds too.
5. **Form (19).** a_M is any real sequence, w and f do not depend on M, and the constant in the bounds on w may depend on w and β. The bounds are required for all k >= 0.
6. **"Decreasing"** is strictly decreasing, and positivity and decrease are required for every M, not only large M. Both choices make a counterexample harder.
7. **"For all large M ... at every R"** is read as: there is M_0 such that the bound holds for every R with M = nR >= M_0. C may depend on n and on the profile, not on M.
8. **The second sentence of the conjecture** (the worst-case normalised spread) is not formalised.
9. **β** is any number in [0,1) for which the bounds hold, not the true growth exponent of w. `RESULTS.md` names this possible objection to A; counterexample B, which answers it, is not formalised.

Not formalised: Theorem 7 (counterexample B), Lemma 3, Theorems 4, 5 and 6, and the remarks in 2A about exact values (such as D_R = 1/2 + 1/R for n = 2).
