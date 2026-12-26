# Lean proofs for the behind-first picking game

`TurnOrders.lean` formalises these parts of `../RESULTS.md`: the conjecture (section 1), counterexample A (2A), counterexample B (Theorem 7), Lemma 1 and Theorem 2 (section 3).
Written and compiled on 2026-12-25 with Lean 4.32.0-rc1 and Mathlib. It has no `sorry`, no `native_decide`, no added axioms and no `set_option`. No human has reviewed it.

Lean checks the proofs. It does not check that the definitions say what the paper says: a person has to read those. They are the `def`s in parts 1 and 4 of the file and `sampled` and `Conjecture18NoSingularPart` in part 5, each with a comment.

## The main result: counterexample B

**`counterexampleB_strict`.** There is one function f on [0,1] that is C^infinity, strictly convex, positive and strictly decreasing, with f'' > 0 and f' < 0 on [0,1) and f'(1) = 0, such that for the values v_k = f(k/M), M = nR: for every n >= 2, every constant C and every N there is an R >= N with D_R > C (v_{M-n} - v_{M-1}). This holds for any tie-breaking.

There is no singular part (w = 0), and convex profiles with f'(1) = 0 are a case the paper lists as open. So the objection to counterexample A ("excluded by β >= 0") does not apply here.

**Earlier work.** Two public Zenodo records came first. I know them only from the coordinator of this work and did not open them.
- Henry Chan Jung, records/25634623 (morning of 2026-12-25): already refutes Conjecture 18, with a smooth profile that is neither convex nor concave, and lists the strictly convex case with a flat end as open. So the refutation itself is not new here. `counterexampleB_strict` treats that open case.
- Burak Arslan, records/25613647: earlier for the upper bound of Lemma 1.

| Lean name | In plain words |
|---|---|
| `counterexampleB_strict` | The statement above. |
| `counterexampleB` | The same with "convex" in place of "strictly convex" and f'' > 0. It follows from the first. |
| `counterexampleB_law` | The same f in the words of the conjecture: the law fails for every n >= 2. |
| `conjecture18_noSingularPart_false` | The conjecture restricted to values f(k/M) is false. |
| `conjecture18_false_of_B` | So Conjecture 18 is false. This proof does not use counterexample A (checked by listing its dependencies). |

**The proof differs from the one in `RESULTS.md`.** The two cases are the same, but the stages are replaced by Baire's theorem:
1. *D_R is continuous in the values.* If the values change by at most ε, then D_R changes by at most 2Rε, whatever the tie-breaking (`D_close`). The sorted lists of gains are compared, not the players.
2. *The profiles.* f(x) = 1 + ∫_x^1 ∫_s^1 h(t) dt ds, where h = f'' is a series of smooth bumps with coefficients in [0,1]. There are narrow bumps for step 3 and, for each R, a wide bump that is positive on [0, 1 - 1/R). Each bump vanishes near 1, and they are scaled so that every such series is C^infinity.
3. *The two cases (`two_cases`).* Fix finitely many coefficients and set the others to 0. Then h vanishes near 1. Take R large and add one bump of width 1/M, ending either at 1 - 2/R or at 1 - 1/R. Up to round R-2 both games have the same differences inside rounds, so the same D_{R-2} = X. If X > 0, the first place gives two flat last rounds, so D_R >= X > 0. If X = 0, the second place gives a round R-2 with positive spread, so D_R > 0. In both cases the last spread is 0, so D_R > C times the last spread.
4. *Baire.* For fixed n, C and N, the coefficients with D_R > C (last spread) at some R >= N form an open set by 1 and a dense set by 3. The coefficients form a compact product of intervals, so countably many such sets have a common point. One more family of open dense sets says that some wide bump with R >= j has a positive coefficient. This gives f'' > 0 on [0,1), so f is strictly convex and strictly decreasing.

The price is that f is not explicit. `RESULTS.md` has an explicit construction and a rate (ratio >= 4^j - 2 at stage j). Neither is formalised.

## The other results

| Lean name | In plain words |
|---|---|
| `lemma1` | One round, n >= 2, values not increasing inside round r, players picking in increasing order of gain with ties broken in any way: \|D_r - δ_r\| <= D_{r+1} <= max(δ_r, D_r - g_r). |
| `theorem2` | For every R >= 1 there is a round r < R with D_R <= δ_r - (g_{r+1} + ... + g_{R-1}). |
| `theorem2_max` | The same, written as a maximum over r < R. |
| `counterexampleA_values` | For v_0 = 2, v_k = 1 - k/M (k >= 1), M = nR, n >= 2, R >= 2 and any tie-breaking: D_R > 1/n, and the last spread is (n-1)/(nR). |
| `counterexampleA_ratio` | So D_R > R/(n-1) times the last spread. |
| `counterexampleA` | For every n >= 2 this profile is positive, strictly decreasing and of the form (19) for every β in [0,1), and the law fails for it. |
| `conjecture18_false` | Conjecture 18 as written is false, from A. |

Checks of the definitions, also proved:
- A game played by the paper's rule exists for all values (`exists_behindFirst`), and it is unique (`behindFirst_unique`). So the refutations are not about an empty set of games.
- The paper's order is Mathlib's stable sort (`sortsTiesByIndex_iff`).
- `D` and `g` are attained and are the extreme values they should be (`exists_sub_eq_largestMinusSmallest`, `sub_le_largestMinusSmallest`, `exists_gap_eq_g`, `g_le_gap`).
- A game computed by hand: values 16, 9, 4, 1 with two players give gains 17 and 13, so D_2 = 4 (`example_16_9_4_1`).

## How to compile

In WSL, with the project `~/formal` (Mathlib already built). It takes about a minute.

    cp /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/turn-orders/lean/TurnOrders.lean ~/turnsL/
    cd ~/formal && lake env lean ~/turnsL/TurnOrders.lean

The only output is the axioms list, the same for all twelve theorems in the two tables:

    'TurnOrders.lemma1' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.theorem2' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.theorem2_max' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.counterexampleA_values' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.counterexampleA_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.counterexampleA' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.conjecture18_false' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.counterexampleB_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.counterexampleB' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.counterexampleB_law' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.conjecture18_noSingularPart_false' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurnOrders.conjecture18_false_of_B' depends on axioms: [propext, Classical.choice, Quot.sound]

These three are the standard axioms of Lean and Mathlib.

## How faithful the definitions are

The source for the conjecture is the restatement in section 1 of `RESULTS.md`, not the paper's page. I did not open the paper. `REFEREE.md` compared the restatement with the page through a reading tool and found no difference.

Choices and differences:
1. **Numbering.** Players, positions, items and rounds all start at 0. The proof of Lemma 1 in the text numbers players from 1.
2. **Orders.** `σ r i` is the player who picks at position i of round r. The game is defined for any orders. The rule is a separate condition on the first R rounds: `BehindFirst` (ties by index, the paper's rule) or `BehindFirstAnyTies` (any tie-breaking). Lemma 1, Theorem 2, `counterexampleA_values`, `counterexampleA_ratio`, `counterexampleB_strict` and `counterexampleB` hold for any tie-breaking. The conjecture uses the paper's rule.
3. **Profiles.** A profile is a function v M k. Values with k >= M are unconstrained and unused. Lemma 1 and Theorem 2 use a single sequence v k and need no M. In B, `sampled f M k` is f(k/M).
4. **"f'' in L^1(0,1)"** is read as: f' is continuous on [0,1] and is the integral of an integrable function. In A, f(x) = 1 - x, and in B, f is C^infinity, so any other reading holds too.
5. **Form (19).** a_M is any real sequence, w and f do not depend on M, and the constant in the bounds on w may depend on w and β. The bounds are required for all k >= 0. For B, a_M = 0 and w = 0 (`form19_sampled`).
6. **"Decreasing"** is strictly decreasing, and positivity and decrease are required for every M, not only large M. Both choices make a counterexample harder.
7. **"For all large M ... at every R"** is read as: there is M_0 such that the bound holds for every R with M = nR >= M_0. C may depend on n and on the profile, not on M.
8. **The second sentence of the conjecture** (the worst-case normalised spread) is not formalised.
9. **β** is any number in [0,1) for which the bounds hold, not the true growth exponent of w. This matters for A only.

Not formalised: the explicit construction and the rate in Theorem 7, Lemma 3, Theorems 4, 5 and 6, and the remarks in 2A about exact values (such as D_R = 1/2 + 1/R for n = 2).
