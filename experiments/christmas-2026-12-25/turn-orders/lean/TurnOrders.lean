import Mathlib

/-!
# The behind-first picking game: a one-round lemma, a bound for every game,
# and a refutation of the "end-of-game law"

Subject: Conjecture 18 of arXiv:2612.33660v1. The informal text is `../RESULTS.md`
(sections 1, 2 and 3). Everything is over the real numbers.

Contents.
1. The game, with checks of the definitions.
2. Lemma 1: one round.
3. Theorem 2: a bound for every game.
4. The conjecture, and counterexample A (one valuable first item, a singular part `w = (1,0,0,...)`).
5. Counterexample B (one smooth, strictly convex, flat profile, no singular part, all `n ≥ 2` at once), and a
   second proof that the conjecture is false. This is the main refutation: `counterexampleB_strict`, `counterexampleB`,
   `counterexampleB_law`, `conjecture18_noSingularPart_false`, `conjecture18_false_of_B`.

Conventions.
* There are `n` players, the elements of `Fin n`, that is 0, 1, ..., n-1.
* The items are numbered 0, 1, 2, ...; item `k` has value `v k`.
* Rounds are numbered from 0. Round `r` uses the items `n*r, n*r+1, ..., n*r+(n-1)`.
* Positions inside a round are also elements of `Fin n`; position 0 picks first.
-/

namespace TurnOrders

variable {n : ℕ}

/-! ## 1. The game -/

/-- The gain of each player after `r` rounds.
`σ r` is the order of round `r`: `σ r i` is the player who picks at position `i`.
So `(σ r).symm p` is the position of player `p` in round `r`, and in that round player `p`
receives the item number `n*r + (position of p)`. Before the first round all gains are 0. -/
noncomputable def gain (v : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) : ℕ → Fin n → ℝ
  | 0, _ => 0
  | r + 1, p => gain v σ r p + v (n * r + ((σ r).symm p : ℕ))

/-- The largest minus the smallest of `n` numbers. -/
noncomputable def largestMinusSmallest (G : Fin n → ℝ) : ℝ := (⨆ p, G p) - (⨅ p, G p)

/-- `D v σ r` (in the text `D_r`): the largest minus the smallest gain after `r` rounds. -/
noncomputable def D (v : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (r : ℕ) : ℝ :=
  largestMinusSmallest (gain v σ r)

/-- `δ n v r` (in the text `delta_r`): the spread of round `r`, which is the value of its first
item minus the value of its last item. -/
def δ (n : ℕ) (v : ℕ → ℝ) (r : ℕ) : ℝ := v (n * r) - v (n * r + (n - 1))

/-- `g n v r` (in the text `g_r`): the smallest of the `n - 1` consecutive gaps
`v (n*r+i) - v (n*r+i+1)`, `0 ≤ i < n - 1`, inside round `r`. (Used for `n ≥ 2` only.) -/
noncomputable def g (n : ℕ) (v : ℕ → ℝ) (r : ℕ) : ℝ :=
  ⨅ i : Fin (n - 1), (v (n * r + i) - v (n * r + i + 1))

/-- The order `τ` puts the players in increasing order of the gains `G`.
Nothing is said about players with equal gains: ties may be broken in any way. -/
def Sorts (G : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → G (τ i) ≤ G (τ j)

/-- The order `τ` puts the players in increasing order of the gains `G`, and players with equal
gains in increasing order of their index. -/
def SortsTiesByIndex (G : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → G (τ i) < G (τ j) ∨ (G (τ i) = G (τ j) ∧ τ i < τ j)

/-- In each of the first `R` rounds the players pick in increasing order of their current gain,
with ties broken in any way (even differently in each round). -/
def BehindFirstAnyTies (v : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (R : ℕ) : Prop :=
  ∀ r < R, Sorts (gain v σ r) (σ r)

/-- The paper's behind-first rule, for the first `R` rounds: the players of each round pick in
increasing order of their current gain, ties broken by index. -/
def BehindFirst (v : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (R : ℕ) : Prop :=
  ∀ r < R, SortsTiesByIndex (gain v σ r) (σ r)

/-- The values do not increase inside round `r`. -/
def NonincreasingInRound (n : ℕ) (v : ℕ → ℝ) (r : ℕ) : Prop :=
  ∀ i, i + 1 < n → v (n * r + i + 1) ≤ v (n * r + i)

/-! ### Checks of the definitions -/

/-- The paper's rule is one of the ways to break ties. -/
theorem BehindFirst.anyTies {v : ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin n)} {R : ℕ}
    (h : BehindFirst v σ R) : BehindFirstAnyTies v σ R := by
  intro r hr i j hij
  rcases h r hr i j hij with h1 | h1
  · exact h1.le
  · exact h1.1.le

/-- `SortsTiesByIndex` is the stable sort of Mathlib, so there is exactly one such order. -/
theorem sortsTiesByIndex_iff (G : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    SortsTiesByIndex G τ ↔ τ = Tuple.sort G := by
  rw [Tuple.eq_sort_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hij
      rcases hij.eq_or_lt with h1 | h1
      · rw [h1]
      · rcases h i j h1 with h2 | h2
        · exact h2.le
        · exact h2.1.le
    · intro i j hij he
      rcases h i j hij with h2 | h2
      · exact absurd he h2.ne
      · exact h2.2
  · rintro ⟨h1, h2⟩ i j hij
    rcases (h1 hij.le : G (τ i) ≤ G (τ j)).lt_or_eq with h3 | h3
    · exact Or.inl h3
    · exact Or.inr ⟨h3, h2 i j hij h3⟩

/-- Auxiliary: the gains of the game played by the paper's rule. -/
noncomputable def ruleGain (n : ℕ) (v : ℕ → ℝ) : ℕ → Fin n → ℝ
  | 0, _ => 0
  | r + 1, p => ruleGain n v r p + v (n * r + ((Tuple.sort (ruleGain n v r)).symm p : ℕ))

/-- For all values, a game played by the paper's rule exists. -/
theorem exists_behindFirst (n : ℕ) (v : ℕ → ℝ) :
    ∃ σ : ℕ → Equiv.Perm (Fin n), ∀ R, BehindFirst v σ R := by
  refine ⟨fun r => Tuple.sort (ruleGain n v r), ?_⟩
  have key : ∀ r, gain v (fun r => Tuple.sort (ruleGain n v r)) r = ruleGain n v r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      funext p
      simp only [gain, ruleGain, ih]
  intro R r _
  rw [sortsTiesByIndex_iff, key]

/-- The paper's rule determines the game: two games played by it with the same values have the
same orders and the same gains. -/
theorem behindFirst_unique {v : ℕ → ℝ} {σ σ' : ℕ → Equiv.Perm (Fin n)} {R : ℕ}
    (h : BehindFirst v σ R) (h' : BehindFirst v σ' R) :
    (∀ r < R, σ r = σ' r) ∧ ∀ r ≤ R, gain v σ r = gain v σ' r := by
  have key : ∀ r ≤ R, gain v σ r = gain v σ' r := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have e := ih (by omega)
      have h1 := (sortsTiesByIndex_iff _ _).1 (h r (by omega))
      have h2 := (sortsTiesByIndex_iff _ _).1 (h' r (by omega))
      funext p
      simp only [gain]
      rw [h1, h2, e]
  refine ⟨fun r hr => ?_, key⟩
  rw [(sortsTiesByIndex_iff _ _).1 (h r hr), (sortsTiesByIndex_iff _ _).1 (h' r hr), key r hr.le]

/-- Every difference of two of the numbers is at most the largest minus the smallest. -/
theorem sub_le_largestMinusSmallest (G : Fin n → ℝ) (p q : Fin n) :
    G p - G q ≤ largestMinusSmallest G := by
  have h1 : G p ≤ ⨆ p, G p := le_ciSup (Set.finite_range G).bddAbove p
  have h2 : (⨅ p, G p) ≤ G q := ciInf_le (Set.finite_range G).bddBelow q
  unfold largestMinusSmallest
  linarith

/-- For at least one player, the largest minus the smallest is the difference of two of the
numbers. With `sub_le_largestMinusSmallest` this says that the definition means what it should. -/
theorem exists_sub_eq_largestMinusSmallest (hn : 0 < n) (G : Fin n → ℝ) :
    ∃ p q : Fin n, largestMinusSmallest G = G p - G q := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := G)
  obtain ⟨q, hq⟩ := exists_eq_ciInf_of_finite (f := G)
  exact ⟨p, q, by rw [largestMinusSmallest, hp, hq]⟩

/-- `g n v r` is at most every consecutive gap inside round `r`. -/
theorem g_le_gap (v : ℕ → ℝ) (r i : ℕ) (hi : i + 1 < n) :
    g n v r ≤ v (n * r + i) - v (n * r + i + 1) :=
  ciInf_le (f := fun i : Fin (n - 1) => v (n * r + i) - v (n * r + i + 1))
    (Set.finite_range _).bddBelow ⟨i, by omega⟩

/-- For `n ≥ 2`, `g n v r` is one of the consecutive gaps inside round `r`. -/
theorem exists_gap_eq_g (hn : 2 ≤ n) (v : ℕ → ℝ) (r : ℕ) :
    ∃ i, i + 1 < n ∧ g n v r = v (n * r + i) - v (n * r + i + 1) := by
  haveI : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite
    (f := fun i : Fin (n - 1) => v (n * r + i) - v (n * r + i + 1))
  exact ⟨i, by omega, hi.symm⟩

/-- A game computed by hand, as a test of the definitions: two players, two rounds, values
16, 9, 4, 1. In round 0 all gains are 0, so player 0 picks first (tie broken by index) and gets 16;
player 1 gets 9. In round 1 player 1 is behind, picks first and gets 4; player 0 gets 1.
The gains are 17 and 13, so `D_2 = 4`. -/
theorem example_16_9_4_1 (v : ℕ → ℝ) (h0 : v 0 = 16) (h1 : v 1 = 9) (h2 : v 2 = 4) (h3 : v 3 = 1)
    (σ : ℕ → Equiv.Perm (Fin 2)) (hσ : BehindFirst v σ 2) :
    gain v σ 2 0 = 17 ∧ gain v σ 2 1 = 13 ∧ D v σ 2 = 4 := by
  -- an order of two players in which player `a` comes before player `b`
  have pos : ∀ (τ : Equiv.Perm (Fin 2)) (a b : Fin 2), τ 0 = a → τ 1 = b →
      τ.symm a = 0 ∧ τ.symm b = 1 := by
    rintro τ a b rfl rfl; simp
  have two : ∀ x y : Fin 2, x < y → x = 0 ∧ y = 1 := by decide
  have a0 : σ 0 0 = 0 ∧ σ 0 1 = 1 := by
    rcases hσ 0 (by omega) 0 1 (by decide) with h | h
    · simp [gain] at h
    · exact two _ _ h.2
  obtain ⟨p0, p1⟩ := pos _ _ _ a0.1 a0.2
  have g0 : gain v σ 1 0 = 16 := by simp [gain, p0, h0]
  have g1 : gain v σ 1 1 = 9 := by simp [gain, p1, h1]
  have a1 : σ 1 0 = 1 ∧ σ 1 1 = 0 := by
    have hne : σ 1 0 ≠ σ 1 1 := fun h => by simpa using (σ 1).injective h
    have hcases : ∀ x y : Fin 2, x ≠ y → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by decide
    rcases hcases _ _ hne with h | h
    · exfalso
      have := hσ 1 (by omega) 0 1 (by decide)
      rw [h.1, h.2, g0, g1] at this
      norm_num at this
    · exact h
  obtain ⟨q1, q0⟩ := pos _ _ _ a1.1 a1.2
  have k0 : gain v σ 2 0 = 17 := by
    rw [gain, g0, q0]; norm_num [h3]
  have k1 : gain v σ 2 1 = 13 := by
    rw [gain, g1, q1]; norm_num [h2]
  refine ⟨k0, k1, le_antisymm ?_ ?_⟩
  · obtain ⟨p, q, hpq⟩ := exists_sub_eq_largestMinusSmallest (by omega) (gain v σ 2)
    rw [D, hpq]
    fin_cases p <;> fin_cases q <;> simp [k0, k1] <;> norm_num
  · have := sub_le_largestMinusSmallest (gain v σ 2) 0 1
    rw [k0, k1] at this
    rw [D]; linarith

/-! ## 2. Lemma 1: one round -/

/-- Values that do not increase inside a round: later items of the round are not larger. -/
theorem NonincreasingInRound.le {v : ℕ → ℝ} {r : ℕ} (h : NonincreasingInRound n v r)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) : v (n * r + j) ≤ v (n * r + i) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (h j hj).trans (ih (by omega))

/-- **Lemma 1** (one round). If the values do not increase inside round `r` and the players of
round `r` pick in increasing order of their gain (ties broken in any way), then
`|D_r - δ_r| ≤ D_{r+1} ≤ max (δ_r) (D_r - g_r)`.
Nothing is assumed about the other rounds. -/
theorem lemma1 (hn : 2 ≤ n) (v : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (r : ℕ)
    (hsort : Sorts (gain v σ r) (σ r)) (hv : NonincreasingInRound n v r) :
    |D v σ r - δ n v r| ≤ D v σ (r + 1) ∧
      D v σ (r + 1) ≤ max (δ n v r) (D v σ r - g n v r) := by
  -- the gain after the round, in terms of the position `i` of the player
  have hG : ∀ i, gain v σ (r + 1) (σ r i) = gain v σ r (σ r i) + v (n * r + (i : ℕ)) := by
    intro i; simp [gain]
  constructor
  · -- compare the first and the last player of the round
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    have hle : ∀ i j : Fin n, i ≤ j → gain v σ r (σ r i) ≤ gain v σ r (σ r j) := by
      intro i j hij
      rcases hij.eq_or_lt with h | h
      · rw [h]
      · exact hsort i j h
    have hD : D v σ r = gain v σ r (σ r b) - gain v σ r (σ r a) := by
      apply le_antisymm
      · obtain ⟨p, q, hpq⟩ := exists_sub_eq_largestMinusSmallest (by omega) (gain v σ r)
        have h1 := hle ((σ r).symm p) b (Fin.le_def.2 (by have := ((σ r).symm p).2; simp only [b]; omega))
        have h2 := hle a ((σ r).symm q) (Fin.le_def.2 (by simp [a]))
        rw [Equiv.apply_symm_apply] at h1 h2
        rw [D, hpq]; linarith
      · exact sub_le_largestMinusSmallest _ _ _
    have h1 : gain v σ (r + 1) (σ r a) - gain v σ (r + 1) (σ r b) ≤ D v σ (r + 1) :=
      sub_le_largestMinusSmallest _ _ _
    have h2 : gain v σ (r + 1) (σ r b) - gain v σ (r + 1) (σ r a) ≤ D v σ (r + 1) :=
      sub_le_largestMinusSmallest _ _ _
    rw [hG, hG] at h1 h2
    have ea : v (n * r + (a : ℕ)) = v (n * r) := by simp [a]
    have eb : v (n * r + (b : ℕ)) = v (n * r + (n - 1)) := rfl
    rw [ea, eb] at h1 h2
    rw [abs_le, hD, δ]
    constructor <;> linarith
  · obtain ⟨p, q, hpq⟩ := exists_sub_eq_largestMinusSmallest (by omega) (gain v σ (r + 1))
    obtain ⟨i, rfl⟩ := (σ r).surjective p
    obtain ⟨j, rfl⟩ := (σ r).surjective q
    rw [D, hpq, hG, hG]
    have hi := i.2
    have hj := j.2
    rcases lt_trichotomy i j with h | h | h
    · -- the player with the larger new gain picked earlier
      apply le_max_of_le_left
      have h1 := hsort i j h
      have h2 : v (n * r + (i : ℕ)) ≤ v (n * r) := by
        simpa using hv.le (Nat.zero_le (i : ℕ)) hi
      have h3 : v (n * r + (n - 1)) ≤ v (n * r + (j : ℕ)) := hv.le (by omega) (by omega)
      rw [δ]; linarith
    · subst h
      apply le_max_of_le_left
      have h3 : v (n * r + (n - 1)) ≤ v (n * r) := by
        simpa using hv.le (Nat.zero_le (n - 1)) (by omega)
      rw [δ]; linarith
    · -- the player with the larger new gain picked later
      apply le_max_of_le_right
      have hij : (j : ℕ) < (i : ℕ) := h
      have h1 : gain v σ r (σ r i) - gain v σ r (σ r j) ≤ D v σ r :=
        sub_le_largestMinusSmallest _ _ _
      have h2 : v (n * r + (i : ℕ)) ≤ v (n * r + (j : ℕ) + 1) := by
        have := hv.le (i := j + 1) (j := i) (by omega) hi
        simpa [add_assoc] using this
      have h3 := g_le_gap (n := n) v r j (by omega)
      linarith

/-! ## 3. Theorem 2: a bound for every game -/

/-- **Theorem 2.** After `R ≥ 1` rounds there is a round `r < R` with
`D_R ≤ δ_r - (g_{r+1} + ... + g_{R-1})`. An empty sum is 0. -/
theorem theorem2 (hn : 2 ≤ n) (v : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (R : ℕ) (hR : 1 ≤ R)
    (hσ : BehindFirstAnyTies v σ R) (hv : ∀ r < R, NonincreasingInRound n v r) :
    ∃ r < R, D v σ R ≤ δ n v r - ∑ s ∈ Finset.Ioo r R, g n v s := by
  induction R, hR using Nat.le_induction with
  | base =>
    refine ⟨0, by omega, ?_⟩
    have h := (lemma1 hn v σ 0 (hσ 0 (by omega)) (hv 0 (by omega))).2
    have h0 : D v σ 0 = 0 := by
      haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      simp [D, largestMinusSmallest, gain]
    obtain ⟨i, hi, hgi⟩ := exists_gap_eq_g hn v 0
    have hg : 0 ≤ g n v 0 := by
      rw [hgi]; linarith [hv 0 (by omega) i hi]
    have hd : 0 ≤ δ n v 0 := by
      have := (hv 0 (by omega)).le (Nat.zero_le (n - 1)) (by omega)
      simp only [δ]; simp only [Nat.add_zero] at this; linarith
    have he : Finset.Ioo 0 1 = (∅ : Finset ℕ) := by decide
    rw [he, Finset.sum_empty, sub_zero]
    refine h.trans (max_le le_rfl ?_)
    rw [h0]; linarith
  | succ R hR ih =>
    obtain ⟨r, hr, hD⟩ := ih (fun r hr => hσ r (by omega)) (fun r hr => hv r (by omega))
    have h := (lemma1 hn v σ R (hσ R (by omega)) (hv R (by omega))).2
    rcases le_max_iff.1 h with h1 | h1
    · refine ⟨R, by omega, ?_⟩
      have he : Finset.Ioo R (R + 1) = ∅ := by ext x; simp
      rw [he, Finset.sum_empty, sub_zero]; exact h1
    · refine ⟨r, by omega, ?_⟩
      have he : Finset.Ioo r (R + 1) = insert R (Finset.Ioo r R) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      rw [he, Finset.sum_insert (by simp)]
      linarith

/-- **Theorem 2, with the maximum written out:**
`D_R ≤ max over 0 ≤ r < R of (δ_r - (g_{r+1} + ... + g_{R-1}))`. -/
theorem theorem2_max (hn : 2 ≤ n) (v : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (R : ℕ) (hR : 1 ≤ R)
    (hσ : BehindFirstAnyTies v σ R) (hv : ∀ r < R, NonincreasingInRound n v r) :
    D v σ R ≤ (Finset.range R).sup' (Finset.nonempty_range_iff.2 (by omega))
      (fun r => δ n v r - ∑ s ∈ Finset.Ioo r R, g n v s) := by
  obtain ⟨r, hr, h⟩ := theorem2 hn v σ R hR hσ hv
  exact (Finset.le_sup'_iff _).2 ⟨r, Finset.mem_range.2 hr, h⟩

/-! ## 4. The conjecture (Conjecture 18, "end-of-game law") and counterexample A -/

/-- The lower bound that follows from Lemma 1: a round of spread `δ_s` lowers `D` by at most `δ_s`.
So `D_R ≥ D_r - (δ_r + ... + δ_{R-1})` for `r ≤ R`. -/
theorem D_lower_bound (hn : 2 ≤ n) (v : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (r R : ℕ)
    (hrR : r ≤ R) (hσ : BehindFirstAnyTies v σ R) (hv : ∀ s < R, NonincreasingInRound n v s) :
    D v σ r - ∑ s ∈ Finset.Ico r R, δ n v s ≤ D v σ R := by
  induction R, hrR using Nat.le_induction with
  | base => simp
  | succ R hR ih =>
    have h1 := ih (fun s hs => hσ s (by omega)) (fun s hs => hv s (by omega))
    have h2 := (lemma1 hn v σ R (hσ R (by omega)) (hv R (by omega))).1
    rw [Finset.sum_Ico_succ_top hR]
    linarith [(abs_le.1 h2).2]

/-! ### The hypotheses of the conjecture

A *profile* is a function `v : ℕ → ℕ → ℝ`. For each number of items `M` it gives the values
`v M 0, v M 1, ..., v M (M-1)`. The numbers `v M k` with `k ≥ M` play no role: no hypothesis
mentions them, and the game with `M` items does not use them. -/

/-- All values are positive. -/
def Positive (v : ℕ → ℕ → ℝ) : Prop := ∀ M k, k < M → 0 < v M k

/-- For each `M` the values are strictly decreasing. -/
def StrictlyDecreasing (v : ℕ → ℕ → ℝ) : Prop := ∀ M k, k + 1 < M → v M (k + 1) < v M k

/-- `f` is in `C^1([0,1])` and `f''` is in `L^1(0,1)`: on `[0,1]` the function `f` has a continuous
derivative `f'` (one-sided at 0 and 1), and `f'` is the integral of an integrable function `f''`. -/
def C1WithIntegrableSecondDerivative (f : ℝ → ℝ) : Prop :=
  ∃ f' f'' : ℝ → ℝ,
    (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc 0 1) x) ∧
    ContinuousOn f' (Set.Icc 0 1) ∧
    IntervalIntegrable f'' MeasureTheory.volume 0 1 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f' x = f' 0 + ∫ t in (0 : ℝ)..x, f'' t

/-- The two bounds on the differences of `w`, with exponent `β`: for some constant `C` and all `k`,
`|w(k+1) - w(k)| ≤ C (k+1)^(β-1)` and `|w(k+2) - 2w(k+1) + w(k)| ≤ C (k+1)^(β-2)`. -/
def DifferenceBounds (β : ℝ) (w : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ k : ℕ,
    |w (k + 1) - w k| ≤ C * ((k : ℝ) + 1) ^ (β - 1) ∧
    |w (k + 2) - 2 * w (k + 1) + w k| ≤ C * ((k : ℝ) + 1) ^ (β - 2)

/-- Form (19) of the paper with exponent `β`: `v_k = a_M w(k) + f(k/M)` for `0 ≤ k < M`, where `w`
is a function of the pick index with the two difference bounds, `f` is in `C^1([0,1])` with `f''`
in `L^1(0,1)`, and `w` and `f` do not depend on `M`. -/
def Form19 (β : ℝ) (v : ℕ → ℕ → ℝ) : Prop :=
  ∃ (a : ℕ → ℝ) (w : ℕ → ℝ) (f : ℝ → ℝ),
    DifferenceBounds β w ∧ C1WithIntegrableSecondDerivative f ∧
    ∀ M k, k < M → v M k = a M * w k + f ((k : ℝ) / M)

/-- The conclusion of the conjecture for `n` players and the profile `v`: there is a constant `C`
such that for all large `M = n*R` the paper's behind-first rule gives
`D_R ≤ C (v_{M-n} - v_{M-1})`. The constant may depend on `n` and on the profile, not on `M`. -/
def EndOfGameLaw (n : ℕ) (v : ℕ → ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (M₀ : ℕ), ∀ R : ℕ, M₀ ≤ n * R →
    ∀ σ : ℕ → Equiv.Perm (Fin n), BehindFirst (v (n * R)) σ R →
      D (v (n * R)) σ R ≤ C * (v (n * R) (n * R - n) - v (n * R) (n * R - 1))

/-- **Conjecture 18**, first sentence, as section 1 of `RESULTS.md` restates it: if the values are
positive, strictly decreasing and of the form (19) with `0 ≤ β < 1`, then the end-of-game law
holds for every `n ≥ 2`. -/
def Conjecture18 : Prop :=
  ∀ (v : ℕ → ℕ → ℝ) (β : ℝ), 0 ≤ β → β < 1 →
    Positive v → StrictlyDecreasing v → Form19 β v →
      ∀ n : ℕ, 2 ≤ n → EndOfGameLaw n v

/-! ### Counterexample A: one valuable first item -/

/-- Counterexample A: `v_0 = 2` and `v_k = 1 - k/M` for `k ≥ 1`. -/
noncomputable def vA (M k : ℕ) : ℝ := if k = 0 then 2 else 1 - (k : ℝ) / M

theorem vA_positive : Positive vA := by
  intro M k hk
  unfold vA
  split_ifs with h
  · norm_num
  · have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have : (k : ℝ) < M := by exact_mod_cast hk
    have : (k : ℝ) / M < 1 := (div_lt_one hM).2 this
    linarith

theorem vA_strictlyDecreasing : StrictlyDecreasing vA := by
  intro M k hk
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h1 : (k : ℝ) / M < ((k + 1 : ℕ) : ℝ) / M := by
    apply div_lt_div_of_pos_right _ hM
    push_cast; linarith
  have h0 : (0 : ℝ) ≤ (k : ℝ) / M := by positivity
  unfold vA
  rw [if_neg (Nat.succ_ne_zero k)]
  split_ifs with h
  · linarith
  · linarith

/-- Counterexample A has the form (19) for every `β < 1` (so in particular for `0 ≤ β < 1`), with
`a_M = 1`, `w = (1, 0, 0, ...)` and `f x = 1 - x`. -/
theorem vA_form19 (β : ℝ) : Form19 β vA := by
  refine ⟨fun _ => 1, fun k => if k = 0 then 1 else 0, fun x => 1 - x, ?_, ?_, ?_⟩
  · refine ⟨1, fun k => ?_⟩
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · have h0 : k ≠ 0 := by omega
      simp only [h0, Nat.succ_ne_zero, if_false]
      constructor
      · simp; positivity
      · simp; positivity
  · refine ⟨fun _ => -1, fun _ => 0, ?_, continuousOn_const, ?_, ?_⟩
    · intro x _
      simpa using ((hasDerivAt_id x).const_sub 1).hasDerivWithinAt
    · simp
    · intro x _; simp
  · intro M k _
    change (if k = 0 then (2 : ℝ) else 1 - (k : ℝ) / M)
      = 1 * (if k = 0 then 1 else 0) + (1 - (k : ℝ) / M)
    split_ifs with h
    · subst h; norm_num
    · ring

/-- **Counterexample A, explicit.** For every `n ≥ 2` and `R ≥ 2`, with `M = n*R` and any way of
breaking ties, `D_R > 1/n`, while the last spread `v_{M-n} - v_{M-1}` is `(n-1)/(n*R)`. -/
theorem counterexampleA_values (hn : 2 ≤ n) (R : ℕ) (hR : 2 ≤ R) (σ : ℕ → Equiv.Perm (Fin n))
    (hσ : BehindFirstAnyTies (vA (n * R)) σ R) :
    1 / (n : ℝ) < D (vA (n * R)) σ R ∧
      vA (n * R) (n * R - n) - vA (n * R) (n * R - 1) = ((n : ℝ) - 1) / (n * R) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hMpos : (0 : ℝ) < n * R := mul_pos hn0 hR0
  have hmono : ∀ r < R, NonincreasingInRound n (vA (n * R)) r := by
    intro r hr i hi
    have h1 : n * r + n ≤ n * R := by
      calc n * r + n = n * (r + 1) := by ring
        _ ≤ n * R := Nat.mul_le_mul_left n hr
    exact (vA_strictlyDecreasing (n * R) (n * r + i) (by omega)).le
  have hcast : ((n * R : ℕ) : ℝ) = n * R := by push_cast; ring
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  -- the spreads
  have hδ0 : δ n (vA (n * R)) 0 = 1 + ((n : ℝ) - 1) / (n * R) := by
    have h : n - 1 ≠ 0 := by omega
    simp only [δ, vA, Nat.mul_zero, Nat.zero_add, if_true, if_neg h, hcast, hn1]
    ring
  have hδ : ∀ s, 1 ≤ s → δ n (vA (n * R)) s = ((n : ℝ) - 1) / (n * R) := by
    intro s hs
    have h0 : 0 < n * s := Nat.mul_pos (by omega) (by omega)
    have h : n * s ≠ 0 := by omega
    have h' : n * s + (n - 1) ≠ 0 := by omega
    simp only [δ, vA, if_neg h, if_neg h', hcast, Nat.cast_add, hn1]
    ring
  constructor
  · -- `D_1 = δ_0`, and the later rounds repay at most their spreads
    have hD0 : D (vA (n * R)) σ 0 = 0 := by
      haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      simp [D, largestMinusSmallest, gain]
    have hD1 : δ n (vA (n * R)) 0 ≤ D (vA (n * R)) σ 1 := by
      have h := (lemma1 hn _ σ 0 (hσ 0 (by omega)) (hmono 0 (by omega))).1
      rw [hD0, zero_sub, abs_neg] at h
      exact (le_abs_self _).trans h
    have hlow := D_lower_bound hn (vA (n * R)) σ 1 R (by omega) hσ hmono
    have hsum : ∑ s ∈ Finset.Ico 1 R, δ n (vA (n * R)) s
        = ((R : ℝ) - 1) * (((n : ℝ) - 1) / (n * R)) := by
      rw [Finset.sum_congr rfl (fun s hs => hδ s (Finset.mem_Ico.1 hs).1), Finset.sum_const,
        Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega)]
      norm_num
    rw [hsum] at hlow
    rw [hδ0] at hD1
    have hid : 1 + ((n : ℝ) - 1) / (n * R) - ((R : ℝ) - 1) * (((n : ℝ) - 1) / (n * R))
        = 1 / n + 2 * (((n : ℝ) - 1) / (n * R)) := by
      field_simp; ring
    have hpos : 0 < ((n : ℝ) - 1) / (n * R) := div_pos (by linarith) hMpos
    linarith
  · have h := hδ (R - 1) (by omega)
    have e1 : n * R - n = n * (R - 1) := by rw [Nat.mul_sub, Nat.mul_one]
    have e2 : n * R - 1 = n * (R - 1) + (n - 1) := by
      have : n * R = n * (R - 1) + n := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [e1, e2]; exact h

/-- **Counterexample A, the ratio.** For every `n ≥ 2` and `R ≥ 2`, with `M = n*R` and any way of
breaking ties, `D_R` is more than `R/(n-1)` times the last spread `v_{M-n} - v_{M-1}`. -/
theorem counterexampleA_ratio (hn : 2 ≤ n) (R : ℕ) (hR : 2 ≤ R) (σ : ℕ → Equiv.Perm (Fin n))
    (hσ : BehindFirstAnyTies (vA (n * R)) σ R) :
    (R : ℝ) / ((n : ℝ) - 1) * (vA (n * R) (n * R - n) - vA (n * R) (n * R - 1))
      < D (vA (n * R)) σ R := by
  obtain ⟨h1, h2⟩ := counterexampleA_values hn R hR σ hσ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [h2]
  have : (R : ℝ) / ((n : ℝ) - 1) * (((n : ℝ) - 1) / (n * R)) = 1 / n := by
    field_simp
  rw [this]; exact h1

/-- For every `n ≥ 2`, no constant `C` gives `D_R ≤ C (v_{M-n} - v_{M-1})` for all large `M = n*R`
in counterexample A, under the paper's rule. -/
theorem vA_not_endOfGameLaw (hn : 2 ≤ n) : ¬ EndOfGameLaw n vA := by
  rintro ⟨C, M₀, h⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨N, hN⟩ := exists_nat_ge (C * ((n : ℝ) - 1))
  let R := max (max N M₀) 2
  have hR2 : 2 ≤ R := le_max_right _ _
  have hRN : N ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRM : M₀ ≤ n * R :=
    ((le_max_right _ _).trans (le_max_left _ _) : M₀ ≤ R).trans (Nat.le_mul_of_pos_left R (by omega))
  obtain ⟨σ, hσ⟩ := exists_behindFirst n (vA (n * R))
  have h1 := h R hRM σ (hσ R)
  have h2 := counterexampleA_ratio hn R hR2 σ (hσ R).anyTies
  have h3 := (counterexampleA_values hn R hR2 σ (hσ R).anyTies).2
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hpos : 0 ≤ vA (n * R) (n * R - n) - vA (n * R) (n * R - 1) := by
    rw [h3]; exact div_nonneg (by linarith) (by positivity)
  have hC : C ≤ (R : ℝ) / ((n : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    exact hN.trans (by exact_mod_cast hRN)
  have := mul_le_mul_of_nonneg_right hC hpos
  linarith

/-- **Counterexample A as a refutation, in one statement.** For every `n ≥ 2` there is a profile
(it is `v_0 = 2`, `v_k = 1 - k/M` for `k ≥ 1`) that is positive, strictly decreasing and of the
form (19) for every `β` in `[0,1)`, and for which no constant `C` gives
`D_R ≤ C (v_{M-n} - v_{M-1})` for all large `M = n*R`. -/
theorem counterexampleA (n : ℕ) (hn : 2 ≤ n) :
    ∃ v : ℕ → ℕ → ℝ,
      (∀ M k, v M k = if k = 0 then 2 else 1 - (k : ℝ) / M) ∧
      Positive v ∧ StrictlyDecreasing v ∧ (∀ β : ℝ, 0 ≤ β → β < 1 → Form19 β v) ∧
      ¬ EndOfGameLaw n v :=
  ⟨vA, fun _ _ => rfl, vA_positive, vA_strictlyDecreasing, fun β _ _ => vA_form19 β,
    vA_not_endOfGameLaw hn⟩

/-- **Conjecture 18, as stated, is false.** (`counterexampleA` says more: it fails for every
`n ≥ 2` and every `β` in `[0,1)`.) -/
theorem conjecture18_false : ¬ Conjecture18 := fun h =>
  vA_not_endOfGameLaw le_rfl
    (h vA 0 le_rfl one_pos vA_positive vA_strictlyDecreasing (vA_form19 0) 2 le_rfl)

/-! ## 5. Counterexample B: a smooth flat convex profile without singular part

Here `w = 0`: the values are `v_k = f(k/M)` for one fixed function `f`, which is positive, strictly
decreasing, strictly convex and `C^∞`, with `f'(1) = 0`. One and the same `f` violates the end-of-game law
for every `n ≥ 2`, every constant and infinitely many `R`. This is Theorem 7 of `RESULTS.md`.

The proof is not the one in `RESULTS.md`, but it uses the same two cases. The profiles are written
as `f(x) = 1 + ∫_x^1 ∫_s^1 h(t) dt ds` with `h = f'' ≥ 0`, and `h` is a series of smooth bumps with
coefficients in `[0,1]`. For fixed `n`, `C` and `N`, the coefficients for which
`D_R > C (v_{M-n} - v_{M-1})` at some `R ≥ N` form a set that is open (`D_R` is a continuous
function of the values) and dense (the two cases). By Baire's theorem some choice of the
coefficients lies in all these sets at once. -/

/-! ### 5.1 The game depends continuously on the values -/

/-- A permutation of positions cannot send all positions up to `i` below `i`. -/
theorem exists_le_le_perm (ρ : Equiv.Perm (Fin n)) (i : Fin n) : ∃ k ≤ i, i ≤ ρ k := by
  by_contra hcon
  push Not at hcon
  have h1 : (Finset.Iic i).card ≤ (Finset.Iio i).card := by
    apply Finset.card_le_card_of_injOn ρ
    · intro k hk
      have hk' : k ≤ i := by simpa using hk
      simpa using hcon k hk'
    · exact ρ.injective.injOn
  rw [Fin.card_Iic, Fin.card_Iio] at h1
  omega

/-- If `H`, after renaming the players, is within `ε` of `G - c`, then the same holds for the
sorted lists. One half of the statement. -/
theorem sorted_close_aux {G H : Fin n → ℝ} {τ τ' : Equiv.Perm (Fin n)} (hτ : Sorts G τ)
    (hτ' : Sorts H τ') (π : Equiv.Perm (Fin n)) (c ε : ℝ)
    (h : ∀ p, G p ≤ H (π p) + c + ε) (i : Fin n) : G (τ i) ≤ H (τ' i) + c + ε := by
  obtain ⟨k, hk, hik⟩ := exists_le_le_perm ((τ'.trans π.symm).trans τ.symm) i
  have mono : ∀ {G : Fin n → ℝ} {τ : Equiv.Perm (Fin n)}, Sorts G τ →
      ∀ a b, a ≤ b → G (τ a) ≤ G (τ b) := by
    intro G τ hs a b hab
    rcases hab.eq_or_lt with h | h
    · rw [h]
    · exact hs a b h
  have h1 := mono hτ _ _ hik
  have h2 := mono hτ' _ _ hk
  have h3 := h (π.symm (τ' k))
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h1 h3
  linarith

/-- If `H`, after renaming the players, is within `ε` of `G - c`, then the same holds for the
sorted lists. -/
theorem sorted_close {G H : Fin n → ℝ} {τ τ' : Equiv.Perm (Fin n)} (hτ : Sorts G τ)
    (hτ' : Sorts H τ') (π : Equiv.Perm (Fin n)) (c ε : ℝ)
    (h : ∀ p, |G p - H (π p) - c| ≤ ε) (i : Fin n) : |G (τ i) - H (τ' i) - c| ≤ ε := by
  have h1 := sorted_close_aux hτ hτ' π c ε (fun p => by linarith [(abs_le.1 (h p)).2]) i
  have h2 := sorted_close_aux hτ' hτ π.symm (-c) ε (fun p => by
    have := (abs_le.1 (h (π.symm p))).1
    rw [Equiv.apply_symm_apply] at this
    linarith) i
  rw [abs_le]; constructor <;> linarith

/-- Two games. If inside each round the values differ by a constant of that round up to an error
`ε`, then after `r` rounds the gains differ, up to a renaming of the players, by a constant and an
error `r ε`. The two games may break ties differently. -/
theorem gain_close {v v' : ℕ → ℝ} {σ σ' : ℕ → Equiv.Perm (Fin n)} {R : ℕ}
    (hσ : BehindFirstAnyTies v σ R) (hσ' : BehindFirstAnyTies v' σ' R) (c : ℕ → ℝ) (ε : ℝ)
    (h : ∀ r < R, ∀ i < n, |v (n * r + i) - v' (n * r + i) - c r| ≤ ε) :
    ∀ r ≤ R, ∃ (π : Equiv.Perm (Fin n)) (C : ℝ),
      ∀ p, |gain v σ r p - gain v' σ' r (π p) - C| ≤ r * ε := by
  intro r
  induction r with
  | zero => intro _; exact ⟨1, 0, fun p => by simp [gain]⟩
  | succ r ih =>
    intro hr
    obtain ⟨π, C, hπ⟩ := ih (by omega)
    refine ⟨(σ r).symm.trans (σ' r), C + c r, fun p => ?_⟩
    obtain ⟨i, rfl⟩ := (σ r).surjective p
    have h1 := sorted_close (hσ r (by omega)) (hσ' r (by omega)) π C _ hπ i
    have h2 := h r (by omega) i i.2
    simp only [gain, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `D` depends continuously on the values: in the situation of `gain_close`, the final ranges
differ by at most `2 R ε`. For `ε = 0` they are equal; in particular `D` does not depend on how
ties are broken. -/
theorem D_close (hn : 0 < n) {v v' : ℕ → ℝ} {σ σ' : ℕ → Equiv.Perm (Fin n)} {R : ℕ}
    (hσ : BehindFirstAnyTies v σ R) (hσ' : BehindFirstAnyTies v' σ' R) (c : ℕ → ℝ) (ε : ℝ)
    (h : ∀ r < R, ∀ i < n, |v (n * r + i) - v' (n * r + i) - c r| ≤ ε) :
    |D v σ R - D v' σ' R| ≤ 2 * R * ε := by
  obtain ⟨π, C, hπ⟩ := gain_close hσ hσ' c ε h R le_rfl
  rw [abs_le]
  constructor
  · obtain ⟨p, q, hpq⟩ := exists_sub_eq_largestMinusSmallest hn (gain v' σ' R)
    have h1 := sub_le_largestMinusSmallest (gain v σ R) (π.symm p) (π.symm q)
    have h2 := abs_le.1 (hπ (π.symm p))
    have h3 := abs_le.1 (hπ (π.symm q))
    rw [Equiv.apply_symm_apply] at h2 h3
    unfold D
    linarith [h2.1, h3.2]
  · obtain ⟨p, q, hpq⟩ := exists_sub_eq_largestMinusSmallest hn (gain v σ R)
    have h1 := sub_le_largestMinusSmallest (gain v' σ' R) (π p) (π q)
    have h2 := abs_le.1 (hπ p)
    have h3 := abs_le.1 (hπ q)
    unfold D
    linarith [h2.2, h3.1]

/-- The orders of the game played by the paper's rule with the values `v`. -/
noncomputable def play (n : ℕ) (v : ℕ → ℝ) : ℕ → Equiv.Perm (Fin n) :=
  (exists_behindFirst n v).choose

theorem play_anyTies (n : ℕ) (v : ℕ → ℝ) (R : ℕ) : BehindFirstAnyTies v (play n v) R :=
  ((exists_behindFirst n v).choose_spec R).anyTies

/-! ### 5.2 Profiles given by their second derivative -/

/-- `tail h s = ∫_s^1 h`. This will be `-f'(s)`. -/
noncomputable def tail (h : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in s..1, h t

/-- `prof h x = 1 + ∫_x^1 ∫_s^1 h(t) dt ds`: the function `f` with `f(1) = 1`, `f'(1) = 0` and
`f'' = h`. -/
noncomputable def prof (h : ℝ → ℝ) (x : ℝ) : ℝ := 1 + ∫ s in x..1, tail h s

/-- The values `v_k = f(k/M)`: a profile with no singular part (`w = 0`). -/
noncomputable def sampled (f : ℝ → ℝ) (M k : ℕ) : ℝ := f ((k : ℝ) / M)

theorem hasDerivAt_tail {h : ℝ → ℝ} (hc : Continuous h) (s : ℝ) :
    HasDerivAt (tail h) (-h s) s :=
  intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem continuous_tail {h : ℝ → ℝ} (hc : Continuous h) : Continuous (tail h) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_tail hc s).continuousAt

theorem hasDerivAt_prof {h : ℝ → ℝ} (hc : Continuous h) (x : ℝ) :
    HasDerivAt (prof h) (-tail h x) x :=
  (intervalIntegral.integral_hasDerivAt_left ((continuous_tail hc).intervalIntegrable _ _)
    ((continuous_tail hc).stronglyMeasurableAtFilter _ _)
    (continuous_tail hc).continuousAt).const_add 1

theorem prof_sub {h : ℝ → ℝ} (hc : Continuous h) (x y : ℝ) :
    prof h x - prof h y = ∫ s in x..y, tail h s := by
  have := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_tail hc).intervalIntegrable (μ := MeasureTheory.volume) x y)
    ((continuous_tail hc).intervalIntegrable (μ := MeasureTheory.volume) y 1)
  unfold prof
  linarith

theorem tail_nonneg {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) {s : ℝ} (hs : s ≤ 1) : 0 ≤ tail h s :=
  intervalIntegral.integral_nonneg hs fun t _ => h0 t

theorem prof_antitone {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ t, 0 ≤ h t) {x y : ℝ}
    (hxy : x ≤ y) (hy : y ≤ 1) : prof h y ≤ prof h x := by
  have h1 := prof_sub hc x y
  have h2 : 0 ≤ ∫ s in x..y, tail h s :=
    intervalIntegral.integral_nonneg hxy fun s hs => tail_nonneg h0 (hs.2.trans hy)
  linarith

/-- On `[0,1]` the values of the profile move by at most the uniform distance of the second
derivatives. -/
theorem abs_prof_sub_le {h h' : ℝ → ℝ} (hc : Continuous h) (hc' : Continuous h') {ε : ℝ}
    (hε : ∀ t, |h t - h' t| ≤ ε) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |prof h x - prof h' x| ≤ ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have ht : ∀ s, 0 ≤ s → s ≤ 1 → |tail h s - tail h' s| ≤ ε := by
    intro s hs0 hs1
    unfold tail
    rw [← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := 1) (C := ε)
      (f := fun t => h t - h' t) (fun t _ => hε t)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have e : prof h x - prof h' x = ∫ s in x..1, (tail h s - tail h' s) := by
    rw [intervalIntegral.integral_sub ((continuous_tail hc).intervalIntegrable _ _)
      ((continuous_tail hc').intervalIntegrable _ _)]
    unfold prof; ring
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := 1) (C := ε)
    (f := fun s => tail h s - tail h' s) (fun s hs => by
      rw [Set.uIoc_of_le hx1] at hs
      exact ht s (by linarith [hs.1]) hs.2)
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  rw [abs_of_nonneg (by linarith)]
  nlinarith

/-- The values of a profile do not increase inside a round. -/
theorem nonincreasing_sampled {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ t, 0 ≤ h t) (R : ℕ) :
    ∀ r < R, NonincreasingInRound n (sampled (prof h) (n * R)) r := by
  intro r hr i hi
  have h1 : n * r + n ≤ n * R := by
    calc n * r + n = n * (r + 1) := by ring
      _ ≤ n * R := Nat.mul_le_mul_left n hr
  have hM : (0 : ℝ) < ((n * R : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n * R)
  apply prof_antitone hc h0
  · apply div_le_div_of_nonneg_right _ hM.le
    push_cast; linarith
  · rw [div_le_one hM]
    exact_mod_cast (by omega : n * r + i + 1 ≤ n * R)

/-! ### 5.3 The game as a function of the second derivative -/

open scoped BoundedContinuousFunction ContDiff

/-- The values given by the second derivative `h`, for `M` items. -/
noncomputable def vals (h : ℝ → ℝ) (M : ℕ) : ℕ → ℝ := sampled (prof h) M

/-- The final range `D_R` of the game with `n*R` items for the second derivative `h`. -/
noncomputable def finalD (n R : ℕ) (h : ℝ → ℝ) : ℝ := D (vals h (n * R)) (play n (vals h (n * R))) R

/-- The last spread `v_{M-n} - v_{M-1}`, `M = n*R`, for the second derivative `h`. -/
noncomputable def lastSpread (n R : ℕ) (h : ℝ → ℝ) : ℝ :=
  vals h (n * R) (n * R - n) - vals h (n * R) (n * R - 1)

theorem abs_vals_sub_le {h h' : ℝ →ᵇ ℝ} {M k : ℕ} (hk : k ≤ M) :
    |vals h M k - vals h' M k| ≤ dist h h' := by
  apply abs_prof_sub_le h.continuous h'.continuous
  · intro t
    have := BoundedContinuousFunction.dist_coe_le_dist (f := h) (g := h') t
    rwa [Real.dist_eq] at this
  · positivity
  · rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    · rw [div_le_one (by exact_mod_cast hM)]; exact_mod_cast hk

theorem continuous_finalD (hn : 0 < n) (R : ℕ) : Continuous fun h : ℝ →ᵇ ℝ => finalD n R h := by
  apply LipschitzWith.continuous (K := 2 * R)
  apply LipschitzWith.of_dist_le_mul
  intro h h'
  rw [Real.dist_eq]
  push_cast
  apply D_close hn (play_anyTies _ _ _) (play_anyTies _ _ _) (fun _ => 0)
  intro r hr i hi
  rw [sub_zero]
  apply abs_vals_sub_le
  calc n * r + i ≤ n * (r + 1) := by rw [Nat.mul_add]; omega
    _ ≤ n * R := Nat.mul_le_mul_left n hr

theorem continuous_lastSpread (R : ℕ) : Continuous fun h : ℝ →ᵇ ℝ => lastSpread n R h := by
  have key : ∀ k ≤ n * R, Continuous fun h : ℝ →ᵇ ℝ => vals h (n * R) k := by
    intro k hk
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro h h'
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_vals_sub_le hk
  exact (key _ (Nat.sub_le _ _)).sub (key _ (Nat.sub_le _ _))

/-! ### 5.4 The two cases -/

/-- A smooth bump: `C^∞`, not negative, positive exactly on `(-w, 0)`. Mathlib's
`expNegInvGlue x` is `exp(-1/x)` for `x > 0` and 0 for `x ≤ 0`. -/
noncomputable def bump (w u : ℝ) : ℝ := expNegInvGlue (u + w) * expNegInvGlue (-u)

theorem contDiff_bump (w : ℝ) : ContDiff ℝ ∞ (bump w) :=
  (expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (expNegInvGlue.contDiff.comp contDiff_neg)

theorem bump_nonneg (w u : ℝ) : 0 ≤ bump w u :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem bump_pos {w u : ℝ} (h1 : -w < u) (h2 : u < 0) : 0 < bump w u :=
  mul_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by linarith))

theorem bump_zero_right {w u : ℝ} (h : 0 ≤ u) : bump w u = 0 := by
  rw [bump, expNegInvGlue.zero_of_nonpos (x := -u) (by linarith), mul_zero]

theorem bump_zero_left {w u : ℝ} (h : u ≤ -w) : bump w u = 0 := by
  rw [bump, expNegInvGlue.zero_of_nonpos (x := u + w) (by linarith), zero_mul]

/-- The integral of the bump. -/
noncomputable def bumpMass (w : ℝ) : ℝ := ∫ u in (-w)..0, bump w u

theorem bumpMass_pos {w : ℝ} (hw : 0 < w) : 0 < bumpMass w :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((contDiff_bump w).continuous.intervalIntegrable _ _)
    (fun _ hu => bump_pos hu.1 hu.2) (by linarith)

/-- `h` plus a bump of width `w` and height factor `m` that ends at `b`. -/
noncomputable def addBump (h : ℝ → ℝ) (w m b : ℝ) (t : ℝ) : ℝ := h t + m * bump w (t - b)

theorem continuous_addBump {h : ℝ → ℝ} (hc : Continuous h) (w m b : ℝ) :
    Continuous (addBump h w m b) :=
  hc.add (continuous_const.mul
    ((contDiff_bump w).continuous.comp (continuous_id.sub continuous_const)))

/-- The tail of `h + bump`, to the left of the bump: it does not depend on the place `b`. -/
theorem tail_addBump_left {h : ℝ → ℝ} (hc : Continuous h) {w m b s : ℝ} (hb : b ≤ 1)
    (hs : s ≤ b - w) : tail (addBump h w m b) s = tail h s + m * bumpMass w := by
  have hcb : Continuous fun t => bump w (t - b) :=
    (contDiff_bump w).continuous.comp (continuous_id.sub continuous_const)
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun t => bump w (t - b)) MeasureTheory.volume x y :=
    fun x y => hcb.intervalIntegrable x y
  unfold tail addBump
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) ((hi _ _).const_mul m),
    intervalIntegral.integral_const_mul]
  congr 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi s (b - w)) (hi (b - w) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (b - w) b) (hi b 1)]
  have z1 : ∫ t in s..(b - w), bump w (t - b) = 0 := by
    apply intervalIntegral.integral_zero_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hs] at ht
    exact bump_zero_left (by linarith [ht.2])
  have z2 : ∫ t in b..1, bump w (t - b) = 0 := by
    apply intervalIntegral.integral_zero_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hb] at ht
    exact bump_zero_right (by linarith [ht.1])
  have z3 : ∫ t in (b - w)..b, bump w (t - b) = bumpMass w := by
    rw [intervalIntegral.integral_comp_sub_right (fun u => bump w u) b]
    unfold bumpMass
    congr 1 <;> ring
  rw [z1, z2, z3]; ring

/-- If `h` vanishes on `[b,1]`, the profile is constant (equal to 1) on `[b,1]`. -/
theorem prof_eq_one {h : ℝ → ℝ} {b x : ℝ} (hz : ∀ t, b ≤ t → t ≤ 1 → h t = 0) (hx : b ≤ x)
    (hx1 : x ≤ 1) : prof h x = 1 := by
  have ht : ∀ s, b ≤ s → s ≤ 1 → tail h s = 0 := by
    intro s hs hs1
    apply intervalIntegral.integral_zero_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hs1] at ht
    exact hz t (by linarith [ht.1]) ht.2
  unfold prof
  rw [intervalIntegral.integral_zero_ae, add_zero]
  refine Filter.Eventually.of_forall fun s hs => ?_
  rw [Set.uIoc_of_le hx1] at hs
  exact ht s (by linarith [hs.1]) hs.2

/-- **The two cases.** Let `h ≥ 0` vanish on `[1 - 2/R, 1]`, `R ≥ 2`. Add to `h` a bump of width
`1/M`, `M = n*R`, that ends either at `1 - 2/R` or at `1 - 1/R`. The two games agree up to round
`R-2`. In one of them `D_R > 0` although all values of the last round are equal. -/
theorem two_cases (hn : 2 ≤ n) {R : ℕ} (hR : 2 ≤ R) {h : ℝ → ℝ} (hc : Continuous h)
    (h0 : ∀ t, 0 ≤ h t) (hz : ∀ t, 1 - 2 / (R : ℝ) ≤ t → t ≤ 1 → h t = 0) {m : ℝ} (hm : 0 < m) :
    ∃ b : ℝ, (b = 1 - 2 / (R : ℝ) ∨ b = 1 - 1 / (R : ℝ)) ∧
      lastSpread n R (addBump h (1 / ((n : ℝ) * R)) m b) = 0 ∧
      0 < finalD n R (addBump h (1 / ((n : ℝ) * R)) m b) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hM : (0 : ℝ) < n * R := mul_pos hn0 hR0
  set w : ℝ := 1 / ((n : ℝ) * R) with hw
  have hw0 : 0 < w := by positivity
  have hRinv : 0 < 1 / (R : ℝ) := by positivity
  -- the place of the item `i` of round `r`
  have place : ∀ r i : ℕ, ((n * r + i : ℕ) : ℝ) / ((n * R : ℕ) : ℝ) = r / R + i * w := by
    intro r i; rw [hw]; push_cast; field_simp
  have hnw : (n : ℝ) * w = 1 / R := by rw [hw]; field_simp
  have cR2 : ((R - 2 : ℕ) : ℝ) / R = 1 - 2 / R := by
    rw [Nat.cast_sub hR]; push_cast; field_simp
  have cR1 : ((R - 1 : ℕ) : ℝ) / R = 1 - 1 / R := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  have two : 2 / (R : ℝ) = 1 / R + 1 / R := by ring
  let H : ℝ → ℝ → ℝ := fun b => addBump h w m b
  have Hc : ∀ b, Continuous (H b) := fun b => continuous_addBump hc w m b
  have H0 : ∀ b t, 0 ≤ H b t := fun b t =>
    add_nonneg (h0 t) (mul_nonneg hm.le (bump_nonneg _ _))
  let b2 : ℝ := 1 - 2 / R
  let b1 : ℝ := 1 - 1 / R
  have hb21 : b2 ≤ b1 := by simp only [b1, b2]; linarith
  -- behind the bump the profile is constant
  have flat : ∀ b, b2 ≤ b → ∀ x, b ≤ x → x ≤ 1 → prof (H b) x = 1 := by
    intro b hb x hx hx1
    refine prof_eq_one (b := b) (fun t ht ht1 => ?_) hx hx1
    simp only [H, addBump]
    rw [hz t (hb.trans ht) ht1, bump_zero_right (by linarith), mul_zero, add_zero]
  have item_le_one : ∀ r < R, ∀ i < n, (r : ℝ) / R + i * w ≤ 1 := by
    intro r hr i hi
    have h1 : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    have h2 : (i : ℝ) ≤ n := by exact_mod_cast hi.le
    have h3 : (i : ℝ) * w ≤ 1 / R := by rw [← hnw]; exact mul_le_mul_of_nonneg_right h2 hw0.le
    have h4 : (r : ℝ) / R + 1 / R ≤ 1 := by rw [← add_div]; exact (div_le_one hR0).2 h1
    linarith
  -- the spread of a round behind the bump is zero
  have flatδ : ∀ b, b2 ≤ b → ∀ r < R, b ≤ r / R → δ n (vals (H b) (n * R)) r = 0 := by
    intro b hb r hr hbr
    have e1 := flat b hb (r / R + ((0 : ℕ) : ℝ) * w) (by push_cast; linarith)
      (item_le_one r hr 0 (by omega))
    have e2 := flat b hb (r / R + ((n - 1 : ℕ) : ℝ) * w)
      (hbr.trans (le_add_of_nonneg_right (by positivity))) (item_le_one r hr (n - 1) (by omega))
    rw [← place] at e1 e2
    simp only [δ, vals, sampled]
    rw [Nat.add_zero] at e1
    rw [e1, e2, sub_self]
  have last_eq : ∀ b, lastSpread n R (H b) = δ n (vals (H b) (n * R)) (R - 1) := by
    intro b
    have e1 : n * R - n = n * (R - 1) := by rw [Nat.mul_sub, Nat.mul_one]
    have e2 : n * R - 1 = n * (R - 1) + (n - 1) := by
      have : n * R = n * (R - 1) + n := by rw [← Nat.mul_succ]; congr 1; omega
      omega
    simp only [lastSpread, δ]
    rw [e1, e2]
  have lastflat : ∀ b, b2 ≤ b → b ≤ b1 → lastSpread n R (H b) = 0 := by
    intro b hb hb'
    rw [last_eq]
    exact flatδ b hb (R - 1) (by omega) (by rw [cR1]; exact hb')
  -- the two games agree up to round `R - 2`
  have same : D (vals (H b1) (n * R)) (play n (vals (H b1) (n * R))) (R - 2)
      = D (vals (H b2) (n * R)) (play n (vals (H b2) (n * R))) (R - 2) := by
    have key := D_close (n := n) (by omega) (play_anyTies n (vals (H b1) (n * R)) (R - 2))
      (play_anyTies n (vals (H b2) (n * R)) (R - 2))
      (fun _ => prof (H b1) (b2 - w) - prof (H b2) (b2 - w)) 0 ?_
    · rw [mul_zero] at key
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm key (abs_nonneg _)))
    · intro r hr i hi
      simp only [vals, sampled]
      rw [place]
      set x : ℝ := r / R + i * w with hx
      have hxb : x ≤ b2 - w := by
        have h1 : (r : ℝ) + 1 ≤ ((R - 2 : ℕ) : ℝ) := by exact_mod_cast hr
        have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
        have h3 : ((i : ℝ) + 1) * w ≤ 1 / R := by
          rw [← hnw]; exact mul_le_mul_of_nonneg_right h2 hw0.le
        have h4 : (r : ℝ) / R + 1 / R ≤ 1 - 2 / R := by
          rw [← add_div, ← cR2]; exact div_le_div_of_nonneg_right h1 hR0.le
        simp only [b2]
        linarith
      have e1 := prof_sub (Hc b1) x (b2 - w)
      have e2 := prof_sub (Hc b2) x (b2 - w)
      have e3 : ∫ s in x..(b2 - w), tail (H b1) s = ∫ s in x..(b2 - w), tail (H b2) s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hxb] at hs
        have t1 : tail (H b1) s = tail h s + m * bumpMass w :=
          tail_addBump_left hc (by simp only [b1]; linarith) (by linarith [hs.2])
        have t2 : tail (H b2) s = tail h s + m * bumpMass w :=
          tail_addBump_left hc (by simp only [b2]; linarith) hs.2
        simp only [t1, t2]
      have e4 : prof (H b1) x - prof (H b2) x
          - (prof (H b1) (b2 - w) - prof (H b2) (b2 - w)) = 0 := by linarith
      rw [e4, abs_zero]
  have mono : ∀ b, ∀ r < R, NonincreasingInRound n (vals (H b) (n * R)) r :=
    fun b => nonincreasing_sampled (Hc b) (H0 b) R
  -- a round with spread 0 does not lower `D`
  have keep : ∀ b, b2 ≤ b → ∀ r < R, b ≤ r / R →
      D (vals (H b) (n * R)) (play n (vals (H b) (n * R))) r
        ≤ D (vals (H b) (n * R)) (play n (vals (H b) (n * R))) (r + 1) := by
    intro b hb r hr hbr
    have h1 := (lemma1 hn (vals (H b) (n * R)) (play n (vals (H b) (n * R))) r
      (play_anyTies n _ R r hr) (mono b r hr)).1
    rw [flatδ b hb r hr hbr, sub_zero] at h1
    exact (le_abs_self _).trans h1
  have s1 : R - 2 + 1 = R - 1 := by omega
  have s2 : R - 1 + 1 = R := by omega
  rcases lt_or_ge 0 (D (vals (H b2) (n * R)) (play n (vals (H b2) (n * R))) (R - 2)) with hX | hX
  · -- first case: already unequal before the last two rounds, which are flat
    refine ⟨b2, Or.inl rfl, lastflat b2 le_rfl hb21, ?_⟩
    have k1 := keep b2 le_rfl (R - 2) (by omega) (by rw [cR2])
    have k2 := keep b2 le_rfl (R - 1) (by omega) (by rw [cR1]; exact hb21)
    rw [s1] at k1
    rw [s2] at k2
    exact hX.trans_le (k1.trans k2)
  · -- second case: all equal before round `R - 2`, which is not flat
    refine ⟨b1, Or.inr rfl, lastflat b1 hb21 le_rfl, ?_⟩
    have k2 := keep b1 hb21 (R - 1) (by omega) (by rw [cR1])
    rw [s2] at k2
    refine lt_of_lt_of_le ?_ k2
    have h1 := (lemma1 hn (vals (H b1) (n * R)) (play n (vals (H b1) (n * R))) (R - 2)
      (play_anyTies n _ R (R - 2) (by omega)) (mono b1 (R - 2) (by omega))).1
    rw [s1, same] at h1
    have h2 : 0 < δ n (vals (H b1) (n * R)) (R - 2) := by
      have e1 := place (R - 2) 0
      have e2 := place (R - 2) (n - 1)
      have hcn : ((n - 1 : ℕ) : ℝ) * w = 1 / R - w := by
        rw [Nat.cast_sub (by omega), sub_mul, hnw]; norm_num
      rw [cR2, Nat.add_zero, Nat.cast_zero, zero_mul, add_zero] at e1
      rw [cR2, hcn] at e2
      simp only [δ, vals, sampled]
      rw [e1, e2, prof_sub (Hc b1)]
      have hwR : w < 1 / R := by rw [← hnw]; nlinarith
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
        ((continuous_tail (Hc b1)).intervalIntegrable _ _)
      · intro s hs
        have t1 : tail (H b1) s = tail h s + m * bumpMass w :=
          tail_addBump_left hc (by simp only [b1]; linarith)
            (by simp only [b1]; linarith [hs.2])
        rw [t1]
        exact add_pos_of_nonneg_of_pos (tail_nonneg h0 (by linarith [hs.2]))
          (mul_pos hm (bumpMass_pos hw0))
      · linarith
    linarith [(abs_le.1 h1).1]

/-! ### 5.5 A series of smooth bumps, and Baire's theorem

The second derivative is looked for as a series `h = ∑ a_q ψ_q` with coefficients `a_q` in `[0,1]`.
The `ψ_q` are the bumps of the two cases, for all `n`, `R` and both places, and for each `R` a wide
bump that is positive on `[0, 1 - 1/R)`, scaled so that every such series is `C^∞`. The space of coefficients is a product of intervals, so it is compact,
and Baire's theorem holds in it. -/

/-- The names of the bumps. `(n', r, some i)` is a narrow bump of the two cases, for `n = n' + 2`
players and `R = r + 2` rounds, at the place `1 - 1/R` (`i = true`) or `1 - 2/R` (`i = false`).
`(n', r, none)` is a wide bump, positive on all of `[0, 1 - 1/R)`; it makes `f''` positive. -/
abbrev BumpIndex : Type := ℕ × ℕ × Option Bool

/-- The width of the bump `q`: `1/(n R)` for a narrow bump, 2 for a wide one. -/
noncomputable def width (q : BumpIndex) : ℝ :=
  if q.2.2 = none then 2 else 1 / (((q.1 + 2 : ℕ) : ℝ) * ((q.2.1 + 2 : ℕ) : ℝ))

/-- The point where the bump `q` ends: `1 - 2/R` or `1 - 1/R`. -/
noncomputable def place (q : BumpIndex) : ℝ :=
  1 - (if q.2.2 = some false then 2 else 1) / ((q.2.1 + 2 : ℕ) : ℝ)

theorem width_pos (q : BumpIndex) : 0 < width q := by
  unfold width; split_ifs <;> positivity

/-- The bump `q` before scaling. -/
noncomputable def rawBump (q : BumpIndex) (t : ℝ) : ℝ := bump (width q) (t - place q)

theorem contDiff_rawBump (q : BumpIndex) : ContDiff ℝ ∞ (rawBump q) :=
  (contDiff_bump _).comp (contDiff_id.sub contDiff_const)

theorem hasCompactSupport_rawBump (q : BumpIndex) : HasCompactSupport (rawBump q) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := place q - width q) (b := place q))
  intro t ht
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht | ht
  · exact bump_zero_left (by linarith)
  · exact bump_zero_right (by linarith)

/-- Every bump can be scaled so that its derivatives up to the order `code q` are at most
`2^(-code q)`, where `code q` is the number of `q` in a fixed enumeration of the names. -/
theorem exists_scale (q : BumpIndex) : ∃ c : ℝ, 0 < c ∧ ∀ k ≤ Encodable.encode q, ∀ t,
    ‖iteratedFDeriv ℝ k (fun t => c * rawBump q t) t‖ ≤ (1 / 2 : ℝ) ^ Encodable.encode q := by
  have hb : ∀ k : ℕ, ∃ C, ∀ t, ‖iteratedFDeriv ℝ k (rawBump q) t‖ ≤ C := fun k =>
    ((contDiff_rawBump q).continuous_iteratedFDeriv (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support ((hasCompactSupport_rawBump q).iteratedFDeriv k)
  choose C hC using hb
  have C0 : ∀ k, 0 ≤ C k := fun k => (norm_nonneg _).trans (hC k 0)
  set N := Encodable.encode q
  let S : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), C k
  have hS : 0 < S := by
    have : 0 ≤ ∑ k ∈ Finset.range (N + 1), C k := Finset.sum_nonneg fun k _ => C0 k
    simp only [S]; linarith
  have hp : (0 : ℝ) < (1 / 2) ^ N := by positivity
  refine ⟨(1 / 2) ^ N / S, div_pos hp hS, fun k hk t => ?_⟩
  have e : iteratedFDeriv ℝ k (fun t => (1 / 2) ^ N / S * rawBump q t) t
      = ((1 / 2) ^ N / S) • iteratedFDeriv ℝ k (rawBump q) t :=
    iteratedFDeriv_const_smul_apply (a := (1 / 2 : ℝ) ^ N / S) (f := rawBump q)
      (((contDiff_rawBump q).of_le (by exact_mod_cast le_top)).contDiffAt)
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hp hS)]
  have h1 : ‖iteratedFDeriv ℝ k (rawBump q) t‖ ≤ S := by
    have h2 : C k ≤ ∑ k ∈ Finset.range (N + 1), C k :=
      Finset.single_le_sum (f := C) (fun k _ => C0 k) (Finset.mem_range.2 (by omega))
    have := hC k t
    simp only [S]; linarith
  calc (1 / 2 : ℝ) ^ N / S * ‖iteratedFDeriv ℝ k (rawBump q) t‖
      ≤ (1 / 2) ^ N / S * S := mul_le_mul_of_nonneg_left h1 (div_pos hp hS).le
    _ = (1 / 2) ^ N := div_mul_cancel₀ _ hS.ne'

/-- The scaling factor of the bump `q`. -/
noncomputable def scale (q : BumpIndex) : ℝ := (exists_scale q).choose

theorem scale_pos (q : BumpIndex) : 0 < scale q := (exists_scale q).choose_spec.1

/-- The scaled bump `ψ_q`. -/
noncomputable def ψ (q : BumpIndex) (t : ℝ) : ℝ := scale q * rawBump q t

theorem ψ_deriv_le (q : BumpIndex) {k : ℕ} (hk : k ≤ Encodable.encode q) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (ψ q) t‖ ≤ (1 / 2 : ℝ) ^ Encodable.encode q :=
  (exists_scale q).choose_spec.2 k hk t

theorem contDiff_ψ (q : BumpIndex) : ContDiff ℝ ∞ (ψ q) :=
  contDiff_const.mul (contDiff_rawBump q)

theorem ψ_nonneg (q : BumpIndex) (t : ℝ) : 0 ≤ ψ q t :=
  mul_nonneg (scale_pos q).le (bump_nonneg _ _)

theorem norm_ψ_le (q : BumpIndex) (t : ℝ) : ‖ψ q t‖ ≤ (1 / 2 : ℝ) ^ Encodable.encode q := by
  have := ψ_deriv_le q (Nat.zero_le _) t
  rwa [norm_iteratedFDeriv_zero] at this

theorem ψ_eq_zero {q : BumpIndex} {t : ℝ} (h : place q ≤ t) : ψ q t = 0 := by
  rw [ψ, rawBump, bump_zero_right (by linarith), mul_zero]

/-- `ψ_q` as a bounded continuous function. -/
noncomputable def ψb (q : BumpIndex) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (ψ q) (contDiff_ψ q).continuous
    ((1 / 2 : ℝ) ^ Encodable.encode q) (norm_ψ_le q)

theorem norm_term_le (a : BumpIndex → unitInterval) (q : BumpIndex) :
    ‖(a q : ℝ) • ψb q‖ ≤ (1 / 2 : ℝ) ^ Encodable.encode q := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (a q).2.1]
  have h1 : ‖ψb q‖ ≤ (1 / 2 : ℝ) ^ Encodable.encode q :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
  calc (a q : ℝ) * ‖ψb q‖ ≤ 1 * ‖ψb q‖ := mul_le_mul_of_nonneg_right (a q).2.2 (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h1

/-- The second derivative with the coefficients `a`: `∑ a_q ψ_q`. -/
noncomputable def series (a : BumpIndex → unitInterval) : ℝ →ᵇ ℝ := ∑' q, (a q : ℝ) • ψb q

theorem summable_terms (a : BumpIndex → unitInterval) : Summable fun q => (a q : ℝ) • ψb q :=
  Summable.of_norm_bounded summable_geometric_two_encode (norm_term_le a)

theorem hasSum_series (a : BumpIndex → unitInterval) (t : ℝ) :
    HasSum (fun q => (a q : ℝ) * ψ q t) (series a t) :=
  (summable_terms a).hasSum.mapL (BoundedContinuousFunction.evalCLM ℝ t)

theorem continuous_series : Continuous series := by
  refine continuous_tsum (fun q => ?_) summable_geometric_two_encode fun q a => norm_term_le a q
  exact (continuous_subtype_val.comp (continuous_apply q)).smul continuous_const

theorem series_nonneg (a : BumpIndex → unitInterval) (t : ℝ) : 0 ≤ series a t :=
  (hasSum_series a t).nonneg fun q => mul_nonneg (a q).2.1 (ψ_nonneg q t)

theorem contDiff_series (a : BumpIndex → unitInterval) : ContDiff ℝ ∞ (series a) := by
  have e : (series a : ℝ → ℝ) = fun t => ∑' q, (a q : ℝ) * ψ q t :=
    funext fun t => (hasSum_series a t).tsum_eq.symm
  rw [e]
  refine contDiff_tsum_of_eventually (v := fun _ q => (1 / 2 : ℝ) ^ Encodable.encode q)
    (fun q => contDiff_const.mul (contDiff_ψ q)) (fun _ _ => summable_geometric_two_encode)
    fun k _ => ?_
  have hfin : Set.Finite {q : BumpIndex | Encodable.encode q < k} :=
    (Set.finite_Iio k).preimage Encodable.encode_injective.injOn
  refine Filter.eventually_cofinite.2 (hfin.subset fun q hq => ?_)
  by_contra hcon
  refine hq fun t => ?_
  have hk : k ≤ Encodable.encode q := by simpa using hcon
  have e : iteratedFDeriv ℝ k (fun t => (a q : ℝ) * ψ q t) t
      = (a q : ℝ) • iteratedFDeriv ℝ k (ψ q) t :=
    iteratedFDeriv_const_smul_apply (a := (a q : ℝ)) (f := ψ q)
      (((contDiff_ψ q).of_le (by exact_mod_cast le_top)).contDiffAt)
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (a q).2.1]
  calc (a q : ℝ) * ‖iteratedFDeriv ℝ k (ψ q) t‖ ≤ 1 * ‖iteratedFDeriv ℝ k (ψ q) t‖ :=
        mul_le_mul_of_nonneg_right (a q).2.2 (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact ψ_deriv_le q hk t

/-- Density. Fix finitely many coefficients (the places in `F`, with the values `a`). The other
coefficients can be chosen so that at some `R ≥ N` the last round has spread 0 and `D_R > 0`. -/
theorem exists_coefficients (n' N : ℕ) (F : Finset BumpIndex) (a : BumpIndex → unitInterval) :
    ∃ a' : BumpIndex → unitInterval, (∀ q ∈ F, a' q = a q) ∧
      ∃ R ≥ N, lastSpread (n' + 2) R (series a') = 0 ∧ 0 < finalD (n' + 2) R (series a') := by
  classical
  -- all other coefficients 0: the series is a finite sum, and it vanishes near 1
  let a₀ : BumpIndex → unitInterval := fun q => if q ∈ F then a q else 0
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ q ∈ F, q.2.1 ≤ m :=
    ⟨F.sup fun q => q.2.1, fun q hq => Finset.le_sup (f := fun q : BumpIndex => q.2.1) hq⟩
  let r : ℕ := max N (2 * (m + 2))
  have hrN : N ≤ r := le_max_left _ _
  have hrm : 2 * (m + 2) ≤ r := le_max_right _ _
  have hz : ∀ t, 1 - 2 / ((r + 2 : ℕ) : ℝ) ≤ t → t ≤ 1 → series a₀ t = 0 := by
    intro t ht _
    refine (hasSum_series a₀ t).unique ?_
    have : (fun q => (a₀ q : ℝ) * ψ q t) = fun _ => 0 := by
      funext q
      by_cases hq : q ∈ F
      · have h1 : place q ≤ t := by
          refine le_trans ?_ ht
          unfold place
          have h2 : (((q.2.1 + 2 : ℕ)) : ℝ) * 2 ≤ ((r + 2 : ℕ) : ℝ) := by
            have := hm q hq
            exact_mod_cast (by omega : (q.2.1 + 2) * 2 ≤ r + 2)
          have h3 : (0 : ℝ) < ((q.2.1 + 2 : ℕ) : ℝ) := by positivity
          have h4 : 2 / ((r + 2 : ℕ) : ℝ) ≤ 1 / ((q.2.1 + 2 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) h3]; linarith
          have h5 : 1 / ((q.2.1 + 2 : ℕ) : ℝ)
              ≤ (if q.2.2 = some false then 2 else 1) / ((q.2.1 + 2 : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ h3.le
            split_ifs <;> norm_num
          linarith
        rw [ψ_eq_zero h1, mul_zero]
      · simp [a₀, hq]
    rw [this]; exact hasSum_zero
  -- the two bumps, with the same height
  let q : Bool → BumpIndex := fun i => (n', r, some i)
  have hqF : ∀ i, q i ∉ F := fun i hi => by
    have := hm _ hi
    simp only [q] at this
    omega
  let μ : ℝ := min (scale (q true)) (scale (q false))
  have hμ : 0 < μ := lt_min (scale_pos _) (scale_pos _)
  have hμle : ∀ i, μ ≤ scale (q i) := by
    intro i; cases i
    · exact min_le_right _ _
    · exact min_le_left _ _
  obtain ⟨b, hb, hlast, hD⟩ := two_cases (n := n' + 2) (R := r + 2) (by omega) (by omega)
    (series a₀).continuous (series_nonneg a₀) hz hμ
  obtain ⟨i, hi⟩ : ∃ i : Bool, b = place (q i) := by
    rcases hb with hb | hb
    · exact ⟨false, by rw [hb]; simp [place, q]⟩
    · exact ⟨true, by rw [hb]; simp [place, q]⟩
  let κ : unitInterval := ⟨μ / scale (q i), (div_pos hμ (scale_pos _)).le,
    (div_le_one (scale_pos _)).2 (hμle i)⟩
  let a' : BumpIndex → unitInterval := Function.update a₀ (q i) κ
  have hser : (series a' : ℝ → ℝ)
      = addBump (series a₀) (1 / (((n' + 2 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) μ b := by
    funext t
    refine (hasSum_series a' t).unique ?_
    have h1 := (hasSum_series a₀ t).add (hasSum_ite_eq (q i) (μ * rawBump (q i) t))
    have h2 : addBump (series a₀) (1 / (((n' + 2 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) μ b t
        = series a₀ t + μ * rawBump (q i) t := by
      have hw : width (q i) = 1 / (((n' + 2 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) := by
        simp [width, q]
      rw [addBump, hi, rawBump, hw]
    rw [h2]
    convert h1 using 1
    funext p
    by_cases hp : p = q i
    · subst hp
      have e0 : a₀ (q i) = 0 := by simp [a₀, hqF i]
      have hs := (scale_pos (q i)).ne'
      simp only [a', Function.update_self, e0, if_true, κ, ψ]
      rw [Set.Icc.coe_zero, zero_mul, zero_add]
      field_simp
    · simp [a', hp]
  refine ⟨a', fun p hp => ?_, r + 2, by omega, ?_, ?_⟩
  · have : p ≠ q i := fun h => hqF i (h ▸ hp)
    simp [a', Function.update_of_ne this, a₀, hp]
  · rw [hser]; exact hlast
  · rw [hser]; exact hD

/-- A set of coefficient sequences is dense if any finitely many coefficients can be completed to
an element of the set. -/
theorem dense_of_finite {U : Set (BumpIndex → unitInterval)}
    (h : ∀ (F : Finset BumpIndex) (a : BumpIndex → unitInterval),
      ∃ a' ∈ U, ∀ q ∈ F, a' q = a q) : Dense U := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨a, ha⟩
  obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.1 hO a ha
  obtain ⟨a', ha', heq⟩ := h F a
  exact ⟨a', hsub fun q hq => by rw [heq q hq]; exact (hu q hq).2, ha'⟩

/-- There is one smooth second derivative `h ≥ 0` that is positive on `[0,1)` and violates the law
for all `n ≥ 2`, all constants and arbitrarily large `R`. -/
theorem exists_secondDerivative :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 ≤ h t) ∧ (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < h t) ∧
      ∀ n, 2 ≤ n → ∀ c : ℕ, ∃ R ≥ c, (c : ℝ) * lastSpread n R h < finalD n R h := by
  classical
  let U : ℕ × ℕ → Set (BumpIndex → unitInterval) := fun p =>
    {a | ∃ R ≥ p.2, (p.2 : ℝ) * lastSpread (p.1 + 2) R (series a) < finalD (p.1 + 2) R (series a)}
  let V : ℕ → Set (BumpIndex → unitInterval) := fun j => {a | ∃ r ≥ j, 0 < a (0, r, none)}
  have Uo : ∀ p, IsOpen (U p) := by
    intro p
    have : U p = ⋃ R, ⋃ (_ : R ≥ p.2), {a : BumpIndex → unitInterval |
        (p.2 : ℝ) * lastSpread (p.1 + 2) R (series a) < finalD (p.1 + 2) R (series a)} := by
      ext a; simp [U]
    rw [this]
    refine isOpen_iUnion fun R => isOpen_iUnion fun _ => isOpen_lt ?_ ?_
    · exact continuous_const.mul ((continuous_lastSpread R).comp continuous_series)
    · exact (continuous_finalD (by omega) R).comp continuous_series
  have Vo : ∀ j, IsOpen (V j) := by
    intro j
    have : V j = ⋃ r, ⋃ (_ : r ≥ j), {a : BumpIndex → unitInterval | 0 < a (0, r, none)} := by
      ext a; simp [V]
    rw [this]
    exact isOpen_iUnion fun r => isOpen_iUnion fun _ =>
      isOpen_lt continuous_const (continuous_apply _)
  have Ud : ∀ p, Dense (U p) := by
    refine fun p => dense_of_finite fun F a => ?_
    obtain ⟨a', ha', R, hR, h1, h2⟩ := exists_coefficients p.1 p.2 F a
    exact ⟨a', ⟨R, hR, by rw [h1, mul_zero]; exact h2⟩, ha'⟩
  have Vd : ∀ j, Dense (V j) := by
    refine fun j => dense_of_finite fun F a => ?_
    let r : ℕ := j + F.sup (fun q => q.2.1) + 1
    have hr : ((0, r, none) : BumpIndex) ∉ F := fun h => by
      have := Finset.le_sup (f := fun q : BumpIndex => q.2.1) h
      simp only [r] at this
      omega
    refine ⟨Function.update a (0, r, none) 1, ⟨r, by omega, by simp⟩, fun q hq => ?_⟩
    have hne : q ≠ (0, r, none) := by rintro rfl; exact hr hq
    exact Function.update_of_ne hne _ _
  obtain ⟨a, ha⟩ := (dense_iInter_of_isOpen (f := fun q : (ℕ × ℕ) ⊕ ℕ => Sum.elim U V q)
    (by rintro (p | j); exacts [Uo p, Vo j]) (by rintro (p | j); exacts [Ud p, Vd j])).nonempty
  rw [Set.mem_iInter] at ha
  refine ⟨series a, contDiff_series a, series_nonneg a, fun t ht => ?_, fun n hn c => ?_⟩
  · -- a wide bump with positive coefficient that is positive at `t`
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / (1 - t))
    obtain ⟨r, hr, hpos⟩ := ha (Sum.inr j)
    let q : BumpIndex := (0, r, none)
    have hR : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
    have hw : width q = 2 := by simp [width, q]
    have hp : place q = 1 - 1 / ((r + 2 : ℕ) : ℝ) := by simp [place, q]
    have hsmall : 1 / ((r + 2 : ℕ) : ℝ) < 1 - t := by
      have h1 : 1 / (1 - t) < ((r + 2 : ℕ) : ℝ) :=
        hj.trans_le (by exact_mod_cast (by omega : j ≤ r + 2))
      rw [div_lt_iff₀ (by linarith [ht.2])] at h1
      rw [div_lt_iff₀ hR]; linarith
    have hinv : 0 < 1 / ((r + 2 : ℕ) : ℝ) := by positivity
    have h1 : 0 < ψ q t :=
      mul_pos (scale_pos q) (bump_pos (by rw [hw, hp]; linarith [ht.1]) (by rw [hp]; linarith))
    have h2 : (a q : ℝ) * ψ q t ≤ series a t :=
      le_hasSum (hasSum_series a _) q fun p _ => mul_nonneg (a p).2.1 (ψ_nonneg p _)
    have h3 : (0 : ℝ) < a q := by exact_mod_cast hpos
    exact (mul_pos h3 h1).trans_le h2
  · have := ha (Sum.inl (n - 2, c))
    simpa only [Sum.elim_inl, U, Set.mem_setOf_eq, Nat.sub_add_cancel hn] using this

/-! ### 5.6 Counterexample B -/

/-- **Counterexample B, strictly convex.** There is one function `f` that is `C^∞` and strictly
convex on `[0,1]`, with `f'' > 0` and `f' < 0` on `[0,1)`, `f'(1) = 0`, positive and strictly
decreasing, such that for the values `v_k = f(k/M)`, `M = n*R` (no singular part), for every `n ≥ 2`
and every constant `C` there are arbitrarily large `R` with `D_R > C (v_{M-n} - v_{M-1})`. This
holds for every way of breaking ties. -/
theorem counterexampleB_strict :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ StrictConvexOn ℝ (Set.Icc 0 1) f ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1, 0 < deriv (deriv f) x) ∧ StrictAntiOn f (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) ∧ (∀ x ∈ Set.Ico (0 : ℝ) 1, deriv f x < 0) ∧
      deriv f 1 = 0 ∧
      ∀ n, 2 ≤ n → ∀ (C : ℝ) (N : ℕ), ∃ R ≥ N, ∀ σ : ℕ → Equiv.Perm (Fin n),
        BehindFirstAnyTies (sampled f (n * R)) σ R →
          C * (sampled f (n * R) (n * R - n) - sampled f (n * R) (n * R - 1))
            < D (sampled f (n * R)) σ R := by
  obtain ⟨h, hsm, h0, hpos, hlaw⟩ := exists_secondDerivative
  have hc := hsm.continuous
  have d1 : ∀ x, HasDerivAt (prof h) (-tail h x) x := hasDerivAt_prof hc
  have e1 : deriv (prof h) = fun x => -tail h x := funext fun x => (d1 x).deriv
  have d2 : ∀ x, HasDerivAt (fun x => -tail h x) (h x) x := fun x => by
    have := (hasDerivAt_tail hc x).neg
    rw [neg_neg] at this
    exact this
  have e2 : deriv (fun x => -tail h x) = h := funext fun x => (d2 x).deriv
  have tpos : ∀ s, 0 ≤ s → s < 1 → 0 < tail h s := fun s hs0 hs1 =>
    intervalIntegral.integral_pos hs1 hc.continuousOn (fun t _ => h0 t)
      ⟨s, ⟨le_rfl, hs1.le⟩, hpos s ⟨hs0, hs1⟩⟩
  have t1 : tail h 1 = 0 := by simp [tail]
  have anti : StrictAntiOn (prof h) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have h3 := prof_sub hc x y
    have h4 : 0 < ∫ s in x..y, tail h s :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        ((continuous_tail hc).intervalIntegrable _ _)
        (fun s hs => tpos s (hx.1.trans hs.1.le) (hs.2.trans_le hy.2)) hxy
    linarith
  refine ⟨prof h, ?_, ?_, ?_, anti, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_infty_iff_deriv, e1]
    refine ⟨fun x => (d1 x).differentiableAt, ?_⟩
    rw [contDiff_infty_iff_deriv, e2]
    exact ⟨fun x => (d2 x).differentiableAt, hsm⟩
  · apply strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
      (fun x _ => (d1 x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have : deriv^[2] (prof h) x = h x := by
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, e1, e2]
    rw [this]
    exact hpos x ⟨hx.1.le, hx.2⟩
  · intro x hx
    rw [e1, e2]; exact hpos x hx
  · intro x hx
    have h3 : 0 ≤ ∫ s in x..1, tail h s :=
      intervalIntegral.integral_nonneg hx.2 fun s hs => tail_nonneg h0 hs.2
    unfold prof; linarith
  · intro x hx
    rw [e1]
    simpa using tpos x hx.1 hx.2
  · rw [e1]; simp [t1]
  · intro n hn C N
    obtain ⟨c, hcC⟩ := exists_nat_ge C
    obtain ⟨R, hR, hlt⟩ := hlaw n hn (max c N)
    refine ⟨R, (le_max_right _ _).trans hR, fun σ hσ => ?_⟩
    have hsame : D (sampled (prof h) (n * R)) σ R = finalD n R h := by
      have := D_close (n := n) (by omega) hσ (play_anyTies n (vals h (n * R)) R) (fun _ => 0) 0
        (fun r _ i _ => by simp [vals])
      rw [mul_zero] at this
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
    rw [hsame]
    refine lt_of_le_of_lt ?_ hlt
    have hC : C ≤ ((max c N : ℕ) : ℝ) := hcC.trans (by exact_mod_cast le_max_left c N)
    refine mul_le_mul_of_nonneg_right hC ?_
    -- the last spread is not negative
    rcases Nat.eq_zero_or_pos R with hR0 | hR0
    · subst hR0; simp
    have hM : (0 : ℝ) < ((n * R : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < n) hR0
    apply sub_nonneg.2
    apply prof_antitone hc h0
    · apply div_le_div_of_nonneg_right _ hM.le
      exact_mod_cast (by omega : n * R - n ≤ n * R - 1)
    · rw [div_le_one hM]
      exact_mod_cast Nat.sub_le _ _

/-- **Counterexample B** (Theorem 7 of `RESULTS.md`). There is one function `f` that is `C^∞`,
convex, positive and strictly decreasing on `[0,1]`, with `f' < 0` on `[0,1)` and `f'(1) = 0`, such
that for the values `v_k = f(k/M)`, `M = n*R` (no singular part), for every `n ≥ 2` and every
constant `C` there are arbitrarily large `R` with `D_R > C (v_{M-n} - v_{M-1})`. This holds for
every way of breaking ties. -/
theorem counterexampleB :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ConvexOn ℝ (Set.Icc 0 1) f ∧ StrictAntiOn f (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) ∧ (∀ x ∈ Set.Ico (0 : ℝ) 1, deriv f x < 0) ∧
      deriv f 1 = 0 ∧
      ∀ n, 2 ≤ n → ∀ (C : ℝ) (N : ℕ), ∃ R ≥ N, ∀ σ : ℕ → Equiv.Perm (Fin n),
        BehindFirstAnyTies (sampled f (n * R)) σ R →
          C * (sampled f (n * R) (n * R - n) - sampled f (n * R) (n * R - 1))
            < D (sampled f (n * R)) σ R := by
  obtain ⟨f, h1, h2, -, h3, h4, h5, h6, h7⟩ := counterexampleB_strict
  exact ⟨f, h1, h2.convexOn, h3, h4, h5, h6, h7⟩

/-- **Conjecture 18 restricted to profiles without singular part** (`w = 0`): the values are
`v_k = f(k/M)`, with `f` in `C^1([0,1])` and `f''` in `L^1(0,1)`, positive and strictly
decreasing. -/
def Conjecture18NoSingularPart : Prop :=
  ∀ f : ℝ → ℝ, C1WithIntegrableSecondDerivative f →
    Positive (sampled f) → StrictlyDecreasing (sampled f) →
      ∀ n : ℕ, 2 ≤ n → EndOfGameLaw n (sampled f)

/-- A twice continuously differentiable function satisfies the hypothesis on `f` in form (19). -/
theorem c1WithIntegrableSecondDerivative_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    C1WithIntegrableSecondDerivative f := by
  have h2 : ContDiff ℝ (1 + 1) f := by simpa [one_add_one_eq_two] using hf
  rw [contDiff_succ_iff_deriv] at h2
  obtain ⟨hd, -, h1⟩ := h2
  rw [contDiff_one_iff_deriv] at h1
  refine ⟨deriv f, deriv (deriv f), fun x _ => (hd x).hasDerivAt.hasDerivWithinAt,
    h1.1.continuous.continuousOn, h1.2.intervalIntegrable _ _, fun x _ => ?_⟩
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => h1.1 x) (h1.2.intervalIntegrable _ _)]
  ring

/-- Values `v_k = f(k/M)` have the form (19) for every `β`, with `a_M = 0` and `w = 0`. -/
theorem form19_sampled {f : ℝ → ℝ} (hf : C1WithIntegrableSecondDerivative f) (β : ℝ) :
    Form19 β (sampled f) :=
  ⟨fun _ => 0, fun _ => 0, f, ⟨0, fun k => by simp⟩, hf, fun M k _ => by simp [sampled]⟩

/-- Counterexample B in the words of the conjecture: one `f`, convex and `C^∞`, with
`f'(1) = 0`, meets all hypotheses with `w = 0`, and the end-of-game law fails
for every `n ≥ 2`. -/
theorem counterexampleB_law :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ConvexOn ℝ (Set.Icc 0 1) f ∧ deriv f 1 = 0 ∧
      Positive (sampled f) ∧ StrictlyDecreasing (sampled f) ∧
      ∀ n, 2 ≤ n → ¬ EndOfGameLaw n (sampled f) := by
  obtain ⟨f, hf, hconv, hanti, hpos, -, hf1, hlaw⟩ := counterexampleB
  have mem : ∀ M k : ℕ, k < M → (k : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 := by
    intro M k hk
    have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    exact ⟨by positivity, (div_le_one hM).2 (by exact_mod_cast hk.le)⟩
  refine ⟨f, hf, hconv, hf1, fun M k hk => hpos _ (mem M k hk), fun M k hk => ?_, ?_⟩
  · have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    apply hanti (mem M k (by omega)) (mem M (k + 1) hk)
    apply div_lt_div_of_pos_right _ hM
    exact_mod_cast Nat.lt_succ_self k
  · rintro n hn ⟨C, M₀, H⟩
    obtain ⟨R, hR, hlt⟩ := hlaw n hn C M₀
    obtain ⟨σ, hσ⟩ := exists_behindFirst n (sampled f (n * R))
    have h1 := H R (hR.trans (Nat.le_mul_of_pos_left R (by omega))) σ (hσ R)
    have h2 := hlt σ (hσ R).anyTies
    linarith

/-- **Conjecture 18 is false even without singular part** (`w = 0`). -/
theorem conjecture18_noSingularPart_false : ¬ Conjecture18NoSingularPart := by
  intro H
  obtain ⟨f, hf, -, -, hpos, hdec, hlaw⟩ := counterexampleB_law
  exact hlaw 2 le_rfl
    (H f (c1WithIntegrableSecondDerivative_of_contDiff (contDiff_infty.1 hf 2)) hpos hdec 2 le_rfl)

/-- The restricted conjecture is a special case of Conjecture 18. -/
theorem Conjecture18.noSingularPart (H : Conjecture18) : Conjecture18NoSingularPart :=
  fun f hf hpos hdec => H (sampled f) 0 le_rfl one_pos hpos hdec (form19_sampled hf 0)

/-- **Second proof that Conjecture 18 is false**, from counterexample B. It does not use
counterexample A. -/
theorem conjecture18_false_of_B : ¬ Conjecture18 := fun H =>
  conjecture18_noSingularPart_false H.noSingularPart

end TurnOrders

#print axioms TurnOrders.lemma1
#print axioms TurnOrders.theorem2
#print axioms TurnOrders.theorem2_max
#print axioms TurnOrders.counterexampleA_values
#print axioms TurnOrders.counterexampleA_ratio
#print axioms TurnOrders.counterexampleA
#print axioms TurnOrders.conjecture18_false
#print axioms TurnOrders.counterexampleB_strict
#print axioms TurnOrders.counterexampleB
#print axioms TurnOrders.counterexampleB_law
#print axioms TurnOrders.conjecture18_noSingularPart_false
#print axioms TurnOrders.conjecture18_false_of_B
