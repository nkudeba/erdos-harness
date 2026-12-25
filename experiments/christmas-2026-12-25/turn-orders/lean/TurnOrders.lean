import Mathlib

/-!
# The behind-first picking game: a one-round lemma, a bound for every game,
# and a refutation of the "end-of-game law"

Subject: Conjecture 18 of arXiv:2612.33660v1. The informal text is `../RESULTS.md`
(sections 1, 2A and 3). Everything is over the real numbers.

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

end TurnOrders

#print axioms TurnOrders.lemma1
#print axioms TurnOrders.theorem2
#print axioms TurnOrders.theorem2_max
#print axioms TurnOrders.counterexampleA_values
#print axioms TurnOrders.counterexampleA_ratio
#print axioms TurnOrders.counterexampleA
#print axioms TurnOrders.conjecture18_false
