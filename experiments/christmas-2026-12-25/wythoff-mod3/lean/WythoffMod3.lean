import Mathlib

/-! A Wythoff-like game on pairs (a, b) of natural numbers with 3 ∣ a + b (MathOverflow question 519988).
A move subtracts (3k, 0), (0, 3k), (2k, k) or (k, 2k) with k ≥ 1; a player who cannot move loses.
Theorem: (a, b) ↦ (a - 2b) / 3 is a bijection from the positions lost for the player to move onto ℤ. -/

namespace WythoffMod3

/-- `Move p q`: the player to move may go from `p` to `q`. -/
def Move (p q : ℕ × ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ ((p.1 = q.1 + 3 * k ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2 + 3 * k) ∨
    (p.1 = q.1 + 2 * k ∧ p.2 = q.2 + k) ∨ (p.1 = q.1 + k ∧ p.2 = q.2 + 2 * k))

/-- `Lost p`: the player to move loses, that is, no move leads to a lost position. -/
def Lost (p : ℕ × ℕ) : Prop := ∀ q, Move p q → ¬ Lost q
termination_by p.1 + p.2
decreasing_by
  rename_i h
  obtain ⟨k, hk, h | h | h | h⟩ := h <;> omega

/-- The P-positions of the game. -/
def P : Set (ℕ × ℕ) := {p | 3 ∣ p.1 + p.2 ∧ Lost p}

/-- The map of the question; the division is exact on positions with 3 ∣ a + b. -/
def f (p : ℕ × ℕ) : ℤ := ((p.1 : ℤ) - 2 * p.2) / 3

section core
variable {S : ℕ → ℕ → Prop}

/-- What the proof uses about the P-positions. -/
structure Kernel (S : ℕ → ℕ → Prop) : Prop where
  dvd : ∀ {a b}, S a b → 3 ∣ a + b
  symm : ∀ {a b}, S a b → S b a
  no : ∀ {a b c d}, S a b → S c d → ¬ Move (a, b) (c, d)
  ex : ∀ {a b}, 3 ∣ a + b → ¬ S a b → ∃ c d, S c d ∧ Move (a, b) (c, d)

variable (K : Kernel S)
include K

lemma row {a b c : ℕ} (h : S a b) (h' : S c b) : a = c := by
  have h1 := K.dvd h; have h2 := K.dvd h'
  rcases lt_trichotomy a c with l | l | l
  · exact absurd ⟨(c - a) / 3, by omega, Or.inl ⟨by dsimp only; omega, rfl⟩⟩ (K.no h' h)
  · exact l
  · exact absurd ⟨(a - c) / 3, by omega, Or.inl ⟨by dsimp only; omega, rfl⟩⟩ (K.no h h')

lemma val {a b c d : ℕ} (h : S a b) (h' : S c d) (e : a + 2 * d = c + 2 * b) : a = c ∧ b = d := by
  rcases lt_trichotomy b d with l | l | l
  · exact absurd ⟨d - b, by omega, Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩))⟩ (K.no h' h)
  · omega
  · exact absurd ⟨b - d, by omega, Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩))⟩ (K.no h h')

/-- The options of a position that is not in S, spelled out. -/
lemma opt {a b : ℕ} (h : 3 ∣ a + b) (n : ¬ S a b) : ∃ c d k, S c d ∧ 1 ≤ k ∧
    ((a = c + 3 * k ∧ b = d) ∨ (a = c ∧ b = d + 3 * k) ∨ (a = c + 2 * k ∧ b = d + k) ∨ (a = c + k ∧ b = d + 2 * k)) := by
  obtain ⟨c, d, hS, k, hk, hm⟩ := K.ex h n
  exact ⟨c, d, k, hS, hk, hm⟩

/-- Values g ≥ 0 are taken in increasing order of the rows. -/
lemma below : ∀ b a g G : ℕ, S a b → a = 2 * b + 3 * G → g < G → ∃ c d, S c d ∧ d < b ∧ c = 2 * d + 3 * g := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a g G h e l
    have n : ¬ S (2 * b + 3 * g) b := fun h' => by have := row K h h'; omega
    obtain ⟨c, d, k, hS, hk, hm | hm | hm | hm⟩ := opt K (by omega) n
    · obtain ⟨h1, rfl⟩ := hm
      have := row K h hS; omega
    · obtain ⟨c', d', h1, h2, h3⟩ := ih d (by omega) c g (g + 2 * k) hS (by omega) (by omega)
      exact ⟨c', d', h1, by omega, h3⟩
    · exact ⟨c, d, hS, by omega, by omega⟩
    · obtain ⟨c', d', h1, h2, h3⟩ := ih d (by omega) c g (g + k) hS (by omega) (by omega)
      exact ⟨c', d', h1, by omega, h3⟩

lemma mono {x y g x' y' g' : ℕ} (h : S x y) (e : x = 2 * y + 3 * g) (h' : S x' y') (e' : x' = 2 * y' + 3 * g')
    (l : y < y') : g < g' := by
  by_contra c
  rcases Nat.lt_or_ge g' g with q | q
  · obtain ⟨a, b, h1, h2, h3⟩ := below K y x g' g h e q
    have := val K h' h1 (by omega); omega
  · have := val K h h' (by omega); omega

lemma gapx {x y g x' y' g' : ℕ} (h : S x y) (e : x = 2 * y + 3 * g) (h' : S x' y') (e' : x' = 2 * y' + 3 * g')
    (l : x < x') : x + 5 ≤ x' := by
  rcases lt_trichotomy y y' with q | q | q
  · have := mono K h e h' e' q; omega
  · subst q; have := row K h h'; omega
  · have := mono K h' e' h e q; omega

lemma gapw {x y g x' y' g' : ℕ} (h : S x y) (e : x = 2 * y + 3 * g) (h' : S x' y') (e' : x' = 2 * y' + 3 * g')
    (l : y + 2 * g < y' + 2 * g') : y + 2 * g + 3 ≤ y' + 2 * g' := by
  rcases lt_trichotomy y y' with q | q | q
  · have := mono K h e h' e' q; omega
  · subst q; have := row K h h'; omega
  · have := mono K h' e' h e q; omega

/-- Every pair has a value ≥ 0 or a value -j with j ≥ 1. -/
lemma sign {a b : ℕ} (h : S a b) : (∃ g, a = 2 * b + 3 * g) ∨ ∃ j, 1 ≤ j ∧ a + 3 * j = 2 * b := by
  have := K.dvd h
  rcases Nat.lt_or_ge a (2 * b) with q | q
  · exact Or.inr ⟨(2 * b - a) / 3, by omega, by omega⟩
  · exact Or.inl ⟨(a - 2 * b) / 3, by omega⟩

/-- If the values -j with 1 ≤ j < m are taken early, -m is not taken in a row before 3m, and (3m, 3m) is not in S,
then 3m is the larger entry of a pair with value ≥ 0. -/
lemma diag {m : ℕ} (Z : ∀ j a b, 1 ≤ j → j < m → S a b → a + 3 * j = 2 * b → b ≤ 3 * j + 2)
    (n : ¬ S (3 * m) (3 * m)) (u : ∀ a b, S a b → a + 3 * m = 2 * b → 3 * m ≤ b) :
    ∃ y g, S (3 * m) y ∧ 3 * m = 2 * y + 3 * g := by
  have key : ∀ c k, 1 ≤ k → 3 * m = c + 3 * k → S (3 * m) c → ∃ y g, S (3 * m) y ∧ 3 * m = 2 * y + 3 * g := by
    intro c k hk e h
    rcases sign K h with ⟨g, hg⟩ | ⟨j, hj, e'⟩
    · exact ⟨c, g, h, hg⟩
    · have := Z j _ _ hj (by omega) h e'; omega
  obtain ⟨c, d, k, hS, hk, h | h | h | h⟩ := opt K (by omega) n
  · obtain ⟨h1, rfl⟩ := h; exact key c k hk h1 (K.symm hS)
  · obtain ⟨rfl, h1⟩ := h; exact key d k hk h1 hS
  · have := u _ _ hS (by omega); omega
  · have := u _ _ (K.symm hS) (by omega); omega

/-- The value -m is taken in a row b ≤ 3m + 2. -/
lemma early : ∀ m, 1 ≤ m → ∃ a b, S a b ∧ b ≤ 3 * m + 2 ∧ a + 3 * m = 2 * b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have Z : ∀ j a b, 1 ≤ j → j < m → S a b → a + 3 * j = 2 * b → b ≤ 3 * j + 2 := by
      intro j a b h1 h2 h e
      obtain ⟨c, d, h3, h4, h5⟩ := ih j h2 h1
      have := val K h h3 (by omega); omega
    by_contra no
    have no' : ∀ a b, S a b → a + 3 * m = 2 * b → 3 * m + 3 ≤ b := by
      intro a b h e; by_contra c; exact no ⟨a, b, h, by omega, e⟩
    -- 3m is the larger entry of a pair with value ≥ 0
    obtain ⟨y, g, hY, eY⟩ := diag K Z (fun h => by have := no' _ _ h (by omega); omega)
      (fun a b h e => by have := no' a b h e; omega)
    -- the pair {3m-1, 3m+1} is not in S
    have A : ¬ S (3 * m + 1) (3 * m - 1) := by
      intro h
      have e : 3 * m + 1 + 3 * (m - 1) = 2 * (3 * m - 1) := by omega
      rcases Nat.lt_or_ge m 2 with q | q
      · have h1 : m = 1 := by omega
        subst h1
        rcases Nat.eq_zero_or_pos y with r | r
        · subst r
          have h0 : S 0 0 := by
            by_contra n0
            obtain ⟨c, d, k, _, hk, h | h | h | h⟩ := opt K (a := 0) (b := 0) (by omega) n0 <;> omega
          have := row K hY h0; omega
        · have := K.dvd hY; omega
      · obtain ⟨y', g', hY', eY'⟩ := diag K (m := m - 1) (fun j a b h1 h2 => Z j a b h1 (by omega))
          (fun h' => by have := val K h h' (by omega); omega)
          (fun a b h' e' => by have := val K h h' (by omega); omega)
        have := gapx K hY' eY' hY eY (by omega); omega
    -- m + 1 is the number y + 2g of a pair with value g ≥ 0
    have W : ∃ x y g, S x y ∧ x = 2 * y + 3 * g ∧ y + 2 * g = m + 1 := by
      have n : ¬ S (3 * m + 2) (3 * m + 1) := fun h => by have := no' _ _ h (by omega); omega
      obtain ⟨c, d, k, hS, hk, h | h | h | h⟩ := opt K (by omega) n
      · obtain ⟨h1, rfl⟩ := h
        have hS' := K.symm hS
        rcases sign K hS' with ⟨g', hg⟩ | ⟨j, hj, e'⟩
        · have := gapx K hY eY hS' hg (by omega); omega
        · have := Z j _ _ hj (by omega) hS' e'
          have h2 : c = 3 * m - 1 := by omega
          exact absurd (h2 ▸ hS') A
      · obtain ⟨rfl, h1⟩ := h
        rcases sign K hS with ⟨g', hg⟩ | ⟨j, hj, e'⟩
        · have := gapx K hY eY hS hg (by omega); omega
        · have := Z j _ _ hj (by omega) hS e'; omega
      · have := no' _ _ hS (by omega); omega
      · rcases sign K hS with ⟨g', hg⟩ | ⟨j, hj, e'⟩
        · exact ⟨c, d, g', hS, hg, by omega⟩
        · have := Z j _ _ hj (by omega) hS e'
          have h2 : c = 3 * m + 1 := by omega
          have h3 : d = 3 * m - 1 := by omega
          exact absurd (h2 ▸ h3 ▸ hS) A
    obtain ⟨x1, y1, g1, hW, eW, w1⟩ := W
    -- so (3m+4, 3m+2) has no option in S
    have n : ¬ S (3 * m + 4) (3 * m + 2) := fun h => by have := no' _ _ h (by omega); omega
    obtain ⟨c, d, k, hS, hk, h | h | h | h⟩ := opt K (by omega) n
    · obtain ⟨h1, rfl⟩ := h
      have hS' := K.symm hS
      rcases sign K hS' with ⟨g', hg⟩ | ⟨j, hj, e'⟩
      · have := gapx K hY eY hS' hg (by omega); omega
      · rcases Nat.lt_or_ge j m with q | q
        · have := Z j _ _ hj q hS' e'; omega
        · have h2 : j = m := by omega
          subst h2; have := no' _ _ hS' e'; omega
    · obtain ⟨rfl, h1⟩ := h
      rcases sign K hS with ⟨g', hg⟩ | ⟨j, hj, e'⟩
      · have := gapx K hY eY hS hg (by omega); omega
      · have := Z j _ _ hj (by omega) hS e'; omega
    · have := no' _ _ hS (by omega); omega
    · rcases sign K hS with ⟨g', hg⟩ | ⟨j, hj, e'⟩
      · have := gapw K hW eW hS hg (by omega); omega
      · have := Z j _ _ hj (by omega) hS e'; omega

lemma early' {j a b : ℕ} (hj : 1 ≤ j) (h : S a b) (e : a + 3 * j = 2 * b) : b ≤ 3 * j + 2 := by
  obtain ⟨c, d, h3, h4, h5⟩ := early K j hj
  have := val K h h3 (by omega); omega

lemma bound : ∀ N : ℕ, ∃ A, ∀ a b g, S a b → a = 2 * b + 3 * g → g < N → a ≤ A := by
  intro N
  induction N with
  | zero => exact ⟨0, fun a b g _ _ l => absurd l (by omega)⟩
  | succ N ih =>
    obtain ⟨A, hA⟩ := ih
    by_cases q : ∃ a b, S a b ∧ a = 2 * b + 3 * N
    · obtain ⟨a0, b0, h0, e0⟩ := q
      refine ⟨max A a0, fun a b g h e l => ?_⟩
      rcases Nat.lt_or_ge g N with r | r
      · exact le_max_of_le_left (hA a b g h e r)
      · have := val K h h0 (by omega); exact le_max_of_le_right (by omega)
    · refine ⟨A, fun a b g h e l => ?_⟩
      rcases Nat.lt_or_ge g N with r | r
      · exact hA a b g h e r
      · exact absurd ⟨a, b, h, by omega⟩ q

lemma rows : ∀ b, ∃ a, S a b := by
  have fin : ∀ b, ∃ A, ∀ c d, S c d → d < b → c ≤ A := by
    intro b
    induction b with
    | zero => exact ⟨0, fun c d _ l => absurd l (by omega)⟩
    | succ b ih =>
      obtain ⟨A, hA⟩ := ih
      by_cases q : ∃ a, S a b
      · obtain ⟨a0, h0⟩ := q
        refine ⟨max A a0, fun c d h l => ?_⟩
        rcases Nat.lt_or_ge d b with r | r
        · exact le_max_of_le_left (hA c d h r)
        · have h1 : d = b := by omega
          subst h1; have := row K h h0; exact le_max_of_le_right (by omega)
      · refine ⟨A, fun c d h l => ?_⟩
        rcases Nat.lt_or_ge d b with r | r
        · exact hA c d h r
        · have h1 : d = b := by omega
          subst h1; exact absurd ⟨c, h⟩ q
  intro b
  by_contra q
  obtain ⟨A, hA⟩ := fin b
  obtain ⟨c, d, k, hS, hk, h | h | h | h⟩ := opt K (a := 3 * (A + b + 1) + 2 * b) (b := b) (by omega) (fun h => q ⟨_, h⟩)
  · obtain ⟨_, rfl⟩ := h; exact q ⟨c, hS⟩
  all_goals (have := hA c d hS (by omega); omega)

lemma large (N : ℕ) : ∃ a b g, S a b ∧ a = 2 * b + 3 * g ∧ N ≤ g := by
  by_contra q
  obtain ⟨A, hA⟩ := bound K N
  have hB : ∀ a b g, S a b → a = 2 * b + 3 * g → a ≤ A := by
    intro a b g h e
    refine hA a b g h e ?_
    by_contra r; exact q ⟨a, b, g, h, e, by omega⟩
  -- beyond A every pair is of type {3j+i, 3j+2i}, so 3m can only be paired with itself
  have D : ∀ m, A < 3 * m → S (3 * m) (3 * m) := by
    intro m hm
    obtain ⟨a, h⟩ := rows K (3 * m)
    have h' := K.symm h
    have h3 := K.dvd h
    rcases sign K h with ⟨g, hg⟩ | ⟨j, hj, e⟩
    · have := hB _ _ _ h hg; omega
    · rcases sign K h' with ⟨g, hg⟩ | ⟨j', hj', e'⟩
      · have := hB _ _ _ h' hg; omega
      · have h1 := early' K hj h e
        have h2 := early' K hj' h' e'
        have : a = 3 * m := by omega
        exact this ▸ h
  have d1 := D (A + 1) (by omega)
  have d2 := D (A + 2) (by omega)
  obtain ⟨a, h⟩ := rows K (3 * (A + 2) + 1)
  have h' := K.symm h
  have h3 := K.dvd h
  rcases sign K h with ⟨g, hg⟩ | ⟨j, hj, e⟩
  · have := hB _ _ _ h hg; omega
  · rcases sign K h' with ⟨g, hg⟩ | ⟨j', hj', e'⟩
    · have := hB _ _ _ h' hg; omega
    · have h1 := early' K hj h e
      have h2 := early' K hj' h' e'
      rcases Nat.lt_or_ge a (3 * (A + 2) + 1) with r | r
      · have := val K h' d1 (by omega); omega
      · have := val K h d2 (by omega); omega

end core

lemma lost_iff (p : ℕ × ℕ) : Lost p ↔ ∀ q, Move p q → ¬ Lost q := by
  rw [Lost]

lemma lost_symm : ∀ n a b : ℕ, a + b = n → Lost (a, b) → Lost (b, a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b e h
    rw [lost_iff] at h ⊢
    rintro ⟨c, d⟩ ⟨k, hk, hm⟩ hl
    dsimp only at hm
    refine h (d, c) ⟨k, hk, ?_⟩ (ih (c + d) (by omega) c d rfl hl)
    dsimp only; omega

lemma kernel : Kernel (fun a b => (a, b) ∈ P) where
  dvd h := h.1
  symm {a b} h := ⟨by have := h.1; dsimp only at this ⊢; omega, lost_symm _ a b rfl h.2⟩
  no {a b c d} h h' hm := (lost_iff _).1 h.2 _ hm h'.2
  ex {a b} h n := by
    have h1 : ¬ Lost (a, b) := fun l => n ⟨h, l⟩
    rw [lost_iff] at h1
    push Not at h1
    obtain ⟨⟨c, d⟩, hm, hl⟩ := h1
    refine ⟨c, d, ⟨?_, hl⟩, hm⟩
    obtain ⟨k, hk, hm⟩ := hm
    dsimp only at hm ⊢; omega

/-- **Main theorem.** `f` is a bijection from the P-positions onto ℤ. -/
theorem f_bijOn : Set.BijOn f P Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' e
    have h1 := h.1; have h2 := h'.1
    simp only [f] at e
    dsimp only at h1 h2
    have := val kernel (S := fun a b => (a, b) ∈ P) h h' (by omega)
    exact Prod.ext this.1 this.2
  · intro z _
    rcases lt_or_ge z 0 with q | q
    · obtain ⟨a, b, h, _, e⟩ := early kernel z.natAbs (by omega)
      exact ⟨(a, b), h, by simp only [f]; omega⟩
    · obtain ⟨a, b, g, h, e, l⟩ := large kernel (z.natAbs + 1)
      obtain ⟨c, d, h', _, e'⟩ := below kernel b a z.natAbs g h e (by omega)
      exact ⟨(c, d), h', by simp only [f]; omega⟩

/-- The value -m is taken at a P-position whose second entry is at most 3m + 2. -/
theorem negative_early (m : ℕ) (hm : 1 ≤ m) : ∃ a b, (a, b) ∈ P ∧ b ≤ 3 * m + 2 ∧ f (a, b) = -(m : ℤ) := by
  obtain ⟨a, b, h, l, e⟩ := early kernel m hm
  exact ⟨a, b, h, l, by simp only [f]; omega⟩

end WythoffMod3

#print axioms WythoffMod3.f_bijOn
#print axioms WythoffMod3.negative_early
