import Mathlib

namespace PalLength

/-! ## Definitions -/

/-- A nonempty palindrome. -/
def IsPal (p : List Bool) : Prop := p ≠ [] ∧ p.reverse = p

/-- `w` is the concatenation of `k` nonempty palindromes. -/
def IsProd (k : ℕ) (w : List Bool) : Prop :=
  ∃ ps : List (List Bool), ps.length = k ∧ (∀ p ∈ ps, IsPal p) ∧ ps.flatten = w

/-- Palindromic length: the least number of nonempty palindromes whose concatenation is `w`. -/
noncomputable def PL (w : List Bool) : ℕ := sInf {k | IsProd k w}

/-- The largest palindromic length of a prefix of `W`. -/
noncomputable def P (W : List Bool) : ℕ := sSup {k | ∃ u, u <+: W ∧ k = PL u}

/-- The largest palindromic length of a factor (contiguous subword) of `W`. -/
noncomputable def F (W : List Bool) : ℕ := sSup {k | ∃ u, u <:+: W ∧ k = PL u}

/-- The least length of a binary word with `P W = n` and `F W = 2 n - 1`. -/
noncomputable def L (n : ℕ) : ℕ :=
  sInf {m | ∃ W : List Bool, W.length = m ∧ P W = n ∧ F W = 2 * n - 1}

/-! ## Basic facts on `PL` -/

theorem isProd_length (w : List Bool) : IsProd w.length w := by
  refine ⟨w.map (fun c => [c]), by simp, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨c, -, rfl⟩ := hp
    exact ⟨by simp, by simp⟩
  · induction w with
    | nil => rfl
    | cons c w ih => simp [ih]

theorem isProd_PL (w : List Bool) : IsProd (PL w) w :=
  Nat.sInf_mem (s := {k | IsProd k w}) ⟨_, isProd_length w⟩

theorem PL_le_of_isProd {k : ℕ} {w : List Bool} (h : IsProd k w) : PL w ≤ k :=
  Nat.sInf_le h

theorem PL_le_length (w : List Bool) : PL w ≤ w.length := PL_le_of_isProd (isProd_length w)

@[simp] theorem PL_nil : PL [] = 0 := Nat.le_zero.mp (PL_le_length [])

theorem PL_append (u v : List Bool) : PL (u ++ v) ≤ PL u + PL v := by
  obtain ⟨p, h1, h2, h3⟩ := isProd_PL u
  obtain ⟨q, k1, k2, k3⟩ := isProd_PL v
  refine PL_le_of_isProd ⟨p ++ q, by simp [h1, k1], ?_, by simp [h3, k3]⟩
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h2 r h
  · exact k2 r h

/-- A palindrome, possibly empty, has palindromic length at most 1. -/
theorem PL_pal {p : List Bool} (h : p.reverse = p) : PL p ≤ 1 := by
  by_cases h0 : p = []
  · simp [h0]
  · exact PL_le_of_isProd ⟨[p], rfl, by simpa using ⟨h0, h⟩, by simp⟩

theorem PL_reverse_le (w : List Bool) : PL w.reverse ≤ PL w := by
  obtain ⟨p, h1, h2, h3⟩ := isProd_PL w
  refine PL_le_of_isProd ⟨p.reverse, by simp [h1], fun q hq => h2 q (by simpa using hq), ?_⟩
  rw [← h3, List.reverse_flatten]
  congr 2
  conv_lhs => rw [← List.map_id p]
  exact List.map_congr_left fun q hq => (h2 q hq).2.symm

theorem PL_reverse (w : List Bool) : PL w.reverse = PL w :=
  le_antisymm (PL_reverse_le w) (by simpa using PL_reverse_le w.reverse)

theorem PL_not_le (w : List Bool) : PL (w.map not) ≤ PL w := by
  obtain ⟨p, h1, h2, h3⟩ := isProd_PL w
  refine PL_le_of_isProd ⟨p.map (List.map not), by simp [h1], ?_, ?_⟩
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact ⟨by simpa using (h2 r hr).1, by rw [← List.map_reverse, (h2 r hr).2]⟩
  · rw [← h3, List.map_flatten]

theorem not_not_map (w : List Bool) : (w.map not).map not = w := by
  simp [List.map_map, Function.comp_def]

theorem PL_not (w : List Bool) : PL (w.map not) = PL w :=
  le_antisymm (PL_not_le w) (by
    have := PL_not_le (w.map not)
    rwa [not_not_map] at this)

/-- A nonempty word starts with a palindrome after which a shortest factorisation goes on. -/
theorem PL_cons_pal {w : List Bool} (hw : w ≠ []) :
    ∃ p v, IsPal p ∧ w = p ++ v ∧ PL w = PL v + 1 := by
  obtain ⟨ps, h1, h2, h3⟩ := isProd_PL w
  cases ps with
  | nil => simp at h3; exact absurd h3 hw
  | cons p qs =>
    have hp := h2 p (by simp)
    refine ⟨p, qs.flatten, hp, by simpa using h3.symm, le_antisymm ?_ ?_⟩
    · have := PL_append p qs.flatten
      have h4 := PL_pal hp.2
      rw [← h3]; simp only [List.flatten_cons]; omega
    · have : PL qs.flatten ≤ qs.length :=
        PL_le_of_isProd ⟨qs, rfl, fun q hq => h2 q (by simp [hq]), rfl⟩
      simp at h1; omega

/-- The same at the end of the word. -/
theorem PL_snoc_pal {w : List Bool} (hw : w ≠ []) :
    ∃ v p, IsPal p ∧ w = v ++ p ∧ PL w = PL v + 1 := by
  obtain ⟨p, v, hp, h1, h2⟩ := PL_cons_pal (w := w.reverse) (by simpa using hw)
  refine ⟨v.reverse, p, hp, ?_, by rw [PL_reverse, ← h2, PL_reverse]⟩
  have := congrArg List.reverse h1
  simpa [hp.2] using this

theorem PL_pos {w : List Bool} (hw : w ≠ []) : 1 ≤ PL w := by
  obtain ⟨p, v, -, -, h⟩ := PL_cons_pal hw; omega

theorem PL_eq_zero {w : List Bool} : PL w = 0 ↔ w = [] := by
  constructor
  · intro h; by_contra h0; have := PL_pos h0; omega
  · rintro rfl; simp

/-! ## Lemma 1 -/

/-- If `p` and `p x` are palindromes, `x` is a product of at most two palindromes. -/
theorem PL_le_two : ∀ (n : ℕ) (p x : List Bool), p.length ≤ n → p.reverse = p →
    (p ++ x).reverse = p ++ x → PL x ≤ 2 := by
  intro n
  induction n with
  | zero =>
    intro p x hn _ h2
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    have := PL_pal (p := x) (by simpa using h2); omega
  | succ n ih =>
    intro p x hn h1 h2
    by_cases hx : x = []
    · simp [hx]
    have h3 : x.reverse ++ p = p ++ x := by rw [← h2]; simp [h1]
    rcases List.append_eq_append_iff.mp h3 with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
    · -- p = x.reverse ++ t, p = t ++ x
      have ht : t.reverse = t := by
        have h4 : p.reverse = p := h1
        nth_rewrite 1 [ht2] at h4
        rw [ht1] at h4
        simpa using h4
      refine ih t x ?_ ht (by rw [← ht2, h1])
      have := congrArg List.length ht2
      have h5 : 0 < x.length := List.length_pos_iff.mpr hx
      simp at this; omega
    · -- x.reverse = p ++ t, x = t ++ p
      have ht : t.reverse = t := by
        have h4 := congrArg List.reverse ht1
        rw [List.reverse_reverse, List.reverse_append, h1, ht2] at h4
        exact (List.append_cancel_right h4).symm
      rw [ht2]
      have := PL_append t p
      have := PL_pal ht
      have := PL_pal h1
      omega

/-- **Lemma 1.** -/
theorem lemma1 (u v : List Bool) : PL v ≤ PL u + PL (u ++ v) := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
  by_cases hu : u = []
  · simp [hu]
  obtain ⟨p, u', hp, e1, e2⟩ := PL_cons_pal hu
  obtain ⟨q, z, hq, e3, e4⟩ := PL_cons_pal (w := u ++ v) (by simp [hu])
  have hpl : 0 < p.length := List.length_pos_iff.mpr hp.1
  have hql : 0 < q.length := List.length_pos_iff.mpr hq.1
  have hlen : u.length = p.length + u'.length := by rw [e1]; simp
  have e5 : p ++ (u' ++ v) = q ++ z := by rw [← e3, e1]; simp
  rcases List.append_eq_append_iff.mp e5 with ⟨x, hx1, hx2⟩ | ⟨x, hx1, hx2⟩
  · have h2 : PL x ≤ 2 := PL_le_two _ p x le_rfl hp.2 (by rw [← hx1]; exact hq.2)
    have h3 := ih u'.length (by omega) u' rfl
    have h4 := PL_append x z
    rw [← hx2] at h4
    omega
  · have h2 : PL x ≤ 2 := PL_le_two _ q x le_rfl hq.2 (by rw [← hx1]; exact hp.2)
    have h3 := ih (x ++ u').length (by
      have := congrArg List.length hx1
      simp at this ⊢; omega) (x ++ u') rfl
    have h4 := PL_append x u'
    rw [List.append_assoc, ← hx2] at h3
    omega

/-- One more letter changes `PL` by at most one: lower half. -/
theorem PL_snoc_le (w : List Bool) (c : Bool) : PL (w ++ [c]) ≤ PL w + 1 := by
  have := PL_append w [c]
  have := PL_pal (p := [c]) (by simp)
  omega

/-! ## A computable version -/

/-- Reversed prefix: every letter with the palindromic length of the word before it. -/
abbrev Hist := List (Bool × ℕ)

/-- The word stored in a history. -/
def word (h : Hist) : List Bool := (h.map Prod.fst).reverse

/-- Extend the palindromic suffixes (given by what precedes them) by the letter `c`. -/
def next (c : Bool) : List Hist → List (ℕ × Hist)
  | [] => []
  | [] :: t => next c t
  | ((d, v) :: h) :: t => bif c == d then (v, h) :: next c t else next c t

/-- The least of `g` and of the first components. -/
def minl (g : ℕ) : List (ℕ × Hist) → ℕ
  | [] => g
  | (v, _) :: t => minl (bif Nat.ble g v then g else v) t

/-- Read `w` letter by letter: `h` is the history, `g` the current value of `PL`, `a` the list of
what precedes each palindromic suffix. -/
def run : List Bool → Hist → ℕ → List Hist → ℕ
  | [], _, g, _ => g
  | c :: w, h, g, a =>
    run w ((c, g) :: h) (Nat.succ (minl g (next c a)))
      (((c, g) :: h) :: h :: (next c a).map Prod.snd)

/-- Computable palindromic length. -/
def pl (w : List Bool) : ℕ := run w [] 0 [[]]

theorem mem_next {c : Bool} {v : ℕ} {h : Hist} {a : List Hist} :
    (v, h) ∈ next c a ↔ ((c, v) :: h) ∈ a := by
  induction a with
  | nil => simp [next]
  | cons x t ih =>
    rcases x with _ | ⟨⟨d, w⟩, h'⟩
    · simp [next, ih]
    · by_cases hc : c = d
      · subst hc; simp [next, ih]
      · have : (c == d) = false := by simpa using hc
        simp [next, this, ih, hc]

theorem minl_le (a : List (ℕ × Hist)) : ∀ g, minl g a ≤ g ∧ ∀ x ∈ a, minl g a ≤ x.1 := by
  induction a with
  | nil => intro g; simp [minl]
  | cons x t ih =>
    intro g
    obtain ⟨v, h⟩ := x
    have h1 := ih (bif Nat.ble g v then g else v)
    have h2 : (bif Nat.ble g v then g else v) ≤ g ∧ (bif Nat.ble g v then g else v) ≤ v := by
      by_cases h : g ≤ v
      · have : Nat.ble g v = true := Nat.ble_eq.mpr h
        simp [this, h]
      · have : Nat.ble g v = false := by
          rw [Bool.eq_false_iff]; intro h'; exact h (Nat.ble_eq.mp h')
        simp [this]; omega
    simp only [minl]
    refine ⟨h1.1.trans h2.1, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h1.1.trans h2.2
    · exact h1.2 y hy

theorem minl_mem (a : List (ℕ × Hist)) : ∀ g, minl g a = g ∨ ∃ x ∈ a, minl g a = x.1 := by
  induction a with
  | nil => intro g; simp [minl]
  | cons x t ih =>
    intro g
    obtain ⟨v, h⟩ := x
    simp only [minl]
    rcases ih (bif Nat.ble g v then g else v) with h1 | ⟨y, hy, h1⟩
    · rw [h1]
      cases Nat.ble g v
      · right; exact ⟨(v, h), by simp, rfl⟩
      · left; rfl
    · right; exact ⟨y, by simp [hy], h1⟩

/-- All stored values are right. -/
def Val : Hist → Prop
  | [] => True
  | (_, v) :: h => v = PL (word h) ∧ Val h

theorem Val.append {q h : Hist} (H : Val (q ++ h)) : Val h := by
  induction q with
  | nil => exact H
  | cons x q ih => exact ih H.2

theorem Val.head {c : Bool} {v : ℕ} {h : Hist} (H : Val ((c, v) :: h)) : v = PL (word h) := H.1

theorem word_append (q h : Hist) : word (q ++ h) = word h ++ word q := by simp [word]

theorem word_cons (c : Bool) (v : ℕ) (h : Hist) : word ((c, v) :: h) = word h ++ [c] := by
  simp [word]

/-- `a` lists what precedes the palindromic suffixes of `word h`, the empty one included. -/
def Act (h : Hist) (a : List Hist) : Prop :=
  ∀ t, t ∈ a ↔ ∃ q, h = q ++ t ∧ (word q).reverse = word q

theorem act_step {h : Hist} {g : ℕ} {a : List Hist} (c : Bool) (H : Act h a) :
    Act ((c, g) :: h) (((c, g) :: h) :: h :: (next c a).map Prod.snd) := by
  intro t
  constructor
  · intro ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨[], by simp, by simp [word]⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨[(c, g)], by simp, by simp [word]⟩
    · obtain ⟨⟨v, t'⟩, h1, rfl⟩ := List.mem_map.mp ht
      obtain ⟨q, h2, h3⟩ := (H _).mp (mem_next.mp h1)
      refine ⟨(c, g) :: q ++ [(c, v)], by simp [h2], ?_⟩
      rw [word_append, List.cons_eq_append_iff.mpr (Or.inl ⟨rfl, rfl⟩)] <;>
        simp [word] at h3 ⊢
      exact h3
  · rintro ⟨q, h1, h2⟩
    rcases q with _ | ⟨x, q⟩
    · simp at h1; simp [← h1]
    · simp only [List.cons_append, List.cons.injEq] at h1
      obtain ⟨rfl, h1⟩ := h1
      rcases List.eq_nil_or_concat q with rfl | ⟨q', y, rfl⟩
      · simp at h1; simp [h1]
      · obtain ⟨d, v⟩ := y
        have h3 : c = d ∧ (word q').reverse = word q' := by
          simp only [word, List.map_cons, List.concat_eq_append, List.map_append, List.map_nil,
            List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
            List.reverse_reverse, List.cons_append, List.cons.injEq] at h2 ⊢
          obtain ⟨h2, h3⟩ := h2
          subst h2
          exact ⟨rfl, List.append_cancel_right h3⟩
        obtain ⟨rfl, h3⟩ := h3
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(v, t), ?_, rfl⟩))
        exact mem_next.mpr ((H _).mpr ⟨q', by simp [h1], h3⟩)

theorem exists_hist_split {h : Hist} : ∀ {z q : List Bool}, word h = z ++ q →
    ∃ k t, h = k ++ t ∧ word t = z ∧ word k = q := by
  intro z q e
  have e' : h.map Prod.fst = q.reverse ++ z.reverse := by
    have := congrArg List.reverse e
    simpa [word] using this
  obtain ⟨k, t, h1, h2, h3⟩ := List.map_eq_append_iff.mp e'
  exact ⟨k, t, h1, by simp [word, h3], by simp [word, h2]⟩

theorem step_value {h : Hist} {g : ℕ} {a : List Hist} (c : Bool) (hv : Val h) (hg : g = PL (word h))
    (H : Act h a) : Nat.succ (minl g (next c a)) = PL (word h ++ [c]) := by
  have hv' : Val ((c, g) :: h) := ⟨hg, hv⟩
  have key : ∀ x ∈ next c a, PL (word h ++ [c]) ≤ x.1 + 1 := by
    rintro ⟨v, t⟩ hx
    have h1 := mem_next.mp hx
    obtain ⟨q, h2, h3⟩ := (H _).mp h1
    have h4 : v = PL (word t) := (Val.append (q := q) (by rw [← h2]; exact hv)).head
    have h5 : word h ++ [c] = word t ++ ([c] ++ word q ++ [c]) := by
      rw [h2, word_append, word_cons]; simp
    have h6 := PL_append (word t) ([c] ++ word q ++ [c])
    have h7 := PL_pal (p := [c] ++ word q ++ [c]) (by simp [h3])
    rw [h5]; simp only; omega
  apply le_antisymm
  · obtain ⟨z, q, hq, e1, e2⟩ := PL_snoc_pal (w := word h ++ [c]) (by simp)
    rw [e2]
    apply Nat.succ_le_succ
    have hc : word ((c, g) :: h) = z ++ q := by rw [word_cons, e1]
    obtain ⟨k, t, h1, h2, h3⟩ := exists_hist_split hc
    have h4 : t ∈ (((c, g) :: h) :: h :: (next c a).map Prod.snd) :=
      (act_step c H t).mpr ⟨k, h1, by rw [h3, hq.2]⟩
    rcases List.mem_cons.mp h4 with rfl | h4
    · exfalso
      have h5 : k = [] := by simpa using h1
      exact hq.1 (by rw [← h3, h5]; simp [word])
    rcases List.mem_cons.mp h4 with rfl | h4
    · rw [← h2, ← hg]; exact (minl_le _ _).1
    · obtain ⟨⟨v, t'⟩, h5, rfl⟩ := List.mem_map.mp h4
      have h6 := (minl_le (next c a) g).2 _ h5
      obtain ⟨q', h7, -⟩ := (H _).mp (mem_next.mp h5)
      have h8 : v = PL (word t') := (Val.append (q := q') (by rw [← h7]; exact hv)).head
      rw [← h2]; simp only at h6 ⊢; omega
  · rcases minl_mem (next c a) g with h1 | ⟨x, hx, h1⟩
    · rw [h1, hg]; exact PL_snoc_le _ _
    · rw [h1]; exact key x hx

theorem run_eq (w : List Bool) : ∀ (h : Hist) (g : ℕ) (a : List Hist), Val h → g = PL (word h) →
    Act h a → run w h g a = PL (word h ++ w) := by
  induction w with
  | nil => intro h g a _ hg _; simpa [run] using hg
  | cons c w ih =>
    intro h g a hv hg H
    have h1 := step_value c hv hg H
    have h2 := ih ((c, g) :: h) (Nat.succ (minl g (next c a))) _ ⟨hg, hv⟩
      (by rw [word_cons]; exact h1) (act_step (g := g) c H)
    simp only [run]
    rw [h2, word_cons]; simp

/-- **The computable version is the palindromic length.** -/
theorem pl_eq (w : List Bool) : pl w = PL w := by
  have := run_eq w [] 0 [[]] trivial (by simp [word]) (by
    intro t
    constructor
    · intro h; simp at h; subst h; exact ⟨[], rfl, by simp [word]⟩
    · rintro ⟨q, h1, -⟩
      have := (List.append_eq_nil_iff.mp h1.symm).2
      simp [this])
  simpa [pl, word] using this

end PalLength
