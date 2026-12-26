import Mathlib

/-!
# The shortest binary witness for the sharp palindromic-length bound

Formal version of `PROOF.md`. For `W : List Bool`, `PL W` is the least number of nonempty palindromes
whose concatenation is `W`, `P W` the largest `PL` of a prefix, `F W` the largest `PL` of a factor, and
`L n` the least length of a `W` with `P W = n` and `F W = 2 n - 1`.

Main results: `lemma1`, `pl_eq`, `theorem2`, `theorem2_eleven`, `lemma3`, `prop4`, `lemma5`, `prop6`,
`isLeast_L`, `theorem1` (`L n = 9 n - 12` for `n = 4` and `n ≥ 6`), `theorem1_all` (all `n ≥ 1`) and
`theorem1_unfolded` (the same with every definition written out).

All finite checks are run by the kernel (`decide +kernel` on computable functions proved correct here).
-/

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

/-! ## Theorem 2: the length bound -/

/-- `f 0 = 0` and `f m = ⌊m/6⌋ + ⌊(m+4)/6⌋ + 1`. -/
def f (m : ℕ) : ℕ := if m = 0 then 0 else m / 6 + (m + 4) / 6 + 1

/-- The length bound: `f`, except that `K 11 = 5`. -/
def K (m : ℕ) : ℕ := if m = 11 then 5 else f m

/-- The four words of length 11 with palindromic length 5. -/
def E : List (List Bool) :=
  [[false, false, true, false, true, true, false, false, true, false, true],
   [false, true, false, true, true, false, false, true, false, true, true],
   [true, true, false, true, false, false, true, true, false, true, false],
   [true, false, true, false, false, true, true, false, true, false, false]]

/-- `k` copies of `c`. -/
def rep (c : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => c ++ rep c k

theorem rep_length (c : List Bool) (k : ℕ) : (rep c k).length = c.length * k := by
  induction k with
  | zero => simp [rep]
  | succ k ih => simp [rep, ih]; ring

theorem rep_add (c : List Bool) (j k : ℕ) : rep c (j + k) = rep c j ++ rep c k := by
  induction j with
  | zero => simp [rep]
  | succ j ih => rw [show j + 1 + k = (j + k) + 1 by omega]; simp [rep, ih]

/-- Walk through the tree of words with root `p`: a branch ends at `stop` and at the words
accepted by `leaf`; all other words must be accepted by `node`. -/
def walk (leaf node : List Bool → Bool) (stop : List Bool) : ℕ → List Bool → Bool
  | 0, _ => false
  | n + 1, p => (p == stop) || (leaf p ||
      (node p && (walk leaf node stop n (p ++ [false]) && walk leaf node stop n (p ++ [true]))))

theorem walk_sound {leaf node : List Bool → Bool} {stop : List Bool} : ∀ (n : ℕ) (p : List Bool),
    walk leaf node stop n p = true → ∀ y : List Bool,
      (∃ s t, y = s ++ t ∧ leaf (p ++ s) = true) ∨ node (p ++ y) = true ∨
        ∃ t, p ++ y = stop ++ t := by
  intro n
  induction n with
  | zero => intro p h; simp [walk] at h
  | succ n ih =>
    intro p h y
    simp only [walk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | h | ⟨h, h0, h1⟩
    · right; right; exact ⟨y, by rw [h]⟩
    · left; exact ⟨[], y, by simp, by simpa using h⟩
    · rcases y with _ | ⟨c, y⟩
      · right; left; simpa using h
      · have hc : walk leaf node stop n (p ++ [c]) = true := by cases c <;> assumption
        rcases ih _ hc y with ⟨s, t, e, hl⟩ | hn | ⟨t, ht⟩
        · left; exact ⟨c :: s, t, by simp [e], by simpa using hl⟩
        · right; left; simpa using hn
        · right; right; exact ⟨t, by simpa using ht⟩

/-- `(l, k)` is good: a prefix of length `l` with `k` palindromes can be cut off. -/
def good (l k : ℕ) : Bool := bif k % 2 == 0 then Nat.ble (3 * k) l else Nat.ble (3 * k + 1) l

theorem good_iff {l k : ℕ} : good l k = true ↔ (k % 2 = 0 ∧ 3 * k ≤ l) ∨ (k % 2 = 1 ∧ 3 * k + 1 ≤ l) := by
  unfold good
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

theorem good_f {l k : ℕ} (hl : 1 ≤ l) (h : good l k = true) : k ≤ f l := by
  rw [good_iff] at h
  unfold f; split_ifs <;> omega

theorem good_add {l k x : ℕ} (hx : 1 ≤ x) (h : good l k = true) : k + f x ≤ f (l + x) := by
  rw [good_iff] at h
  unfold f; split_ifs <;> omega

/-- The bound with its exception. -/
def Bd (w : List Bool) : Prop := PL w ≤ f w.length ∨ w ∈ E

/-- Words are read after a fixed part of length `off + b.length`, of which the first `off`
letters are `k0` palindromes. -/
def leafK (off k0 : ℕ) (b s : List Bool) : Bool :=
  Nat.ble 1 (off + (b ++ s).length) && (good (off + (b ++ s).length) (k0 + pl (b ++ s)) &&
    E.all fun e => Nat.ble (k0 + pl (b ++ s ++ e)) (f (off + (b ++ s).length + 11)))

def nodeK (off k0 : ℕ) (b s : List Bool) : Bool :=
  Nat.ble (k0 + pl (b ++ s)) (f (off + (b ++ s).length)) || E.elem (b ++ s)

theorem E_length : ∀ e ∈ E, e.length = 11 := by decide

theorem treeK {off k0 : ℕ} {b stop start : List Bool} {n : ℕ}
    (h : walk (leafK off k0 b) (nodeK off k0 b) stop n start = true) (y : List Bool)
    (IH : ∀ w : List Bool, w.length < off + (b ++ (start ++ y)).length → Bd w) :
    k0 + PL (b ++ (start ++ y)) ≤ f (off + (b ++ (start ++ y)).length) ∨ b ++ (start ++ y) ∈ E ∨
      ∃ t, start ++ y = stop ++ t := by
  rcases walk_sound n start h y with ⟨s, t, rfl, hl⟩ | hn | ht
  · left
    simp only [leafK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, pl_eq] at hl
    obtain ⟨h1, h2, h3⟩ := hl
    have e1 : b ++ (start ++ (s ++ t)) = (b ++ (start ++ s)) ++ t := by simp
    have e2 : off + (b ++ (start ++ (s ++ t))).length
        = off + (b ++ (start ++ s)).length + t.length := by rw [e1, List.length_append]; omega
    rw [e2] at IH ⊢
    rw [e1]
    by_cases ht : t = []
    · subst ht
      have := good_f h1 h2
      simpa using this
    have hx : 1 ≤ t.length := List.length_pos_iff.mpr ht
    rcases IH t (by omega) with h4 | h4
    · have h5 := good_add hx h2
      have h6 := PL_append (b ++ (start ++ s)) t
      omega
    · rw [E_length t h4]; exact h3 t h4
  · simp only [nodeK, Bool.or_eq_true, Nat.ble_eq, pl_eq, List.elem_eq_mem, decide_eq_true_eq] at hn
    rcases hn with hn | hn
    · left; exact hn
    · right; left; exact hn
  · right; right; exact ht

/-- The period of the infinite trunk `00101110 (010110)^i`. -/
def c0 : List Bool := [false, true, false, true, true, false]
def x0 : List Bool := [false, false, true, false, true, true, true, false]

theorem PL_c0_three : PL (rep c0 3) ≤ 6 := by rw [← pl_eq]; decide +kernel

theorem PL_x0 : PL x0 = 3 := by rw [← pl_eq]; decide +kernel

theorem f_add_18 {m : ℕ} (h : 1 ≤ m) : f (m + 18) = f m + 6 := by
  unfold f; split_ifs <;> omega

theorem tree1 : walk (leafK 0 0 []) (nodeK 0 0 []) (x0 ++ rep c0 3) 40 [false] = true := by
  decide +kernel

theorem tree2 : walk (leafK 8 3 (rep c0 3)) (nodeK 8 3 (rep c0 3)) (rep c0 3) 40 [] = true := by
  decide +kernel

theorem trunkK (y : List Bool) (IH : ∀ w : List Bool, w.length < 26 + y.length → Bd w) :
    3 + PL (rep c0 3 ++ y) ≤ f (26 + y.length) := by
  induction hn : y.length using Nat.strong_induction_on generalizing y with
  | _ n ih =>
  subst hn
  have e : 8 + (rep c0 3 ++ ([] ++ y)).length = 26 + y.length := by
    simp [rep_length, c0]; omega
  rcases treeK tree2 y (by rw [e]; exact IH) with h | h | ⟨t, h⟩
  · rw [e] at h; simpa using h
  · have := E_length _ h; omega
  · simp only [List.nil_append] at h
    subst h
    have hl : (rep c0 3 ++ t).length = 18 + t.length := by simp [rep_length, c0]
    have h1 := ih t.length (by omega) t (fun w hw => IH w (by omega)) rfl
    have h2 := PL_append (rep c0 3) (rep c0 3 ++ t)
    have h3 := PL_c0_three
    have h4 := f_add_18 (m := 26 + t.length) (by omega)
    rw [hl, show 26 + (18 + t.length) = 26 + t.length + 18 by omega, h4]
    omega

theorem E_not : ∀ e ∈ E, e.map not ∈ E := by decide

theorem Bd_not {w : List Bool} (h : Bd (w.map not)) : Bd w := by
  rcases h with h | h
  · left; simpa [PL_not] using h
  · right; have := E_not _ h; rwa [not_not_map] at this

theorem Bd_false (y : List Bool) (IH : ∀ w : List Bool, w.length < (false :: y).length → Bd w) :
    Bd (false :: y) := by
  rcases treeK tree1 y (by simpa using IH) with h | h | ⟨t, h⟩
  · left; simpa using h
  · right; simpa using h
  · left
    have e : false :: y = x0 ++ (rep c0 3 ++ t) := by simpa using h
    have hl : (false :: y).length = 26 + t.length := by
      rw [e]; simp [rep_length, c0, x0]; omega
    rw [hl] at IH ⊢
    have h1 := trunkK t IH
    have h2 := PL_append x0 (rep c0 3 ++ t)
    rw [PL_x0] at h2
    rw [e]; omega

theorem Bd_all (w : List Bool) : Bd w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  subst hn
  have IH : ∀ v : List Bool, v.length < w.length → Bd v := fun v hv => ih _ hv v rfl
  rcases w with _ | ⟨c, y⟩
  · left; simp [f]
  · cases c
    · exact Bd_false y IH
    · apply Bd_not
      have := Bd_false (y.map not) (by simpa using IH)
      simpa using this

theorem PL_E (w : List Bool) (h : w ∈ E) : PL w = 5 := by
  have : ∀ v ∈ E, pl v = 5 := by decide +kernel
  rw [← pl_eq]; exact this w h

/-- **Theorem 2** (Ravsky), first half. -/
theorem theorem2 (w : List Bool) : PL w ≤ K w.length := by
  unfold K
  rcases Bd_all w with h | h
  · split_ifs with h1
    · rw [h1] at h; exact h.trans (by decide)
    · exact h
  · rw [if_pos (E_length w h), PL_E w h]

/-- **Theorem 2**, second half: the words of length 11 with palindromic length 5. -/
theorem theorem2_eleven (w : List Bool) (hw : w.length = 11) : PL w = 5 ↔ w ∈ E := by
  constructor
  · intro h
    rcases Bd_all w with h1 | h1
    · rw [hw, h] at h1; exact absurd h1 (by decide)
    · exact h1
  · exact PL_E w

theorem PL_le_f {w : List Bool} (h : w.length ≠ 11) : PL w ≤ f w.length := by
  have := theorem2 w
  unfold K at this; rwa [if_neg h] at this

/-- **Corollary**: a word with `2 a + 2` palindromes has at least `6 a + 2` letters. -/
theorem corollary_even {w : List Bool} {a : ℕ} (h : 2 * a + 2 ≤ PL w) : 6 * a + 2 ≤ w.length := by
  have k := theorem2 w
  unfold K f at k
  split_ifs at k <;> omega

/-- **Corollary**: a word with `2 a + 1` palindromes has at least `6 a` letters, if `a ≠ 2`. -/
theorem corollary_odd {w : List Bool} {a : ℕ} (ha : a ≠ 2) (h : 2 * a + 1 ≤ PL w) :
    6 * a ≤ w.length := by
  have k := theorem2 w
  unfold K f at k
  split_ifs at k <;> omega

/-- **Corollary**, `a = 2`: a word with 5 palindromes has at least 11 letters. -/
theorem corollary_five {w : List Bool} (h : 5 ≤ PL w) : 11 ≤ w.length := by
  have k := theorem2 w
  unfold K f at k
  split_ifs at k <;> omega

/-- **Lemma 2**, finite part: the cube of a rotation of `001101` or `110010` is a product of at most
six palindromes. -/
theorem lemma2 : ∀ r < 6, PL (rep ([false, false, true, true, false, true].rotate r) 3) ≤ 6 ∧
    PL (rep ([true, true, false, false, true, false].rotate r) 3) ≤ 6 := by
  simp only [← pl_eq]; decide +kernel

/-! ## `P` and `F` are attained maxima -/

theorem P_bdd (W : List Bool) : BddAbove {k | ∃ u, u <+: W ∧ k = PL u} :=
  ⟨W.length, by rintro k ⟨u, h, rfl⟩; exact (PL_le_length u).trans h.length_le⟩

theorem F_bdd (W : List Bool) : BddAbove {k | ∃ u, u <:+: W ∧ k = PL u} :=
  ⟨W.length, by rintro k ⟨u, h, rfl⟩; exact (PL_le_length u).trans h.length_le⟩

theorem le_P {u W : List Bool} (h : u <+: W) : PL u ≤ P W := le_csSup (P_bdd W) ⟨u, h, rfl⟩

theorem le_F {u W : List Bool} (h : u <:+: W) : PL u ≤ F W := le_csSup (F_bdd W) ⟨u, h, rfl⟩

theorem exists_P (W : List Bool) : ∃ u, u <+: W ∧ P W = PL u :=
  Nat.sSup_mem (s := {k | ∃ u, u <+: W ∧ k = PL u}) ⟨_, [], List.nil_prefix, rfl⟩ (P_bdd W)

theorem exists_F (W : List Bool) : ∃ u, u <:+: W ∧ F W = PL u :=
  Nat.sSup_mem (s := {k | ∃ u, u <:+: W ∧ k = PL u}) ⟨_, [], List.nil_infix, rfl⟩ (F_bdd W)

theorem P_le {W : List Bool} {n : ℕ} (h : ∀ u, u <+: W → PL u ≤ n) : P W ≤ n := by
  obtain ⟨u, hu, e⟩ := exists_P W
  rw [e]; exact h u hu

theorem F_le {W : List Bool} {n : ℕ} (h : ∀ u, u <:+: W → PL u ≤ n) : F W ≤ n := by
  obtain ⟨u, hu, e⟩ := exists_F W
  rw [e]; exact h u hu

/-! ## Section 3: the lower bound -/

/-- The splitting behind (1). -/
theorem split_W {W : List Bool} {n : ℕ} (hP : P W = n) (hF : F W = 2 * n - 1) :
    ∃ U V Z, W = U ++ V ++ Z ∧ n ≤ PL U + 1 ∧ PL V = 2 * n - 1 ∧ PL U ≤ n ∧ PL (U ++ V) ≤ n := by
  obtain ⟨V, ⟨U, Z, e⟩, h⟩ := exists_F W
  have h1 : PL U ≤ n := hP ▸ le_P ⟨V ++ Z, by rw [← e]; simp⟩
  have h2 : PL (U ++ V) ≤ n := hP ▸ le_P ⟨Z, e⟩
  have h3 := lemma1 U V
  exact ⟨U, V, Z, e.symm, by omega, by omega, h1, h2⟩

theorem lower_even {W : List Bool} {n : ℕ} (hn : 4 ≤ n) (h2 : n % 2 = 0) (h6 : n ≠ 6)
    (hP : P W = n) (hF : F W = 2 * n - 1) : 9 * n - 12 ≤ W.length := by
  obtain ⟨U, V, Z, e, hU, hV, -, -⟩ := split_W hP hF
  have hl : W.length = U.length + V.length + Z.length := by rw [e]; simp [add_assoc]
  have k1 := theorem2 U
  have k2 := theorem2 V
  unfold K f at k1 k2
  split_ifs at k1 k2 <;> omega

theorem lower_odd {W : List Bool} {n : ℕ} (hn : 5 ≤ n) (h2 : n % 2 = 1)
    (hP : P W = n) (hF : F W = 2 * n - 1) : 9 * n - 13 ≤ W.length := by
  obtain ⟨U, V, Z, e, hU, hV, -, -⟩ := split_W hP hF
  have hl : W.length = U.length + V.length + Z.length := by rw [e]; simp [add_assoc]
  have k1 := theorem2 U
  have k2 := theorem2 V
  unfold K f at k1 k2
  split_ifs at k1 k2 <;> omega

theorem lower_six {W : List Bool} (hP : P W = 6) (hF : F W = 11) : 41 ≤ W.length := by
  obtain ⟨U, V, Z, e, hU, hV, -, -⟩ := split_W hP hF
  have hl : W.length = U.length + V.length + Z.length := by rw [e]; simp [add_assoc]
  have k1 := theorem2 U
  have k2 := theorem2 V
  unfold K f at k1 k2
  split_ifs at k1 k2 <;> omega

/-- For short words, `P W ≤ n` alone gives `F W ≤ 2 n - 1`. -/
theorem F_le_of_short {W : List Bool} {n : ℕ} (hn : 4 ≤ n) (hP : P W ≤ n)
    (hl : W.length ≤ 9 * n - 9) : F W ≤ 2 * n - 1 := by
  by_contra hF
  obtain ⟨V, ⟨U, Z, e⟩, h⟩ := exists_F W
  have h1 : PL U ≤ n := (le_P ⟨V ++ Z, by rw [← e]; simp⟩).trans hP
  have h2 : PL (U ++ V) ≤ n := (le_P ⟨Z, e⟩).trans hP
  have h3 := lemma1 U V
  have hl' : W.length = U.length + V.length + Z.length := by rw [← e]; simp [add_assoc]
  have k1 := theorem2 U
  have k2 := theorem2 V
  unfold K f at k1 k2
  split_ifs at k1 k2 <;> omega

/-! ## Section 5: words of length `9 n - 12` -/

theorem rep_shift (a b : List Bool) (k : ℕ) : rep (a ++ b) k ++ a = a ++ rep (b ++ a) k := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    simp only [rep, List.append_assoc] at ih ⊢
    rw [ih]

theorem rep_reverse (c : List Bool) (k : ℕ) : (rep c k).reverse = rep c.reverse k := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    have h : rep c.reverse k ++ c.reverse = c.reverse ++ rep c.reverse k := by
      simpa using rep_shift c.reverse [] k
    simp only [rep, List.reverse_append, ih, h]

/-- `V m = 011000101 (110010)^m 110001011`. -/
def V (m : ℕ) : List Bool :=
  [false, true, true, false, false, false, true, false, true] ++
    (rep [true, true, false, false, true, false] m ++
      [true, true, false, false, false, true, false, true, true])

/-- The words of section 5: `Wn n = U V (n - 4)`. -/
def Wn (n : ℕ) : List Bool :=
  if n % 2 = 1 then
    rep [false, false, true, true, false, true] ((n - 5) / 2) ++
      [false, false, true, true, true, false, true, false, false] ++ V (n - 4)
  else
    rep [true, false, true, false, false, true] ((n - 4) / 2) ++
      [true, true, false, true, false, false] ++ V (n - 4)

/-! ### Lemma 5: the lower bound for `V m` -/

/-- No palindrome of length 6 or 7 starts here. -/
def np1 : List Bool → Bool
  | a :: b :: c :: d :: e :: f :: g :: _ =>
      !((a == f && b == e && c == d) || (a == g && b == f && c == e))
  | [a, b, c, d, e, f] => !(a == f && b == e && c == d)
  | _ => true

/-- No factor is a palindrome of length 6 or 7. -/
def np : List Bool → Bool
  | [] => true
  | a :: t => np1 (a :: t) && np t

theorem np_append (q t : List Bool) (h : np (q ++ t) = true) : np t = true := by
  induction q with
  | nil => exact h
  | cons a q ih => simp only [List.cons_append, np, Bool.and_eq_true] at h; exact ih h.2

theorem np1_six (a b c : Bool) (r : List Bool) :
    np1 (a :: b :: c :: c :: b :: a :: r) = false := by
  cases r <;> simp [np1]

theorem np1_seven (a b c d : Bool) (r : List Bool) :
    np1 (a :: b :: c :: d :: c :: b :: a :: r) = false := by
  simp [np1]

theorem np_six {q r : List Bool} (h : q.length = 6) (h1 : np (q ++ r) = true) :
    q.reverse ≠ q := by
  intro h2
  match q, h with
  | [a, b, c, d, e, f], _ =>
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq, and_true] at h2
    obtain ⟨rfl, rfl, rfl, -⟩ := h2
    simp only [List.cons_append, np, List.nil_append, np1_six, Bool.false_and] at h1
    exact absurd h1 (by decide)

theorem np_seven {q r : List Bool} (h : q.length = 7) (h1 : np (q ++ r) = true) :
    q.reverse ≠ q := by
  intro h2
  match q, h with
  | [a, b, c, d, e, f, g], _ =>
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq, and_true] at h2
    obtain ⟨rfl, rfl, rfl, -⟩ := h2
    simp only [List.cons_append, np, List.nil_append, np1_seven, Bool.false_and] at h1
    exact absurd h1 (by decide)

/-- Without palindromes of length 6 or 7 there are none longer: take letters off both ends. -/
theorem np_short : ∀ (n : ℕ) (q r : List Bool), q.length ≤ n → np (q ++ r) = true →
    q.reverse = q → q.length ≤ 5 := by
  intro n
  induction n with
  | zero => intro q r hn _ _; omega
  | succ n ih =>
    intro q r hn h1 h2
    by_contra h5
    by_cases h6 : q.length = 6
    · exact np_six h6 h1 h2
    by_cases h7 : q.length = 7
    · exact np_seven h7 h1 h2
    rcases q with _ | ⟨a, q⟩
    · simp at h5
    rcases List.eq_nil_or_concat q with rfl | ⟨s, y, rfl⟩
    · simp at h5
    rw [List.concat_eq_append] at h1 h2 hn h5 h6 h7
    simp only [List.length_cons, List.length_append, List.length_nil] at hn h5 h6 h7
    have h3 : s.reverse = s := by
      simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
        List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      exact List.append_cancel_right h2
    have h4 : np (s ++ (y :: r)) = true := by
      simp only [List.cons_append, np, Bool.and_eq_true] at h1
      simpa using h1.2
    have := ih s (y :: r) (by omega) h4 h3
    omega

/-- One step to the left in the computation of a lower bound for `PL`, when all palindromes have
length at most 5: `v i` is a bound for the word without its first `i + 1` letters. -/
theorem lb_step {a b c d e : Bool} {t : List Bool} {v v0 v1 v2 v3 v4 : ℕ}
    (hnp : np (a :: b :: c :: d :: e :: t) = true)
    (h0 : v0 ≤ PL (b :: c :: d :: e :: t)) (h1 : v1 ≤ PL (c :: d :: e :: t))
    (h2 : v2 ≤ PL (d :: e :: t)) (h3 : v3 ≤ PL (e :: t)) (h4 : v4 ≤ PL t)
    (k0 : v ≤ v0 + 1) (k1 : a = b → v ≤ v1 + 1) (k2 : a = c → v ≤ v2 + 1)
    (k3 : a = d → b = c → v ≤ v3 + 1) (k4 : a = e → b = d → v ≤ v4 + 1) :
    v ≤ PL (a :: b :: c :: d :: e :: t) := by
  obtain ⟨p, w, hp, e1, e2⟩ := PL_cons_pal (w := a :: b :: c :: d :: e :: t) (by simp)
  rw [e2]
  have h5 := np_short _ p w le_rfl (by rw [← e1]; exact hnp) hp.2
  obtain ⟨hp0, hp⟩ := hp
  match p, hp0, hp, e1, h5 with
  | [], hp0, _, _, _ => simp at hp0
  | [p1], _, hp, e1, _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    omega
  | [p1, p2], _, hp, e1, _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e1
    obtain ⟨rfl, rfl, rfl⟩ := e1
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq, and_true] at hp
    have := k1 hp.2
    omega
  | [p1, p2, p3], _, hp, e1, _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq, and_true] at hp
    have := k2 hp.2.2
    omega
  | [p1, p2, p3, p4], _, hp, e1, _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e1
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e1
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq, and_true] at hp
    have := k3 hp.2.2.2 hp.2.2.1
    omega
  | [p1, p2, p3, p4, p5], _, hp, e1, _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e1
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e1
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq, and_true] at hp
    have := k4 hp.2.2.2.2 hp.2.2.2.1
    omega
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _, _, _, h5 =>
    simp only [List.length_cons] at h5; omega

/-- Lower bounds for a word and its first four proper suffixes. -/
def Lb (t : List Bool) (v0 v1 v2 v3 v4 : ℕ) : Prop :=
  np t = true ∧ v0 ≤ PL t ∧ v1 ≤ PL (t.drop 1) ∧ v2 ≤ PL (t.drop 2) ∧ v3 ≤ PL (t.drop 3) ∧
    v4 ≤ PL (t.drop 4)

theorem Lb.step {a b c d e : Bool} {t : List Bool} {v0 v1 v2 v3 v4 : ℕ} (v : ℕ)
    (H : Lb (b :: c :: d :: e :: t) v0 v1 v2 v3 v4) (hn : np1 (a :: b :: c :: d :: e :: t) = true)
    (k0 : v ≤ v0 + 1) (k1 : a = b → v ≤ v1 + 1) (k2 : a = c → v ≤ v2 + 1)
    (k3 : a = d → b = c → v ≤ v3 + 1) (k4 : a = e → b = d → v ≤ v4 + 1) :
    Lb (a :: b :: c :: d :: e :: t) v v0 v1 v2 v3 := by
  obtain ⟨h, h0, h1, h2, h3, h4⟩ := H
  have h' : np (a :: b :: c :: d :: e :: t) = true := by
    rw [np, hn, h]; rfl
  exact ⟨h', lb_step h' h0 h1 h2 h3 h4 k0 k1 k2 k3 k4, h0, h1, h2, h3⟩

/-- The part of `V m` after its first nine letters. -/
def T (m : ℕ) : List Bool :=
  rep [true, true, false, false, true, false] m ++
    [true, true, false, false, false, true, false, true, true]

theorem T_shape (m : ℕ) : ∃ t, T (m + 1) = [true, true, false, false, true, false, true, true,
  false] ++ t := by
  cases m with
  | zero => exact ⟨[false, false, true, false, true, true], rfl⟩
  | succ m => exact ⟨[false, true, false] ++ T m, rfl⟩

theorem T_Lb (m : ℕ) : Lb (T (m + 1)) (2 * m + 6) (2 * m + 5) (2 * m + 5) (2 * m + 5)
    (2 * m + 4) := by
  induction m with
  | zero =>
    simp only [Lb, ← pl_eq]
    decide +kernel
  | succ m ih =>
    have e : T (m + 1 + 1) = [true, true, false, false, true, false] ++ T (m + 1) := rfl
    obtain ⟨t, ht⟩ := T_shape m
    rw [e]
    rw [ht] at ih ⊢
    simp only [List.cons_append, List.nil_append] at ih ⊢
    have a1 := ih.step (a := false) (2 * m + 6) (by simp [np1])
      (by omega) (by simp) (by simp) (by intros; omega) (by simp)
    have a2 := a1.step (a := true) (2 * m + 6) (by simp [np1])
      (by omega) (by simp) (by intros; omega) (by simp) (by simp)
    have a3 := a2.step (a := false) (2 * m + 7) (by simp [np1])
      (by omega) (by simp) (by intros; omega) (by simp) (by simp)
    have a4 := a3.step (a := false) (2 * m + 7) (by simp [np1])
      (by omega) (by intros; omega) (by simp) (by simp) (by simp)
    have a5 := a4.step (a := true) (2 * m + 7) (by simp [np1])
      (by omega) (by simp) (by simp) (by intros; omega) (by simp)
    have a6 := a5.step (a := true) (2 * m + 8) (by simp [np1])
      (by omega) (by intros; omega) (by simp) (by simp) (by simp)
    exact a6

/-- **Lemma 5.** -/
theorem lemma5 (m : ℕ) : 2 * m + 7 ≤ PL (V m) := by
  cases m with
  | zero => rw [← pl_eq]; decide +kernel
  | succ m =>
    have e : V (m + 1) = [false, true, true, false, false, false, true, false,
      true] ++ T (m + 1) := rfl
    have h := T_Lb m
    obtain ⟨t, ht⟩ := T_shape m
    rw [e]
    rw [ht] at h ⊢
    simp only [List.cons_append, List.nil_append] at h ⊢
    have a1 := h.step (a := true) (2 * m + 6) (by simp [np1])
      (by omega) (by intros; omega) (by intros; omega) (by simp) (by simp)
    have a2 := a1.step (a := false) (2 * m + 6) (by simp [np1])
      (by omega) (by simp) (by simp) (by simp) (by intros; omega)
    have a3 := a2.step (a := true) (2 * m + 7) (by simp [np1])
      (by omega) (by simp) (by intros; omega) (by simp) (by simp)
    have a4 := a3.step (a := false) (2 * m + 7) (by simp [np1])
      (by omega) (by simp) (by intros; omega) (by simp) (by simp)
    have a5 := a4.step (a := false) (2 * m + 8) (by simp [np1])
      (by omega) (by intros; omega) (by simp) (by simp) (by simp)
    have a6 := a5.step (a := false) (2 * m + 8) (by simp [np1])
      (by omega) (by intros; omega) (by intros; omega) (by simp) (by simp)
    have a7 := a6.step (a := true) (2 * m + 7) (by simp [np1])
      (by omega) (by simp) (by simp) (by simp) (by intros; omega)
    have a8 := a7.step (a := true) (2 * m + 8) (by simp [np1])
      (by omega) (by intros; omega) (by simp) (by simp) (by simp)
    have a9 := a8.step (a := false) (2 * m + 9) (by simp [np1])
      (by omega) (by simp) (by simp) (by intros; omega) (by simp)
    have := a9.2.1
    omega

/-! ### Upper bounds for the prefixes of `Wn n` -/

theorem prefix_bound {n : ℕ} {X R : List Bool} (hn : 4 ≤ n) (hX : X.length = 3 * n - 4)
    (hR : R.length = 3 * n - 4) (hR' : PL R ≤ n - 1) (u : List Bool)
    (hu : u <+: X ++ X.reverse ++ R) : PL u ≤ n := by
  have hK : ∀ w : List Bool, w.length ≤ 3 * n - 4 → PL w ≤ n := by
    intro w hw
    have h := theorem2 w
    unfold K f at h
    split_ifs at h <;> omega
  have hK' : ∀ w : List Bool, w.length < 3 * n - 4 → PL w ≤ n - 1 := by
    intro w hw
    have h := theorem2 w
    unfold K f at h
    split_ifs at h <;> omega
  have hZ : (X ++ X.reverse).reverse = X ++ X.reverse := by simp
  obtain ⟨s, hs⟩ := hu
  rcases List.append_eq_append_iff.mp hs with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
  · -- inside the long palindrome
    rcases List.append_eq_append_iff.mp h1 with ⟨t', h3, h4⟩ | ⟨t', h3, h4⟩
    · -- `u = X ++ t'`, `X.reverse = t' ++ t`
      by_cases h0 : t' = []
      · apply hK; rw [h3, h0]; simp [hX]
      have h5 : X = t.reverse ++ t'.reverse := by
        have := congrArg List.reverse h4; simpa using this
      have h6 : u = t.reverse ++ (t'.reverse ++ t') := by rw [h3, h5]; simp
      have h7 := PL_append t.reverse (t'.reverse ++ t')
      have h8 := PL_pal (p := t'.reverse ++ t') (by simp)
      have h9 := hK' t.reverse (by
        have := congrArg List.length h5
        have h0' : 0 < t'.length := List.length_pos_iff.mpr h0
        simp at this ⊢; omega)
      rw [h6]; omega
    · apply hK; have := congrArg List.length h3; simp at this; omega
  · -- `u = X ++ X.reverse ++ t`, `R = t ++ s`
    have h3 := PL_append (X ++ X.reverse) t
    have h4 := PL_pal hZ
    have h5 : PL t ≤ n - 1 := by
      by_cases h0 : s = []
      · rw [h0, List.append_nil] at h2; rw [← h2]; exact hR'
      · apply hK'
        have := congrArg List.length h2
        have h0' : 0 < s.length := List.length_pos_iff.mpr h0
        simp at this; omega
    rw [h1]; omega

/-! ### Even `n = 2 k + 4` -/

theorem Wn_even (k : ℕ) : Wn (2 * k + 4) =
    rep [true, false, true, false, false, true] k ++ ([true, true, false, true, false,
      false] ++ V (2 * k)) := by
  unfold Wn
  rw [if_neg (by omega), show (2 * k + 4 - 4) / 2 = k by omega, show 2 * k + 4 - 4 = 2 * k by omega]
  simp

/-- What follows the long palindrome, even case. -/
def Re (k : ℕ) : List Bool :=
  rep [true, false, false, true, false, true] k ++ [true, false, false, false, true, false, true,
    true]

theorem PL_Re : ∀ k : ℕ, PL (Re k) ≤ 2 * k + 3
  | 0 => by rw [← pl_eq]; decide +kernel
  | 1 => by rw [← pl_eq]; decide +kernel
  | 2 => by rw [← pl_eq]; decide +kernel
  | k + 3 => by
    have h1 := PL_Re k
    have h2 : PL (rep [true, false, false, true, false, true] 3) ≤ 6 := by
      rw [← pl_eq]; decide +kernel
    have h3 := PL_append (rep [true, false, false, true, false, true] 3) (Re k)
    have h4 : Re (k + 3) = rep [true, false, false, true, false, true] 3 ++ Re k := by
      unfold Re; rw [show k + 3 = 3 + k by omega, rep_add]; simp
    rw [h4]; omega

theorem Wn_even_shape (k : ℕ) : Wn (2 * k + 4) =
    (rep [true, false, true, false, false, true] k ++ [true, true, false, true, false, false,
      false, true]) ++
      (rep [true, false, true, false, false, true] k ++ [true, true, false, true, false, false,
        false, true]).reverse ++ Re k := by
  have h1 := rep_shift [true] [true, false, false, true, false] k
  simp only [List.cons_append, List.nil_append] at h1
  rw [Wn_even, V, Re, show 2 * k = k + k by omega, rep_add]
  simp only [List.reverse_append, rep_reverse, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_assoc]
  have h2 : ∀ t : List Bool, rep [true, true, false, false, true, false] k ++ (true :: t)
      = true :: (rep [true, false, false, true, false, true] k ++ t) := by
    intro t
    have := congrArg (· ++ t) h1
    simpa using this
  simp only [h2]

/-! ### Odd `n = 2 k + 5` -/

theorem Wn_odd (k : ℕ) : Wn (2 * k + 5) =
    rep [false, false, true, true, false, true] k ++
      ([false, false, true, true, true, false, true, false, false] ++ V (2 * k + 1)) := by
  unfold Wn
  rw [if_pos (by omega), show (2 * k + 5 - 5) / 2 = k by omega,
    show 2 * k + 5 - 4 = 2 * k + 1 by omega]
  simp

/-- What follows the long palindrome, odd case. -/
def Ro (k : ℕ) : List Bool :=
  [true, false] ++ (rep [true, true, false, false, true, false] k ++
    [true, true, false, false, false, true, false, true, true])

theorem Wn_odd_shape (k : ℕ) : Wn (2 * k + 5) =
    (rep [false, false, true, true, false, true] k ++
      [false, false, true, true, true, false, true, false, false, false, true]) ++
    (rep [false, false, true, true, false, true] k ++
      [false, false, true, true, true, false, true, false, false, false,
        true]).reverse ++ Ro k := by
  have h1 := rep_shift [true, true, false, false] [true, false] k
  simp only [List.cons_append, List.nil_append] at h1
  rw [Wn_odd, V, Ro, show 2 * k + 1 = k + (k + 1) by omega, rep_add]
  simp only [List.reverse_append, rep_reverse, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_assoc, rep]
  have h2 : ∀ t : List Bool, rep [true, true, false, false, true, false] k ++
        (true :: true :: false :: false :: t)
      = true :: true :: false :: false ::
        (rep [true, false, true, true, false, false] k ++ t) := by
    intro t
    have := congrArg (· ++ t) h1
    simpa using this
  rw [h2]

theorem Wn_length {n : ℕ} (hn : 4 ≤ n) (h5 : n ≠ 5) : (Wn n).length = 9 * n - 12 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show 2 * (j + 2) = 2 * j + 4 by ring, Wn_even]
    simp [V, rep_length]; omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show 2 * (j + 2) + 1 = 2 * j + 5 by ring, Wn_odd]
    simp [V, rep_length]; omega

/-- Every prefix of `Wn n` is a product of at most `n` palindromes. -/
theorem P_Wn_le {n : ℕ} (hn : 4 ≤ n) (h5 : n ≠ 5) : P (Wn n) ≤ n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show 2 * (j + 2) = 2 * j + 4 by ring, Wn_even_shape]
    refine P_le (prefix_bound (by omega) ?_ ?_ ?_)
    · simp [rep_length]; omega
    · simp [Re, rep_length]; omega
    · have := PL_Re j; omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show 2 * (j + 2) + 1 = 2 * j + 5 by ring, Wn_odd_shape]
    have hl : (Ro j).length = 6 * j + 11 := by simp [Ro, rep_length]
    refine P_le (prefix_bound (by omega) ?_ ?_ ?_)
    · simp [rep_length]; omega
    · omega
    · have := theorem2 (Ro j)
      rw [hl] at this
      unfold K f at this
      split_ifs at this <;> omega

theorem split_lower {U W : List Bool} {n : ℕ} (hn : 4 ≤ n) (hU : U.length = 3 * n - 6)
    (e : W = U ++ V (n - 4)) : n ≤ PL W ∧ 2 * n - 1 ≤ PL (V (n - 4)) := by
  have h1 := lemma1 U (V (n - 4))
  have h2 := lemma5 (n - 4)
  have h3 := theorem2 U
  rw [← e] at h1
  rw [hU] at h3
  unfold K f at h3
  split_ifs at h3 <;> omega

theorem Wn_lower {n : ℕ} (hn : 4 ≤ n) : n ≤ P (Wn n) ∧ 2 * n - 1 ≤ F (Wn n) := by
  have key : ∃ U : List Bool, U.length = 3 * n - 6 ∧ Wn n = U ++ V (n - 4) := by
    unfold Wn
    split_ifs with h
    · exact ⟨_, by simp [rep_length]; omega, rfl⟩
    · exact ⟨_, by simp [rep_length]; omega, rfl⟩
  obtain ⟨U, hU, e⟩ := key
  have h := split_lower hn hU e
  exact ⟨h.1.trans (le_P (List.prefix_refl _)),
    h.2.trans (le_F ⟨U, [], by simp [e]⟩)⟩

/-- **Proposition 6.** -/
theorem prop6 {n : ℕ} (hn : 4 ≤ n) (h5 : n ≠ 5) :
    (Wn n).length = 9 * n - 12 ∧ P (Wn n) = n ∧ F (Wn n) = 2 * n - 1 := by
  have h1 := Wn_length hn h5
  have h2 := P_Wn_le hn h5
  have h3 := Wn_lower hn
  have h4 := F_le_of_short hn h2 (by omega)
  exact ⟨h1, by omega, by omega⟩

/-! ### The value of `L` -/

/-- The lengths of the words with `P W = n` and `F W = 2 n - 1`. -/
def Lengths (n : ℕ) : Set ℕ := {m | ∃ W : List Bool, W.length = m ∧ P W = n ∧ F W = 2 * n - 1}

theorem L_eq_of_isLeast {n m : ℕ} (h : IsLeast (Lengths n) m) : L n = m := h.csInf_eq

theorem isLeast_even {n : ℕ} (h2 : n % 2 = 0) (hn : n = 4 ∨ 8 ≤ n) :
    IsLeast (Lengths n) (9 * n - 12) := by
  constructor
  · obtain ⟨a, b, c⟩ := prop6 (n := n) (by omega) (by omega)
    exact ⟨Wn n, a, b, c⟩
  · rintro m ⟨W, rfl, hP, hF⟩
    exact lower_even (by omega) h2 (by omega) hP hF

/-- **Theorem 1 for even `n`**, `n ≠ 6`. -/
theorem L_even {n : ℕ} (h2 : n % 2 = 0) (hn : n = 4 ∨ 8 ≤ n) : L n = 9 * n - 12 :=
  L_eq_of_isLeast (isLeast_even h2 hn)

/-! ## Lemma 3: the longest possible words of length `6 a + 2` -/

/-- A prefix of length `l` with fewer than `h l` palindromes may be cut off. -/
def h (l : ℕ) : ℕ :=
  2 * (l / 6) + (if l % 6 = 0 then 0 else if l % 6 = 1 ∨ l % 6 = 2 then 1 else 2)

def leafH (off k0 : ℕ) (b s : List Bool) : Bool :=
  Nat.blt (k0 + pl (b ++ s)) (h (off + (b ++ s).length)) &&
    (!((off + (b ++ s).length) % 6 == 3) ||
      E.all fun e => Nat.ble (k0 + pl (b ++ s ++ e)) (2 * ((off + (b ++ s).length + 11) / 6) + 1))

def nodeH (off k0 : ℕ) (b : List Bool) (sp : List (List Bool)) (s : List Bool) : Bool :=
  !((off + (b ++ s).length) % 6 == 2) || (off + (b ++ s).length == 2 ||
    (Nat.ble (k0 + pl (b ++ s)) (2 * ((off + (b ++ s).length) / 6) + 1) || sp.elem s))

theorem treeH {off k0 : ℕ} {b stop start : List Bool} {sp : List (List Bool)} {n : ℕ}
    (H : walk (leafH off k0 b) (nodeH off k0 b sp) stop n start = true) (y : List Bool)
    (h2 : (off + (b ++ (start ++ y)).length) % 6 = 2)
    (h3 : off + (b ++ (start ++ y)).length ≠ 2) :
    k0 + PL (b ++ (start ++ y)) ≤ 2 * ((off + (b ++ (start ++ y)).length) / 6) + 1 ∨
      start ++ y ∈ sp ∨ ∃ t, start ++ y = stop ++ t := by
  rcases walk_sound n start H y with ⟨s, t, rfl, hl⟩ | hn | ht
  · left
    simp only [leafH, Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, Nat.ble_eq, List.all_eq_true, pl_eq] at hl
    obtain ⟨h4, h5⟩ := hl
    have e1 : b ++ (start ++ (s ++ t)) = (b ++ (start ++ s)) ++ t := by simp
    have e2 : off + (b ++ (start ++ (s ++ t))).length
        = off + (b ++ (start ++ s)).length + t.length := by rw [e1, List.length_append]; omega
    rw [e2] at h2 h3 ⊢
    rw [e1]
    unfold h at h4
    by_cases ht : t ∈ E
    · rw [E_length t ht] at h2 ⊢
      rcases h5 with h5 | h5
      · omega
      · exact h5 t ht
    · have h6 : PL t ≤ f t.length := by
        rcases Bd_all t with h6 | h6
        · exact h6
        · exact absurd h6 ht
      have h7 := PL_append (b ++ (start ++ s)) t
      unfold f at h6
      split_ifs at h4 h6 <;> omega
  · simp only [nodeH, Bool.or_eq_true, Nat.ble_eq, pl_eq, List.elem_eq_mem, decide_eq_true_eq,
      Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hn
    rcases hn with hn | hn | hn | hn
    · exact absurd h2 hn
    · exact absurd hn h3
    · left; exact hn
    · right; left; exact hn
  · right; right; exact ht

def tail : List Bool := [false, false, true, false, true, true]

/-- The second word of length 20 with palindromic length 8. -/
def X20 : List Bool :=
  [false, false, true, false, true, true, false, false, true, false, true, false, true, true,
    false, false, true, false, true, true]

theorem treeH1 : walk (leafH 0 0 []) (nodeH 0 0 []
    [[false, false, true, false, true, true, false, false],
     [false, false, true, true, false, true, false, false], X20, x0 ++ tail,
     x0 ++ (rep c0 1 ++ tail), x0 ++ (rep c0 2 ++ tail)])
    (x0 ++ rep c0 3) 40 [false] = true := by
  decide +kernel

theorem treeH2 : walk (leafH 8 3 (rep c0 3)) (nodeH 8 3 (rep c0 3)
    [tail, rep c0 1 ++ tail, rep c0 2 ++ tail]) (rep c0 3) 40 [] = true := by
  decide +kernel

theorem trunkH (y : List Bool) (h2 : (26 + y.length) % 6 = 2) :
    3 + PL (rep c0 3 ++ y) ≤ 2 * ((26 + y.length) / 6) + 1 ∨ ∃ j, y = rep c0 j ++ tail := by
  induction hn : y.length using Nat.strong_induction_on generalizing y with
  | _ n ih =>
  subst hn
  have e : 8 + (rep c0 3 ++ ([] ++ y)).length = 26 + y.length := by
    simp [rep_length, c0]; omega
  rcases treeH treeH2 y (by rw [e]; exact h2) (by omega) with h | h | ⟨t, h⟩
  · left; rw [e] at h; simpa using h
  · right
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact ⟨0, by simpa [rep] using h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · simp only [List.nil_append] at h
    subst h
    have hl : (rep c0 3 ++ t).length = 18 + t.length := by simp [rep_length, c0]
    rw [hl] at h2
    rcases ih t.length (by omega) t (by omega) rfl with h1 | ⟨j, h1⟩
    · left
      have h2 := PL_append (rep c0 3) (rep c0 3 ++ t)
      have h3 := PL_c0_three
      rw [hl]
      omega
    · right
      exact ⟨3 + j, by rw [rep_add, h1]; simp⟩

/-- `Ua a = 00101 (110010)^(a-2) 110001011`. -/
def Ua (a : ℕ) : List Bool :=
  [false, false, true, false, true] ++
    (rep [true, true, false, false, true, false] (a - 2) ++
      [true, true, false, false, false, true, false, true, true])

theorem Ua_eq (j : ℕ) : Ua (j + 2) = x0 ++ (rep c0 j ++ tail) := by
  have h1 := rep_shift [true, true, false] [false, true, false] j
  have h2 := congrArg (· ++ tail) h1
  simp only [List.cons_append, List.nil_append, List.append_assoc, tail] at h2
  simp only [Ua, Nat.add_sub_cancel, List.cons_append, List.nil_append, x0, tail, c0]
  rw [h2]

theorem Ua_length {a : ℕ} (ha : 2 ≤ a) : (Ua a).length = 6 * a + 2 := by
  simp [Ua, rep_length]; omega

theorem lemma3_false (y : List Bool) {a : ℕ} (ha : 2 ≤ a) (hl : (false :: y).length = 6 * a + 2)
    (h1 : 2 * a + 2 ≤ PL (false :: y)) :
    false :: y = Ua a ∨ (a = 3 ∧ false :: y = X20) := by
  have key : ∀ j, false :: y = x0 ++ (rep c0 j ++ tail) → false :: y = Ua a := by
    intro j e
    have h2 : (false :: y).length = 6 * j + 14 := by
      rw [e]; simp [x0, tail, rep_length, c0]
    have h3 : a = j + 2 := by omega
    rw [h3, Ua_eq, e]
  rcases treeH treeH1 y (by simp at hl ⊢; omega) (by simp at hl ⊢; omega) with h | h | ⟨t, h⟩
  · exfalso
    have e : 0 + ([] ++ ([false] ++ y)).length = 6 * a + 2 := by simpa using hl
    rw [e] at h
    simp only [List.nil_append, List.cons_append] at h
    omega
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · rw [h] at hl; simp at hl; omega
    · rw [h] at hl; simp at hl; omega
    · right
      refine ⟨?_, h⟩
      rw [h] at hl; simp [X20] at hl; omega
    · left; exact key 0 (by simpa [rep] using h)
    · left; exact key 1 h
    · left; exact key 2 h
  · left
    have e : false :: y = x0 ++ (rep c0 3 ++ t) := by simpa using h
    have h2 : (false :: y).length = 26 + t.length := by
      rw [e]; simp [rep_length, c0, x0]; omega
    rcases trunkH t (by omega) with h3 | ⟨j, h3⟩
    · exfalso
      have h4 := PL_append x0 (rep c0 3 ++ t)
      rw [PL_x0, ← e] at h4
      omega
    · exact key (3 + j) (by rw [e, h3, rep_add]; simp)

/-- **Lemma 3.** -/
theorem lemma3 {w : List Bool} {a : ℕ} (ha : 2 ≤ a) (hl : w.length = 6 * a + 2)
    (h1 : PL w = 2 * a + 2) :
    (w = Ua a ∨ (a = 3 ∧ w = X20)) ∨ (w.map not = Ua a ∨ (a = 3 ∧ w.map not = X20)) := by
  rcases w with _ | ⟨c, y⟩
  · simp at hl
  · cases c
    · left; exact lemma3_false y ha hl h1.ge
    · right
      have e : (true :: y).map not = false :: y.map not := rfl
      rw [e]
      refine lemma3_false _ ha (by simpa using hl) ?_
      rw [← e, PL_not]; exact h1.ge

/-! ## Section 4: length `9 n - 13` is impossible for odd `n ≥ 7` -/

/-- A shortest factorisation of `U V` has a cut after `U`, or a palindrome crosses. -/
theorem crossing (U V : List Bool) : PL U + PL V ≤ PL (U ++ V) ∨
    ∃ U1 U2 V1 V2, U = U1 ++ U2 ∧ V = V1 ++ V2 ∧ U2 ≠ [] ∧ V1 ≠ [] ∧
      (U2 ++ V1).reverse = U2 ++ V1 ∧ PL U1 + 1 + PL V2 ≤ PL (U ++ V) := by
  induction hn : U.length using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  subst hn
  by_cases hU : U = []
  · left; simp [hU]
  obtain ⟨p, v, hp, e1, e2⟩ := PL_cons_pal (w := U ++ V) (by simp [hU])
  have hpl : 0 < p.length := List.length_pos_iff.mpr hp.1
  have cut : ∀ x, U = p ++ x → v = x ++ V → PL U + PL V ≤ PL (U ++ V) ∨
    ∃ U1 U2 V1 V2, U = U1 ++ U2 ∧ V = V1 ++ V2 ∧ U2 ≠ [] ∧ V1 ≠ [] ∧
      (U2 ++ V1).reverse = U2 ++ V1 ∧ PL U1 + 1 + PL V2 ≤ PL (U ++ V) := by
    intro x h1 h2
    have h4 := PL_pal hp.2
    rcases ih x.length (by rw [h1]; simp; omega) x rfl with h3 | ⟨U1, U2, V1, V2, a1, a2, a3, a4,
      a5, a6⟩
    · left
      have h5 := PL_append p x
      rw [← h1] at h5
      rw [e2, h2]; omega
    · right
      refine ⟨p ++ U1, U2, V1, V2, by rw [h1, a1]; simp, a2, a3, a4, a5, ?_⟩
      have h5 := PL_append p U1
      rw [e2, h2]; omega
  rcases List.append_eq_append_iff.mp e1 with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
  · -- `p = U ++ x`, `V = x ++ v`
    by_cases hx : x = []
    · subst hx
      exact cut [] (by simpa using h1.symm) (by simpa using h2.symm)
    · right
      exact ⟨[], U, x, v, rfl, h2, hU, hx, by rw [← h1]; exact hp.2, by rw [e2]; simp; omega⟩
  · exact cut x h1 h2

theorem PL_le_of_length {w : List Bool} {m k : ℕ} (hw : w.length ≤ m) (h5 : 5 ≤ k)
    (hk : f m ≤ k) : PL w ≤ k := by
  have h1 := theorem2 w
  unfold K f at h1
  unfold f at hk
  split_ifs at h1 hk <;> omega

/-- `Q = 100111010 (001101)^j 001110`, without its first nine letters. -/
theorem PL_Q : ∀ j : ℕ, PL (rep [false, false, true, true, false, true] j ++
    [false, false, true, true, true, false]) ≤ 2 * j + 2
  | 0 => by rw [← pl_eq]; decide +kernel
  | 1 => by rw [← pl_eq]; decide +kernel
  | 2 => by rw [← pl_eq]; decide +kernel
  | j + 3 => by
    have h1 := PL_Q j
    have h2 : PL (rep [false, false, true, true, false, true] 3) ≤ 6 := by
      rw [← pl_eq]; decide +kernel
    have h3 := PL_append (rep [false, false, true, true, false, true] 3)
      (rep [false, false, true, true, false, true] j ++ [false, false, true, true, true, false])
    rw [show j + 3 = 3 + j by omega, rep_add, List.append_assoc]
    omega

theorem zeros (w : List Bool) : (∃ m, w = List.replicate m false) ∨
    ∃ t R, w = List.replicate t false ++ true :: R := by
  induction w with
  | nil => left; exact ⟨0, rfl⟩
  | cons c w ih =>
    cases c
    · rcases ih with ⟨m, h⟩ | ⟨t, R, h⟩
      · left; exact ⟨m + 1, by rw [h]; rfl⟩
      · right; exact ⟨t + 1, R, by rw [h]; rfl⟩
    · right; exact ⟨0, w, rfl⟩

/-- `U.reverse` for `U = Ua (j + 2)`. -/
theorem Ua_reverse (j : ℕ) : (Ua (j + 2)).reverse =
    [true, true, false, true, false] ++ (rep [false, false, true, true, false, true] j ++
      [false, false, true, true, true, false, true, false, false]) := by
  have h1 := rep_shift [false, false, true, true] [false, true] j
  have h2 := congrArg (· ++ [true, false, true, false, false]) h1
  simp only [List.cons_append, List.nil_append, List.append_assoc] at h2
  simp only [Ua, Nat.add_sub_cancel, List.reverse_append, rep_reverse, List.reverse_cons,
    List.reverse_nil, List.cons_append, List.nil_append, List.append_assoc]
  rw [h2]

/-- Steps 5 to 7 of Proposition 4. -/
theorem core {a : ℕ} (ha : 2 ≤ a) {U y V2 : List Bool} (hU : U = Ua a ∨ (a = 3 ∧ U = X20))
    (hy : y.length = 4) (hp : y.reverse = y) (h2 : V2.length = 6 * a + 6) :
    PL (y ++ U.reverse ++ V2) ≤ 4 * a + 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 2 := ⟨a - 2, by omega⟩
  -- `U.reverse` starts with 110
  obtain ⟨Y, hY, hYl⟩ : ∃ Y, U.reverse = [true, true, false] ++ Y ∧ Y.length = 6 * j + 11 := by
    rcases hU with rfl | ⟨h3, rfl⟩
    · refine ⟨[true, false] ++ (rep [false, false, true, true, false, true] j ++
        [false, false, true, true, true, false, true, false, false]), by rw [Ua_reverse]; rfl, ?_⟩
      simp [rep_length]
    · exact ⟨[true, false, false, true, true, false, true, false, true, false, false, true, true,
      false, true, false, false], rfl, by simp; omega⟩
  match y, hy with
  | [y1, y2, y3, y4], _ =>
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq, and_true] at hp
  obtain ⟨rfl, rfl, -, -⟩ := hp
  cases y4 <;> cases y3
  · -- 0000
    have e : [false, false, false, false] ++ U.reverse ++ V2 =
        [false, false, false] ++ ([false, true, true, false] ++ (Y ++ V2)) := by rw [hY]; simp
    rw [e]
    have k1 := PL_append [false, false, false] ([false, true, true, false] ++ (Y ++ V2))
    have k2 := PL_append [false, true, true, false] (Y ++ V2)
    have k3 := PL_pal (p := [false, false, false]) rfl
    have k4 := PL_pal (p := [false, true, true, false]) rfl
    have k5 : PL (Y ++ V2) ≤ 4 * j + 10 :=
      PL_le_of_length (m := 12 * j + 29) (by simp; omega) (by omega)
        (by unfold f; split_ifs <;> omega)
    omega
  · -- 0110
    have e : [false, true, true, false] ++ U.reverse ++ V2 =
        [false, true, true, false, true, true, false] ++ (Y ++ V2) := by rw [hY]; simp
    rw [e]
    have k2 := PL_append [false, true, true, false, true, true, false] (Y ++ V2)
    have k4 := PL_pal (p := [false, true, true, false, true, true, false]) rfl
    have k5 : PL (Y ++ V2) ≤ 4 * j + 10 :=
      PL_le_of_length (m := 12 * j + 29) (by simp; omega) (by omega)
        (by unfold f; split_ifs <;> omega)
    omega
  · -- 1001
    rcases hU with rfl | ⟨h3, rfl⟩
    · rw [Ua_reverse]
      have q1 : PL [true, false, false, true, true, true, false, true, false] ≤ 3 := by
        rw [← pl_eq]; decide +kernel
      have q2 := PL_Q j
      rcases zeros V2 with ⟨m, hm⟩ | ⟨t, R, hR⟩
      · have e : [true, false, false, true] ++ ([true, true, false, true, false] ++
            (rep [false, false, true, true, false, true] j ++
              [false, false, true, true, true, false, true, false, false])) ++ V2 =
            [true, false, false, true, true, true, false, true, false] ++
              ((rep [false, false, true, true, false, true] j ++
                [false, false, true, true, true, false]) ++
              ([true] ++ List.replicate (m + 2) false)) := by
          rw [hm]; simp [List.replicate_succ]
        rw [e]
        have k1 := PL_append [true, false, false, true, true, true, false, true, false]
              ((rep [false, false, true, true, false, true] j ++
                [false, false, true, true, true, false]) ++
              ([true] ++ List.replicate (m + 2) false))
        have k2 := PL_append (rep [false, false, true, true, false, true] j ++
                [false, false, true, true, true, false])
              ([true] ++ List.replicate (m + 2) false)
        have k3 := PL_append [true] (List.replicate (m + 2) false)
        have k4 := PL_pal (p := [true]) rfl
        have k5 := PL_pal (p := List.replicate (m + 2) false) (by simp)
        omega
      · have e : [true, false, false, true] ++ ([true, true, false, true, false] ++
            (rep [false, false, true, true, false, true] j ++
              [false, false, true, true, true, false, true, false, false])) ++ V2 =
            [true, false, false, true, true, true, false, true, false] ++
              ((rep [false, false, true, true, false, true] j ++
                [false, false, true, true, true, false]) ++
              (([true] ++ List.replicate (t + 2) false ++ [true]) ++ R)) := by
          rw [hR]; simp [List.replicate_succ]
        rw [e]
        have k1 := PL_append [true, false, false, true, true, true, false, true, false]
              ((rep [false, false, true, true, false, true] j ++
                [false, false, true, true, true, false]) ++
              (([true] ++ List.replicate (t + 2) false ++ [true]) ++ R))
        have k2 := PL_append (rep [false, false, true, true, false, true] j ++
                [false, false, true, true, true, false])
              (([true] ++ List.replicate (t + 2) false ++ [true]) ++ R)
        have k3 := PL_append ([true] ++ List.replicate (t + 2) false ++ [true]) R
        have k4 := PL_pal (p := [true] ++ List.replicate (t + 2) false ++ [true]) (by simp)
        have k5 : PL R ≤ 2 * j + 6 :=
          PL_le_of_length (m := 6 * j + 17)
            (by have := congrArg List.length hR; simp at this; omega) (by omega)
            (by unfold f; split_ifs <;> omega)
        omega
    · -- the extra word
      obtain rfl : j = 1 := by omega
      have e : [true, false, false, true] ++ X20.reverse ++ V2 =
          [true, false, false, true, true, true, false, true, false, false, true, true, false] ++
            ([true, false, true, false, false, true, true, false, true, false, false] ++ V2) := by
        simp [X20]
      rw [e]
      have k1 := PL_append [true, false, false, true, true, true, false, true, false, false,
        true, true, false]
            ([true, false, true, false, false, true, true, false, true, false, false] ++ V2)
      have k2 : PL [true, false, false, true, true, true, false, true, false, false, true, true,
        false] ≤ 4 := by
        rw [← pl_eq]; decide +kernel
      have k3 : PL ([true, false, true, false, false, true, true, false, true, false,
        false] ++ V2) ≤ 12 :=
        PL_le_of_length (m := 35) (by simp; omega) (by omega) (by decide)
      omega
  · -- 1111
    have e : [true, true, true, true] ++ U.reverse ++ V2 =
        [true, true, true, true, true, true] ++ ([false] ++ (Y ++ V2)) := by rw [hY]; simp
    rw [e]
    have k2 := PL_append [true, true, true, true, true, true] ([false] ++ (Y ++ V2))
    have k4 := PL_pal (p := [true, true, true, true, true, true]) rfl
    have k5 : PL ([false] ++ (Y ++ V2)) ≤ 4 * j + 11 :=
      PL_le_of_length (m := 12 * j + 30) (by simp; omega) (by omega)
        (by unfold f; split_ifs <;> omega)
    omega

/-- **Proposition 4**, with `n = 2 a + 3`. -/
theorem prop4 {a : ℕ} (ha : 2 ≤ a) {U V : List Bool} (hU : U.length = 6 * a + 2)
    (hV : V.length = 12 * a + 12) (pU : 2 * a + 2 ≤ PL U) (pV : PL V = 4 * a + 5) :
    2 * a + 4 ≤ PL (U ++ V) := by
  by_contra hr
  have pU' : PL U ≤ 2 * a + 2 :=
    PL_le_of_length hU.le (by omega) (by unfold f; split_ifs <;> omega)
  rcases crossing U V with h | ⟨U1, U2, V1, V2, e1, e2, n1, n2, hp, h⟩
  · omega
  have l1 : U.length = U1.length + U2.length := by rw [e1]; simp
  have l2 : V.length = V1.length + V2.length := by rw [e2]; simp
  have s1 := PL_append U1 U2
  have s2 := PL_append V1 V2
  rw [← e1] at s1
  rw [← e2] at s2
  have s3 : PL U2 ≤ 2 * a + 2 :=
    PL_le_of_length (m := 6 * a + 2) (by omega) (by omega) (by unfold f; split_ifs <;> omega)
  -- `V1` is long
  have s4 : 6 * a + 6 ≤ V1.length := by
    by_contra hc
    have : PL V1 ≤ 2 * a + 2 :=
      PL_le_of_length (m := 6 * a + 5) (by omega) (by omega) (by unfold f; split_ifs <;> omega)
    omega
  -- `V1 = y ++ U2.reverse`
  obtain ⟨y, e3, hy⟩ : ∃ y, V1 = y ++ U2.reverse ∧ y.reverse = y := by
    have hp' : V1.reverse ++ U2.reverse = U2 ++ V1 := by rw [← hp]; simp
    rcases List.append_eq_append_iff.mp hp' with ⟨x, x1, x2⟩ | ⟨x, x1, x2⟩
    · have := congrArg List.length x1
      simp at this; omega
    · refine ⟨x, x2, ?_⟩
      have h3 : V1 = x.reverse ++ U2.reverse := by
        have := congrArg List.reverse x1; simpa using this
      exact List.append_cancel_right (h3.symm.trans x2)
  have s5 := PL_append y U2.reverse
  rw [← e3, PL_reverse] at s5
  have s6 := PL_pal hy
  have s7 : 2 * a + 2 ≤ PL U2 := by omega
  have s8 : 6 * a + 2 ≤ U2.length := by
    by_contra hc
    have : PL U2 ≤ 2 * a + 1 :=
      PL_le_of_length (m := 6 * a + 1) (by omega) (by omega) (by unfold f; split_ifs <;> omega)
    omega
  have e4 : U1 = [] := List.length_eq_zero_iff.mp (by omega)
  have e5 : U2 = U := by rw [e1, e4]; simp
  subst e5
  have l3 : V1.length = y.length + U2.length := by rw [e3]; simp
  have e6 : V = y ++ U2.reverse ++ V2 := by rw [e2, e3]
  have l4 : y.length = 4 := by
    by_contra hc
    have h1 := PL_append y (U2.reverse ++ V2)
    have h2 : PL (U2.reverse ++ V2) ≤ 4 * a + 3 :=
      PL_le_of_length (m := 12 * a + 7) (by simp; omega) (by omega)
        (by unfold f; split_ifs <;> omega)
    rw [← List.append_assoc, ← e6] at h1
    omega
  have l5 : V2.length = 6 * a + 6 := by omega
  rcases lemma3 ha hU (by omega) with h1 | h1
  · have := core ha h1 l4 hy l5
    rw [← e6] at this; omega
  · have := core ha h1 (y := y.map not) (V2 := V2.map not) (by simpa using l4)
      (by rw [← List.map_reverse, hy]) (by simpa using l5)
    rw [← List.map_reverse, ← List.map_append, ← List.map_append, ← e6, PL_not] at this
    omega

theorem lower_odd' {W : List Bool} {n : ℕ} (hn : 7 ≤ n) (h2 : n % 2 = 1)
    (hP : P W = n) (hF : F W = 2 * n - 1) : 9 * n - 12 ≤ W.length := by
  by_contra hc
  obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a + 3 := ⟨(n - 3) / 2, by omega⟩
  obtain ⟨U, V, Z, e, hU, hV, -, hUV⟩ := split_W hP hF
  have hl : W.length = U.length + V.length + Z.length := by rw [e]; simp [add_assoc]
  have l1 : 6 * a + 2 ≤ U.length := by
    have k1 := theorem2 U
    unfold K f at k1
    split_ifs at k1 <;> omega
  have l2 : 12 * a + 12 ≤ V.length := by
    have k1 := theorem2 V
    unfold K f at k1
    split_ifs at k1 <;> omega
  have := prop4 (a := a) (by omega) (U := U) (V := V) (by omega) (by omega) (by omega) (by omega)
  omega

/-! ## The case `n = 6` -/

/-- Cut off `v` if it cannot lead to a word of length 30 with palindromic length 11, or if
`u v` needs more than 6 palindromes. -/
def leaf6 (u v : List Bool) : Bool :=
  Nat.ble (pl v + K (30 - v.length)) 10 || Nat.ble 7 (pl (u ++ v))

def node6 (v : List Bool) : Bool := Nat.blt v.length 30

theorem tree6a : walk (leaf6 [false, false, true, false, true, true, false, false, true, false,
  true]) node6
    (List.replicate 31 false) 40 [] = true := by
  decide +kernel

theorem tree6b : walk (leaf6 [false, true, false, true, true, false, false, true, false, true,
  true]) node6
    (List.replicate 31 false) 40 [] = true := by
  decide +kernel

theorem six_aux {u : List Bool} (H : walk (leaf6 u) node6 (List.replicate 31 false) 40 [] = true)
    {V : List Bool} (hl : V.length = 30) (hV : PL V = 11) : ∃ v, v <+: V ∧ 7 ≤ PL (u ++ v) := by
  rcases walk_sound 40 [] H V with ⟨s, t, rfl, h⟩ | h | ⟨t, h⟩
  · simp only [leaf6, List.nil_append, Bool.or_eq_true, Nat.ble_eq, pl_eq] at h
    rcases h with h | h
    · exfalso
      have h1 := PL_append s t
      have h2 := theorem2 t
      have h3 : 30 - s.length = t.length := by simp at hl; omega
      rw [h3] at h; omega
    · exact ⟨s, by simp, h⟩
  · simp [node6, hl] at h
  · have := congrArg List.length h
    simp at this; omega

theorem lower_six' {W : List Bool} (hP : P W = 6) (hF : F W = 11) : 42 ≤ W.length := by
  by_contra hc
  obtain ⟨U, V, Z, e, hU, hV, -, -⟩ := split_W (n := 6) hP hF
  have hl : W.length = U.length + V.length + Z.length := by rw [e]; simp [add_assoc]
  have l1 : 11 ≤ U.length := by
    have k1 := theorem2 U
    unfold K f at k1
    split_ifs at k1 <;> omega
  have l2 : 30 ≤ V.length := by
    have k1 := theorem2 V
    unfold K f at k1
    split_ifs at k1 <;> omega
  have l3 : U.length = 11 := by omega
  have l4 : V.length = 30 := by omega
  have pU : PL U = 5 := by
    have k1 := theorem2 U
    rw [l3] at k1
    have : K 11 = 5 := rfl
    omega
  have hVl : PL V = 11 := by omega
  have hno : ∀ v, v <+: V → PL (U ++ v) ≤ 6 := by
    rintro v ⟨t, ht⟩
    rw [← hP]
    exact le_P ⟨t ++ Z, by rw [e, ← ht]; simp⟩
  have hno' : ∀ v, v <+: V.map not → PL (U.map not ++ v) ≤ 6 := by
    rintro v ⟨t, ht⟩
    have h1 := hno (v.map not) ⟨t.map not, by rw [← List.map_append, ht, not_not_map]⟩
    rw [← PL_not, List.map_append, not_not_map] at h1
    exact h1
  have hm := (theorem2_eleven U l3).mp pU
  simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · obtain ⟨v, h1, h2⟩ := six_aux tree6a l4 hVl
    have := hno v h1; omega
  · obtain ⟨v, h1, h2⟩ := six_aux tree6b l4 hVl
    have := hno v h1; omega
  · obtain ⟨v, h1, h2⟩ := six_aux tree6a (V := V.map not) (by simpa using l4) (by rw [PL_not, hVl])
    have := hno' v h1
    simp only [List.map_cons, List.map_nil, Bool.not_true, Bool.not_false] at this
    omega
  · obtain ⟨v, h1, h2⟩ := six_aux tree6b (V := V.map not) (by simpa using l4) (by rw [PL_not, hVl])
    have := hno' v h1
    simp only [List.map_cons, List.map_nil, Bool.not_true, Bool.not_false] at this
    omega

/-! ## Theorem 1 -/

/-- **Theorem 1**: for `n = 4` and all `n ≥ 6`, `9 n - 12` is the least length of a binary word
with `P W = n` and `F W = 2 n - 1`. -/
theorem isLeast_L {n : ℕ} (hn : n = 4 ∨ 6 ≤ n) :
    IsLeast {m | ∃ W : List Bool, W.length = m ∧ P W = n ∧ F W = 2 * n - 1} (9 * n - 12) := by
  constructor
  · obtain ⟨a, b, c⟩ := prop6 (n := n) (by omega) (by omega)
    exact ⟨Wn n, a, b, c⟩
  · rintro m ⟨W, rfl, hP, hF⟩
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · by_cases h6 : n = 6
      · subst h6; exact lower_six' hP hF
      · exact lower_even (by omega) h2 h6 hP hF
    · exact lower_odd' (by omega) h2 hP hF

/-- **Theorem 1**: `L n = 9 n - 12` for `n = 4` and all `n ≥ 6`. -/
theorem theorem1 {n : ℕ} (hn : n = 4 ∨ 6 ≤ n) : L n = 9 * n - 12 :=
  (isLeast_L hn).csInf_eq

/-! ## Computable versions of `P` and `F`, and the small cases -/

/-- The largest entry of a list, 0 for the empty list. -/
def maxl : List ℕ → ℕ
  | [] => 0
  | a :: l => max a (maxl l)

theorem le_maxl {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ maxl l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem maxl_le {n : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a ≤ n) : maxl l ≤ n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    exact max_le (h b (by simp)) (ih fun a ha => h a (by simp [ha]))

/-- Computable `P`. -/
def Pc (W : List Bool) : ℕ := maxl (W.inits.map pl)

/-- Computable `F`. -/
def Fc (W : List Bool) : ℕ := maxl (W.tails.map Pc)

theorem P_eq (W : List Bool) : P W = Pc W := by
  apply le_antisymm
  · refine P_le fun u hu => ?_
    rw [← pl_eq]
    exact le_maxl (List.mem_map.mpr ⟨u, (List.mem_inits _ _).mpr hu, rfl⟩)
  · refine maxl_le fun a ha => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    rw [pl_eq]; exact le_P ((List.mem_inits _ _).mp hu)

theorem F_eq (W : List Bool) : F W = Fc W := by
  apply le_antisymm
  · refine F_le fun u hu => ?_
    obtain ⟨t, h1, h2⟩ := List.infix_iff_prefix_suffix.mp hu
    refine (le_P h1).trans ?_
    rw [P_eq]
    exact le_maxl (List.mem_map.mpr ⟨t, (List.mem_tails _ _).mpr h2, rfl⟩)
  · refine maxl_le fun a ha => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    rw [← P_eq]
    refine P_le fun u hu => le_F ?_
    exact List.infix_iff_prefix_suffix.mpr ⟨t, hu, (List.mem_tails _ _).mp ht⟩

theorem isLeast_one : IsLeast (Lengths 1) 1 := by
  constructor
  · exact ⟨[false], rfl, by rw [P_eq]; decide +kernel, by rw [F_eq]; decide +kernel⟩
  · rintro m ⟨W, rfl, hP, -⟩
    by_contra h
    have : W = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    rw [P_eq] at hP; revert hP; decide

theorem isLeast_two : IsLeast (Lengths 2) 7 := by
  constructor
  · exact ⟨[false, false, true, false, false, true, true], rfl, by rw [P_eq]; decide +kernel,
    by rw [F_eq]; decide +kernel⟩
  · rintro m ⟨W, rfl, hP, hF⟩
    obtain ⟨U, V, Z, e, hU, hV, -, -⟩ := split_W hP hF
    have hl : W.length = U.length + V.length + Z.length := by rw [e]; simp [add_assoc]
    have k1 := theorem2 U
    have k2 := theorem2 V
    unfold K f at k1 k2
    split_ifs at k1 k2 <;> omega

theorem thirteen : ∀ a b : Bool, a ≠ b → ∀ V ∈ E, 4 ≤ Pc ([a, b] ++ V) := by decide +kernel

theorem isLeast_three : IsLeast (Lengths 3) 14 := by
  constructor
  · exact ⟨[false, true, true, false, true, false, true, true, false, false, true, false, true,
    true], rfl, by rw [P_eq]; decide +kernel, by rw [F_eq]; decide +kernel⟩
  · rintro m ⟨W, rfl, hP, hF⟩
    by_contra hc
    obtain ⟨U, V, Z, e, hU, hV, -, -⟩ := split_W hP hF
    have hl : W.length = U.length + V.length + Z.length := by rw [e]; simp [add_assoc]
    have k1 := PL_le_length U
    have l2 : 11 ≤ V.length := by
      have k2 := theorem2 V
      unfold K f at k2
      split_ifs at k2 <;> omega
    have hZ : Z = [] := List.length_eq_zero_iff.mp (by omega)
    have hVE := (theorem2_eleven V (by omega)).mp hV
    match U, (show U.length = 2 by omega) with
    | [a, b], _ =>
      have hab : a ≠ b := by
        rintro rfl
        have := PL_pal (p := [a, a]) rfl
        omega
      have := thirteen a b hab V hVE
      rw [← P_eq] at this
      rw [e, hZ, List.append_nil] at hP
      omega

theorem isLeast_five : IsLeast (Lengths 5) 32 := by
  constructor
  · exact ⟨[false, false, true, false, true, true, false, false, true, false, true, false, false,
    true, true, false, true, false, false, false, true, true, false, true, false, false, true,
      true, false, true, false, false], rfl, by rw [P_eq]; decide +kernel,
      by rw [F_eq]; decide +kernel⟩
  · rintro m ⟨W, rfl, hP, hF⟩
    exact lower_odd le_rfl rfl hP hF

/-- **Theorem 1, all `n ≥ 1`.** -/
theorem theorem1_all {n : ℕ} (hn : 1 ≤ n) : L n =
    if n = 1 then 1 else if n = 2 then 7 else if n = 3 then 14 else if n = 5 then 32
    else 9 * n - 12 := by
  split_ifs with h1 h2 h3 h5
  · subst h1; exact L_eq_of_isLeast isLeast_one
  · subst h2; exact L_eq_of_isLeast isLeast_two
  · subst h3; exact L_eq_of_isLeast isLeast_three
  · subst h5; exact L_eq_of_isLeast isLeast_five
  · exact theorem1 (by omega)

/-- `theorem1` with every definition written out. -/
theorem theorem1_unfolded (n : ℕ) (hn : n = 4 ∨ 6 ≤ n) :
    let pal : List Bool → Prop := fun p => p ≠ [] ∧ p.reverse = p
    let PLen : List Bool → ℕ := fun w => sInf {k | ∃ ps : List (List Bool),
      ps.length = k ∧ (∀ p ∈ ps, pal p) ∧ ps.flatten = w}
    sInf {m | ∃ W : List Bool, W.length = m ∧
      sSup {k | ∃ u, u <+: W ∧ k = PLen u} = n ∧
      sSup {k | ∃ u, u <:+: W ∧ k = PLen u} = 2 * n - 1} = 9 * n - 12 :=
  theorem1 hn

end PalLength

#print axioms PalLength.theorem2
#print axioms PalLength.theorem2_eleven
#print axioms PalLength.lower_even
#print axioms PalLength.lower_odd
#print axioms PalLength.isLeast_even
#print axioms PalLength.L_even
#print axioms PalLength.lemma3
#print axioms PalLength.isLeast_L
#print axioms PalLength.theorem1
#print axioms PalLength.theorem1_all
#print axioms PalLength.theorem1_unfolded
