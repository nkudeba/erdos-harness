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

end PalLength

#print axioms PalLength.theorem2
#print axioms PalLength.theorem2_eleven
