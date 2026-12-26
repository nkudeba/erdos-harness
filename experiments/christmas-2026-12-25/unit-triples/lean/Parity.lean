import Mathlib

/-! Lemma 1 of NOTES.md: if y*z = x*(y+z) (i.e. 1/y + 1/z = 1/x), at most one of x, y, z is odd.
No order hypothesis is needed: every case is a contradiction modulo 2. -/

theorem reciprocal_triple_at_most_one_odd (x y z : ℕ) (h : y * z = x * (y + z)) :
    ¬ (x % 2 = 1 ∧ y % 2 = 1) ∧ ¬ (x % 2 = 1 ∧ z % 2 = 1) ∧ ¬ (y % 2 = 1 ∧ z % 2 = 1) := by
  have key : ∀ a b c : ZMod 2, b * c = a * (b + c) →
      ¬ (a = 1 ∧ b = 1) ∧ ¬ (a = 1 ∧ c = 1) ∧ ¬ (b = 1 ∧ c = 1) := by decide
  have hc : ((y * z : ℕ) : ZMod 2) = ((x * (y + z) : ℕ) : ZMod 2) := by rw [h]
  push_cast at hc
  have e : ∀ n : ℕ, n % 2 = 1 → (n : ZMod 2) = 1 := by
    intro n hn
    rw [← ZMod.natCast_mod, hn]
    simp
  obtain ⟨k1, k2, k3⟩ := key _ _ _ hc
  exact ⟨fun ⟨a, b⟩ => k1 ⟨e _ a, e _ b⟩, fun ⟨a, b⟩ => k2 ⟨e _ a, e _ b⟩,
    fun ⟨a, b⟩ => k3 ⟨e _ a, e _ b⟩⟩

#print axioms reciprocal_triple_at_most_one_odd
