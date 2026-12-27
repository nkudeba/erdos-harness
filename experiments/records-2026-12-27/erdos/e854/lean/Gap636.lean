/-
Erdős #854, level k = 46: the even gap 636 occurs between consecutive integers coprime to 199# (product of the first
46 primes). Core Lean only (no Mathlib), kernel `decide`, no `native_decide`.
`primesUpTo199` is checked to be exactly the numbers n < 200 with no divisor d in [2, n), so P = 199#.
-/
set_option maxRecDepth 100000

def isPrimeB (n : Nat) : Bool := 2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

def primesUpTo199 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
   113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

theorem primesUpTo199_spec : primesUpTo199 = (List.range 200).filter isPrimeB := by decide +kernel

theorem primesUpTo199_length : primesUpTo199.length = 46 := by decide +kernel

def P46 : Nat := primesUpTo199.foldl (· * ·) 1

def x636 : Nat := 2668276416217297191458109915512512836202556233176648784974672895811174264446816171

/-- x and x+636 are coprime to 199#, every integer strictly between shares a prime with it, and x+636 < 199#. -/
theorem gap636_at_199primorial :
    Nat.gcd x636 P46 = 1 ∧ Nat.gcd (x636 + 636) P46 = 1 ∧ x636 + 636 < P46 ∧
    ∀ i, i < 636 → 0 < i → Nat.gcd (x636 + i) P46 ≠ 1 := by
  decide +kernel

#print axioms gap636_at_199primorial
#print axioms primesUpTo199_spec
