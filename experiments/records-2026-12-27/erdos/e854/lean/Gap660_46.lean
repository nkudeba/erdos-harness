/- Erdős #854, level k = 46: kernel check of the gap-660 witness (found 2026-12-27, warm start from the gap-658 witness, seed 7). -/
set_option maxRecDepth 100000

def isPrimeB (n : Nat) : Bool := 2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

def primesK : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

theorem primesK_spec : primesK = (List.range 200).filter isPrimeB := by decide +kernel

theorem primesK_length : primesK.length = 46 := by decide +kernel

def PK : Nat := primesK.foldl (· * ·) 1

/-- `x` and `x+g` are consecutive integers coprime to PK inside one period. -/
def IsGap (x g : Nat) : Prop :=
  Nat.gcd x PK = 1 ∧ Nat.gcd (x + g) PK = 1 ∧ x + g < PK ∧ ∀ i, i < g → 0 < i → Nat.gcd (x + i) PK ≠ 1

instance (x g : Nat) : Decidable (IsGap x g) := by unfold IsGap; infer_instance

theorem gap_660 : IsGap 4680016057007283278299896716066881702197239472075085325725408379160506363760421343 660 := by decide +kernel

#print axioms gap_660
#print axioms primesK_spec
