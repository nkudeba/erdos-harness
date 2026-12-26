# Lean 4 proof of Theorem 1 (`PROOF.md`)

`PalLength.lean` is one self-contained file (imports only Mathlib). It proves all of Theorem 1, with nothing assumed.

**No priority is claimed.** The formula was stated publicly on 24 December 2026, before our proof, in GitHub issue 267 of
the-omega-institute/trureturing-research. This file verifies the theorem. The length bound (Theorem 2) is due to Ravsky, arXiv:1004.1278.

## Definitions (top of the file)

- `IsPal p`: `p ≠ [] ∧ p.reverse = p`.
- `IsProd k w`: `w` is the concatenation of a list of `k` nonempty palindromes.
- `PL w := sInf {k | IsProd k w}`.
- `P W := sSup {k | ∃ u, u <+: W ∧ k = PL u}` (prefixes). `F W` is the same with `<:+:` (factors).
- `L n := sInf {m | ∃ W, W.length = m ∧ P W = n ∧ F W = 2 * n - 1}`.

`sInf` of an empty set is 0 in Lean, and so is `sSup` of an unbounded one. Neither happens here: `isProd_PL`, `exists_P` and `exists_F`
show that the values are attained, and `isLeast_L` states the result as "is the least element", which cannot hold for an empty set.

## Theorems

| Lean name | What it says | In `PROOF.md` |
|---|---|---|
| `pl_eq` | the computable `pl` (used in all finite checks) equals `PL`; `P_eq`, `F_eq` do the same for `P` and `F` | - |
| `lemma1` | `PL v ≤ PL u + PL (u ++ v)` | Lemma 1 |
| `lemma2` | the cube of each rotation of 001101 and 110010 is a product of at most 6 palindromes | Lemma 2, finite part |
| `theorem2` | `PL w ≤ K w.length` for every binary word | Theorem 2 |
| `theorem2_eleven` | a word of length 11 has `PL = 5` exactly when it is one of the four words of `E` | Theorem 2 |
| `corollary_even`, `corollary_odd`, `corollary_five` | least length of a word with given `PL` (odd case for `a ≠ 2`; length 11 for `PL ≥ 5`) | Corollary |
| `lower_even`, `lower_odd`, `lower_six` | `9n - 12` (even `n ≥ 4`, `n ≠ 6`), `9n - 13` (odd `n ≥ 5`), 41 (`n = 6`) | section 3 |
| `lemma3` | a word of length `6a+2`, `a ≥ 2`, with `PL = 2a+2` is `U_a`, or the extra word for `a = 3`, or a complement | Lemma 3 |
| `prop4`, `lower_odd'` | length `9n - 13` is impossible for odd `n ≥ 7` | Proposition 4 |
| `lemma5` | `PL (V m) ≥ 2m + 7` | Lemma 5 |
| `prop6` | `Wn n` has length `9n - 12`, `P = n`, `F = 2n - 1` for `n ≥ 4`, `n ≠ 5` | Proposition 6 |
| `lower_six'` | length 41 is impossible for `n = 6` | section 6 |
| `isLeast_L`, `theorem1` | `L n = 9 * n - 12` for `n = 4` and all `n ≥ 6` | Theorem 1 |
| `theorem1_all` | the value of `L n` for every `n ≥ 1` (1, 7, 14 and 32 for `n` = 1, 2, 3, 5) | Theorem 1 |
| `theorem1_unfolded` | `theorem1` with every definition written out, to read without the rest of the file | Theorem 1 |

## Compile

Lean v4.32.0-rc1 with its Mathlib, in WSL:

    cp PalLength.lean ~/palL/ && cd ~/formal && lake env lean ~/palL/PalLength.lean

It takes two to three minutes (three runs on 25 December 2026: 141, 148 and 192 s) and prints only the axiom reports. The two walks for `n = 6` are the slowest checks.

## Axioms and finite checks

`#print axioms` runs at the end of the file for the main theorems. Each one reports `[propext, Classical.choice, Quot.sound]`.

There is no `sorry`, `native_decide`, new axiom or changed option. The finite checks are `decide +kernel`: Lean's kernel evaluates the
computable functions, which are proved correct in the file. No compiled code and no outside certificate is trusted.

`leanchecker PalLength` (Lean's own replay of the compiled file through the kernel) also passes, in 164 s. That is the same kernel, not an independent one.

## Where the proof differs from the text

1. **Theorem 2 and Lemma 3 use one trunk and one cut.** The trunk is `00101110 (010110)^i` for both, and every factorisation used for `i ≥ 3` has a cut right
   after the first 8 letters. The infinite part becomes one induction in steps of three periods, and the finite part is four small tree walks. There is no
   transfer "from i = 3, 4, 5 to all i" and no search for a cut inside the block.
2. **Proposition 4, extra word for `n = 9`.** No list of all `V` is needed. For `y = 1001` the first 13 letters of `V`, 1001110100110, are 4 palindromes and the
   other 35 letters are at most 12, so `PL V ≤ 16 < 17`. The other three `y` are excluded as for `U_a`.
3. **Proposition 4, step 4.** The bound at length `12a + 7` is `4a + 3`, so no remark about length 11 is needed.
4. **Proposition 4, step 7.** The cut in `Q` is always after its first 9 letters.
5. **Proposition 6.** The prefix of length `|U| + 2` needs no separate argument, because `K (3n - 4) ≤ n`. For even `n` the last word `R` is bounded by its own
   short induction, so Lemma 3 is not used here. `F ≤ 2n - 1` is read off a factor with the largest `PL`, without passing to a prefix of it.
6. **Lemma 5** uses the same idea (no palindromes of length 6 or 7, hence none longer), but computes the bounds from the right end, one period at a time.

## Not formalised

- That the four checks in `check_all.py` agree with the Lean ones (the Lean proof does not use that script).
- The remark that `W_5` has `P = 5` and length 33.
- The converse of Lemma 3 (that `U_a` has `PL = 2a + 2`); the text does not claim it and the proof does not need it.
- The general sentence after the 12 cases of Lemma 2 (insertion at a cut). The proof uses the insertion only at the fixed cuts above.
