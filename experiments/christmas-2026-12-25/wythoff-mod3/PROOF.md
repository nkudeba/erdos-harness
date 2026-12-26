# A Wythoff-like game on a + b ≡ 0 (mod 3): every integer is attained

Subject: MathOverflow question 519988 (25 December 2026). Written the same evening by an AI session. Formal proof: `lean/WythoffMod3.lean`. **DRAFT, NOT SENT.**

**Game.** Positions are pairs (a,b) of integers ≥ 0 with a + b divisible by 3. A move subtracts (3k,0), (0,3k), (2k,k) or (k,2k) with k ≥ 1; no entry may become negative.
The player who cannot move loses. S is the set of P-positions (the player to move loses), and f(a,b) = (a − 2b)/3.

**Theorem.** f is a bijection from S onto ℤ. For m ≥ 1 the value −m is attained at some (a,b) in S with b ≤ 3m+2.

Already in the post: f is injective, each row has exactly one P-position, and every value ≥ 0 is attained. New here: the negative values, which is what the post asks;
with them the post's full conjecture (a bijection onto ℤ) follows. The proof below is complete in itself.

## Preparations

A position with a + b ≡ 0 (mod 3) is in S exactly when none of its options is in S. S is symmetric. "Row b" means second entry b.

**(U)** Two different elements of S differ in the first entry, in the second entry, in f(a,b) and in f(b,a). Otherwise one could move to the other. In particular f is injective on S.

**(M)** *If (a,b) ∈ S and 0 ≤ g < f(a,b), then g = f(a',b') for some (a',b') ∈ S with b' < b.*
Induction on b. The position (2b+3g, b) has value g and lies in row b, so by (U) it is not in S, and it has an option (c,d) in S. The option is not in row b, by (U). If it comes from (2k,k), its value is g and d < b. If it
comes from (0,3k) or (k,2k), its value is g+2k or g+k and d < b, and the induction hypothesis for (c,d) gives g.

**(G)** Call (x,y) ∈ S a *Y-pair* if g = f(x,y) ≥ 0, so x = 2y + 3g, and put w = y + 2g = −f(y,x). By (M) and (U), of two Y-pairs the one with larger y has larger g.
Hence **two different x are at least 2 + 3 = 5 apart, and two different w at least 1 + 2 = 3 apart.**

## The negative values

**(T)** *For every m ≥ 1 there is (a,b) ∈ S with f(a,b) = −m and b ≤ 3m+2.*
Induction on m; suppose (T) holds for all j < m. By (U) this gives:

**(Z)** *If (a,b) ∈ S and f(a,b) = −j with 1 ≤ j < m, then b ≤ 3j+2.*

Suppose (T) fails for m. Then (3m,3m), (3m+2,3m+1) and (3m+4,3m+2), which all have value −m, are not in S, so each has an option in S. An option by (2k,k) would have value −m in an earlier row, which is excluded.

1. **3m is the x of a Y-pair.** By symmetry the option of (3m,3m) in S gives (3m,c) ∈ S with c < 3m and 3 | c. If its value were −j < 0, then 3m + 3j = 2c, so j < m, and (Z) gives c ≤ 3j+2 = 2c − 3m + 2, so c ≥ 3m−2, impossible.
   (An option by (k,2k) is, by symmetry, one by (2k,k).)
   For m = 1 this is already a contradiction: c = 0, but (0,0) ∈ S, against (U). So m ≥ 2 from here on.
2. **(3m+1, 3m−1) is not in S.** Its value is −(m−1). If it were in S, then by (U) no other element of S has the value −(m−1), so
   step 1 works for m−1 and shows that 3m−3 is the x of a Y-pair. But 3m is one too, against (G).
3. **m+1 is the w of a Y-pair.** Look at the option of (3m+2,3m+1) in S.
   - It gives (3m+1,c) with c ≤ 3m−1: this is not a Y-pair by (G) and step 1, so its value is −j, and (Z) gives c ≥ 3m−1. So c = 3m−1, excluded by step 2.
   - It gives (3m+2,c) with c ≤ 3m−2: again not a Y-pair, and (Z) gives c ≥ 3m, impossible.
   - It is (3m+2−k, 3m+1−2k) = (a,b). Then b + 2f(a,b) = m+1. If f(a,b) ≥ 0, this is a Y-pair with w = m+1. If f(a,b) = −j, then b = m+1+2j ≤ 3j+2 gives j ≥ m−1, so (a,b) = (3m+1,3m−1), excluded by step 2.
4. **Contradiction.** Look at the option of (3m+4,3m+2) in S.
   - (3m+2,c) with c ≤ 3m+1: not a Y-pair by (G). Its value is −j with j ≤ m. If j = m, this is the value −m in row 3m+1, excluded. If j < m, (Z) gives c ≥ 3m, so c = 3m+1 and j = m, impossible.
   - (3m+4,c) with c ≤ 3m−1: not a Y-pair, since 3m+4 is only 4 away from 3m. (Z) gives c ≥ 3m+2, impossible.
   - (a,b) = (3m+4−k, 3m+2−2k): b + 2f(a,b) = m+2. If f(a,b) ≥ 0, then m+2 is a w, but m+1 is one too, against (G). If f(a,b) = −j, then b = m+2+2j and b ≤ 3m give j < m,
     so (Z) applies and b ≤ 3j+2 gives j ≥ m. ∎

## The values ≥ 0

By (M) it is enough that the values are unbounded. **Every row b contains an element of S:** by (U) the rows before b contain finitely many elements, so for large a no option of (a,b) in an earlier row is in S; if row b were empty, (a,b) would be in S.
Suppose the values are bounded. Then there are finitely many Y-pairs. Take m so large that no entry ≥ 3m−3 belongs to one. By (T) and (U), (Z) now holds for all j, so an element (a,b) with a ≥ b that is not a Y-pair has value −j with 3j ≤ b ≤ 3j+2, so it is
(3j+2i, 3j+i) with 0 ≤ i ≤ 2. Row 3m is not empty; its element, or the mirror image, has an entry ≥ 3m−3, so it is not a Y-pair and is of this form; the only such pair with an entry 3m
is (3m,3m). So (3m,3m) ∈ S, and in the same way (3m−3,3m−3) ∈ S (take m ≥ 2 large enough for both). The entry 3m+1 occurs only in (3m+2,3m+1), which has the value −m of (3m,3m), or in (3m+1,3m−1), which has the value −(m−1) of
(3m−3,3m−3). Both contradict (U), but row 3m+1 is not empty. ∎

## Checks

- **Lean 4 (Mathlib):** `lean/WythoffMod3.lean`, theorems `f_bijOn` and `negative_early`. Compiled without holes; axioms only `propext`, `Classical.choice`, `Quot.sound`. The definitions `Move`, `Lost`, `P`, `f` must be compared with the post by a person.
- **`check_game.py`** plays the game from its rules up to entries 3000 and confirms the types of pairs and the gaps 5 and 3 in (G); there it tests the bound of (T) for m ≤ 248 only,
  and the reasons for late values in steps 1 and 3. The Lean definitions give the same P-positions on small boards.
- **Hostile referee** (`REFEREE.md`, 25 December): verdict correct; read the post, compiled the Lean file (kernel replay with `leanchecker`), proved in Lean that `Lost` is the only predicate with the post's recursion,
  and with an own brute force tested (T) for m ≤ 3032 (entries up to 9100). Its presentation points are fixed here. Prior art: nothing found on Zenodo, GitHub, OEIS (six term lists) or arXiv; coverage partial, so not "new".
- **How it was found:** the experiment showed that −m is attained by row 3m+2 at the latest (often earlier, as the mirror of a pair with value ≥ 0, e.g. −3 at (1,5)); the proof explains why.
- Not reviewed by a mathematician.
