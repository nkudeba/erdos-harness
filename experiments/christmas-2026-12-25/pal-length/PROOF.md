# The shortest binary witness for the sharp palindromic-length bound

Written 25 December 2026. **Status: computer-assisted proof.** Theorem 2 and Lemma 3 rest on two finite trees, listed with explicit factorisations in `TREES.md`; Lemma 5 and a few
small cases also use short computations. Another AI agent refereed it with its own programs and found no wrong step (`REFEREE.md`). No human has reviewed it.
Programs: `check_all.py`, `check_text.py` (every displayed identity, separate code), `trees_table.py`.

**What is not ours.**
- *The question* is a remark in arXiv:2612.34732, open there. Its interest is modest.
- *The formula* L(n) = 9n - 12 was claimed before this text was written: GitHub issue 267 of the-omega-institute/trureturing-research, 24 December 2026, no review
  shown. This proof was found before that page was seen. The even case is the same argument; the odd case (Proposition 4) is argued differently.
- *Ravsky* (arXiv:1004.1278; J. Autom. Lang. Comb. 8:1 (2003) 75-83): Theorem 2 is the upper half of Theorem 1 there. Lemma 10 there gives
  PL(aabab (bbaaba)^n bbaaababb) = 2n + 6; with a = 0, b = 1 this is the word U_(n+2) of Lemma 3. The uniqueness of the word of length 11 with PL 5, up to exchange and
  reversal, is also stated there. Lemma 8 there says that (bbaaba)^n has no palindrome of length 5 or more.
- *Lemma 1* is a Saarela-type inequality ("Palindromic length in free monoids and free groups").

**What we have not found elsewhere:** the short argument of Proposition 4, and the uniqueness of U_a at length 6a + 2 (Lemma 3). The words W_n are the same words as in the issue
above (its description, read from the page, was compared by program for n = 4 to 199); we reached them separately.

## Statement

PL(u) is the least number of nonempty palindromes whose product is u, with PL(empty) = 0. For a word W, P(W) is the largest PL of a prefix and
F(W) the largest PL of a factor. arXiv:2612.34732 proves F <= 2P - 1 and attains it by binary words of length 9n - 7 (n >= 5), leaving the minimum length
open. Let L(n) be the least length of a binary word with P(W) = n and F(W) = 2n - 1.

**Theorem 1.** L(n) = 9n - 12 for n = 4 and for every n >= 6. Also L(1) = 1, L(2) = 7, L(3) = 14, L(5) = 32.

The proof does not use the bound F <= 2P - 1.

Notation: ~u is the reversal of u, u' its complement (0 and 1 exchanged). Both keep PL. For integers put f(0) = 0 and, for m >= 1,
f(m) = floor(m/6) + floor((m+4)/6) + 1. So for m = 6a + r with m >= 1: f = 2a+1 if r is 0 or 1, and 2a+2 if r is 2, 3, 4 or 5. Put K(m) = f(m) for
m != 11 and K(11) = 5.

## 1. Two general lemmas

**Lemma 1.** PL(v) <= PL(u) + PL(uv) for all words u, v.

*Proof.* If q = px with p, q nonempty palindromes and x nonempty, then px = q = ~q = ~x p. So ~x = st, x = ts, p = (st)^i s for some words s, t and i >= 0.
As p is a palindrome, s is one. If i >= 1, so is t. If i = 0 then x = ~(st) = ~t s, so ~t = t. So x = ts is a product of at most two palindromes.
Now let u = p1...pa and uv = q1...qb be products of palindromes; we show PL(v) <= a + b by induction on |u|. For u empty it is clear.
- |p1| = |q1|: remove both.
- |p1| < |q1|: q1 = p1 x and x = ts. With u1 = p2...pa we get u1 v = t s q2...qb. The counts are a - 1 and at most b + 1.
- |p1| > |q1|: p1 = q1 x and x = ts. With u1 = t s p2...pa we get u1 v = q2...qb. The counts are at most a + 1 and b - 1.

In each case |u1| < |u| and the sum of the counts did not grow. QED (The factor-versus-prefix theorem of Saarela, "Palindromic length in free
monoids and free groups", rests on the same kind of argument.)

**Lemma 2 (run lemma).** If c is a rotation of 001101 or of 110010, then ccc is a product of at most 6 palindromes (12 cases, checked). Hence, if some
factorisation of x c^i y into k palindromes has a cut inside or at the ends of the block c^i, then x c^(i+3) y is a product of k + 6 palindromes.

*Proof.* Insert at the cut three copies of the rotation of c that starts there. QED

## 2. The length bound

**Theorem 2 (Ravsky).** Every binary word w of length m has PL(w) <= K(m). Exactly four words of length 11 have PL = 5: 00101100101, 01011001011 and their
complements; call this set E.

Both statements are in Ravsky's paper (arXiv:1004.1278, Theorem 1 and the remark on length 11). We read it through a page tool that summarises. The proof below is ours
and self-contained.

*Proof.* Call a pair (l, k) good if l >= 3k for even k, or l >= 3k + 1 for odd k. Then f(l) >= k, and f(x + l) >= f(x) + k for x >= 1. Indeed f(x+6) = f(x) + 2,
and among any four consecutive integers one is 0 or 2 mod 6, where f increases; so f(x+4) >= f(x) + 1.

By symmetry let w start with 0. Read w letter by letter and stop at the first prefix p with (|p|, PL(p)) good (a *leaf*); prefixes before that are *nodes*.
Let T_i = 001011 (100101)^i.
- *Finite part.* The words that stop, or end, before reaching T_0 form a finite tree: 66 nodes, 66 leaves.
- *Between T_i and T_(i+1).* For i = 3, ..., 8 the words T_i s that leave the trunk form the same finite tree of suffixes s: 35 nodes and 35 leaves,
  with |s| <= 16. For i = 3, 4, 5 every leaf is good, every node satisfies PL <= f, and in each case a shortest factorisation has a cut in the
  block (100101)^i. For every i >= 3 use this same tree of suffixes. By Lemma 2 its leaves are products of k palindromes with (l, k) good, and its nodes satisfy
  PL <= f: adding three periods adds 18 letters and at most 6 palindromes, which keeps both conditions. For i = 0, 1, 2 the trees are checked directly.

So w is a node, and then PL(w) <= K(|w|), or w = pq with p a leaf. In the second case use induction on length. If q is empty, PL(w) <= k <= f(|w|). If q is
nonempty and not in E, then PL(w) <= k + f(|q|) <= f(|w|). If q is in E, the bound PL(pq) <= f(|p| + 11) is checked for all leaves p with i <= 8, again with a
cut in the block, so Lemma 2 covers all i. The words of length 11 are enumerated. (Check: "Theorem 2".) QED

(The leaves, nodes and factorisations are listed in `TREES.md`, section 1. Only upper bounds on PL pass from i to i + 3, by factorisations with a cut in the block. So it does not
matter whether "stop at the first good prefix" would give the same tree for larger i: the tree is fixed, and its leaves and nodes have the stated properties.)

**Corollary.** Let m(k) be the least length of a binary word with PL >= k. Then m(1) = 1, m(5) = 11, m(2a+1) >= 6a for a >= 1 with a != 2, and m(2a+2) >= 6a+2 for a >= 0. Here PL
grows by at most 1 per letter, so PL >= k forces a prefix with PL = k.

## 3. Lower bound, all n >= 2

Let P(W) = n and let V be a factor with PL(V) = 2n - 1. Write W = UVZ. Then PL(U), PL(UV) <= n, so Lemma 1 gives PL(U) >= n - 1. Hence

  |W| >= m(n-1) + m(2n-1).                                              (1)

- n even, n = 4 or n >= 8: at least (3n - 6) + (6n - 6) = **9n - 12**.
- n = 6: at least m(5) + m(11) = 11 + 30 = 41 = 9n - 13.
- n odd, n >= 5: at least (3n - 7) + (6n - 6) = **9n - 13**.
- n = 2: at least m(1) + m(3) = 1 + 6 = 7. n = 3: at least m(2) + m(5) = 2 + 11 = 13.

## 4. Length 9n - 13 is impossible for odd n >= 7

**Lemma 3.** For a >= 2 let U_a = 00101 (110010)^(a-2) 110001011, of length 6a + 2. A binary word of length 6a + 2 with a >= 2 and PL = 2a + 2 is U_a or its
complement, except that for a = 3 there are also 00101100101011001011 and its complement.

*Proof.* Let w be such a word and p a prefix of length l < 6a + 2 with PL(p) = k. Then k + K(6a + 2 - l) >= 2a + 2. With h(6c + r) = 2c, 2c+1, 2c+1, 2c+2, 2c+2, 2c+2 for
r = 0, ..., 5 this says k >= h(l), except when the rest of w lies in E (then l = 3 mod 6). Read words starting with 0 and stop at the first prefix with k < h(l).
The nodes have one infinite trunk, 00101110 (010110)^i. The finite part has 40 nodes and 40 leaves; each period adds 35 nodes and 35 leaves, with side words of
at most 11 letters. As in Theorem 2, checking i <= 11 and Lemma 2 cover all i. It is checked that nodes of length 6a + 2, and leaves followed by a word of E
with total length 6a + 2, have PL <= 2a + 1 unless they are the words listed. Again only upper bounds pass from i to i + 3. (Lists: `TREES.md`, section 2. Check: "Lemma 3" in `check_all.py`. For a = 1 the words are 00101100, 00110100 and their
complements.) QED

**Proposition 4.** For odd n >= 7 no word of length 9n - 13 has P = n and F = 2n - 1.

*Proof.* Put n = 2a + 3, a >= 2. By (1) such a word is W = UV with |U| = 6a+2, PL(U) = 2a+2, |V| = 12a+12, PL(V) = 4a+5, and PL(W) <= 2a+3. Take a factorisation of W into
r = PL(W) palindromes.

1. *A palindrome crosses.* If |U| were a cut, r >= PL(U) + PL(V) > n. So U = U1 U2, V = V1 V2 with U2, V1 nonempty, U2 V1 a palindrome of the factorisation, and
   r >= PL(U1) + 1 + PL(V2).
2. *V1 is long.* PL(U1) >= 2a+2 - PL(U2) and PL(V2) >= 4a+5 - PL(V1). So 2a+3 >= r >= 6a+8 - PL(U2) - PL(V1). As |U2| <= 6a+2, PL(U2) <= 2a+2, hence
   PL(V1) >= 2a+3 and |V1| >= 6a+6 > |U2|.
3. *U2 = U.* So V1 = y ~U2 with y a nonempty palindrome, and PL(V) <= 1 + PL(U2) + PL(V2). Then r >= (2a+2 - PL(U2)) + 1 + (4a+4 - PL(U2)), so
   PL(U2) >= 2a+2, |U2| >= 6a+2, U2 = U and U1 is empty. Now r >= 1 + PL(V2) gives PL(V2) <= 2a+2. Also |y| >= (6a+6) - (6a+2) = 4.
4. *|y| = 4.* If |y| >= 5, the rest of V has at most 12a+7 letters, and at least 6a+2 + |V2| >= 12a+4 > 11 of them, since PL(V2) >= 4a+4 - (2a+2) = 2a+2 by step 3.
   So PL(V) <= 1 + f(12a+7) = 4a+4. Contradiction. So |V2| = 6a+6 and
   V = y ~U V2.
5. *U is known.* By Lemma 3 and symmetry U = U_a, or a = 3 and U is the extra word. In both cases ~U = U', the complement. The extra word (n = 9) is excluded by a direct
   check of all V. So V = y 11010 (001101)^(a-2) 001110100 V2.
6. *y = 1001.* For y = 1111 V starts with the palindrome 111111, for y = 0110 with 0110110; both are excluded as in step 4. For y = 0000 V starts with
   000.0110, so PL(V) <= 2 + f(12a+5) = 4a+4. Contradiction.
7. *End.* Let Q = 1001 11010 (001101)^(a-2) 001110, of length 6a+3. Then V = Q 100 V2. PL(Q) <= 2a+1: checked for a = 2, ..., 11, with cuts in the block from
   a = 3 on, so Lemma 2 gives all a. V2 is not a power of 0, since otherwise V = Q 1 0^j and PL(V) <= PL(Q) + 2 <= 2a+3 < 4a+5. So V2 = 0^t 1 R with |R| = 6a+5-t, and
   V = Q (1 0^(t+2) 1) R. Hence PL(V) <= (2a+1) + 1 + K(6a+5-t) <= 4a+4. Contradiction. QED

## 5. Words of length 9n - 12

For n >= 4 let V_m = 011000101 (110010)^m 110001011, m = n - 4, of length 6n - 6, and

  W_n = U V_(n-4), with U = (001101)^((n-5)/2) 001110100 for odd n and U = (101001)^((n-4)/2) 110100 for even n.

|U| = 3n - 6, so |W_n| = 9n - 12.

**Lemma 5.** PL(V_m) >= 2m + 7 = 2n - 1.

*Proof.* On the positions 0, ..., 18 + 6m define d by 0, 1, 2, 2, 1, 2, 2, 3, 3, 3 at 0, ..., 9, then d(p) = 3 + ceil((p-9)/3) for 9 <= p < 18+6m, and d(18+6m) = 2m+7.
It is enough that d(e) <= d(s) + 1 whenever the letters from s to e form a palindrome: then d rises by at most 1 per palindrome. For m <= 3 PL(V_m) is computed
directly. For m = 4 the longest palindrome in V_4 has length 5, and the condition is checked, since d is the prefix-PL function of V_4. For m > 4 every window of at most 7
letters of V_m is a window of V_4 moved by a multiple of 6, and d changes by the same constant on the window. V_m has no palindromes of length 6 or 7, so none longer (remove
letters from both ends). So every palindrome has length at most 5 and lies in such a window. QED

**Proposition 6.** For n = 4 and n >= 6, P(W_n) = n and F(W_n) = 2n - 1. (W_5 has P = 5 and length 33, one more than the minimum.)

*Proof.*
- *A long palindrome.* W_n starts with Z = U 0110 ~U, a palindrome of length 2c, c = |U| + 2 = 3n - 4. For odd n, with k = (n-5)/2:
  0110 ~U = 0110 001011100 (101100)^k = 011000101 (110010)^k 1100 when the letters are regrouped, a prefix of V_m as m = 2k+1. For even n, with k = (n-4)/2:
  0110 ~U = 0110 001011 (100101)^k = 011000101 (110010)^k 1, a prefix of V_m as m = 2k. (Shape checked for n <= 130.)
- *Prefixes of length e, n >= 6.* Note K(x) <= n - 1 for x <= 3n - 5.
  - e <= |U|: PL <= K(e) <= n - 1. e = |U| + 1: at most n.
  - e = c = |U| + 2: U ends in 100 and is followed by 01, so the prefix ends with the palindrome 10001. PL <= 1 + K(3n-9) <= n.
  - e = c + j, 1 <= j <= c: the middle 2j letters of Z are a palindrome, and c - j <= 3n - 5 letters precede it. PL <= 1 + K(c-j) <= n.
  - e = 2c + s, 1 <= s <= 3n - 4: PL <= 1 + PL(next s letters). For s <= 3n - 5 this is at most n. For odd n also K(3n-4) = n - 1.
    For even n and s = 3n - 4 the rest is R = 10010 (110010)^(k-1) 110001011, k = (n-4)/2, of length 6(k+1) + 2. By Lemma 3 with a = k + 1 its PL is at most 2k + 3 = n - 1:
    R starts with 10010, and the exceptional words start with 0010 or 1101. (k = 1 and 2 are also checked directly: PL = 5 and 7.)
- *n = 4* is computed directly.
- *P >= n.* By Lemmas 1 and 5, 2n - 1 <= PL(U) + PL(W_n) and PL(U) <= K(3n-6) <= n - 1. (n = 6: |U| = 12, K = 5.)
- *F = 2n - 1.* PL(V_m) >= 2n - 1. If some factor had PL >= 2n, a prefix V* of it would have PL = 2n, and the prefix U* before it PL >= n by Lemma 1. Then
  |W_n| >= m(n) + m(2n) >= (3n - 4) + (6n - 4) = 9n - 8. Contradiction. QED

## 6. Small cases and conclusion

- Even n >= 8 and n = 4: section 3 and Proposition 6.
- Odd n >= 7: section 3, Propositions 4 and 6.
- n = 6: (1) leaves only length 41 with |U| = 11, PL(U) = 5, |V| = 30, PL(V) = 11. There are 4 x 50 such pairs, all with a prefix of PL > 6. So L(6) = 42.
- n = 1: the word 0. n = 2: 0010011 has length 7.
- n = 3: length 13 leaves |U| = 2, |V| = 11 and V in E; no pair works. 01101011001011 has length 14, P = 3, F = 5.
- n = 5: length 32 = 9n - 13 is attained by 00101100101001101000110100110100. QED

## Where a reader should look first

1. The finite trees in Theorem 2 and Lemma 3 (`TREES.md`), and the transfer from i = 3, 4, 5 to all i by Lemma 2.
2. Steps 2 to 4 of Proposition 4, where the length bound is used at lengths that never equal 11 (or where the value 5 does no harm).
3. The window argument in Lemma 5.
