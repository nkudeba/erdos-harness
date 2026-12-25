# Shortest binary witness for the sharp palindromic-length bound (working file)

Started 25 December 2026, 18:15 Toronto. Predictions were written first (`PREDICTIONS.md`).

L(n) = least length of a binary word W with P(W) = n (max palindromic length of a prefix) and F(W) = 2n - 1 (max over factors).

## Status log

- 18:20 IDEA for the lower bound (to be written out and checked). Let W = UV be shortest, V the extremal factor (a suffix).
  - Lemma: PL(V) <= PL(U) + PL(UV). So PL(U) >= n - 1, while PL(V) = 2n - 1.
  - The shortest binary word of palindromic length k has length m(k): m(2a+1) = 6a, m(2a+2) = 6a + 2 (Ravsky's formula, exceptions m(1) = 1,
    m(5) = 11). To be proved here, not only cited.
  - Hence L(n) >= m(n-1) + m(2n-1), which is 9n - 12 for even n >= 4 and 9n - 13 for odd n >= 5.
  - With the families this would give L(n) = 9n - 12 for even n, and 9n - 13 <= L(n) <= 9n - 12 for odd n >= 7. L(5) = 32 = 9*5 - 13 is consistent.
- 18:47 (enumeration `extremal.py`) Words of length 6a+2 with PL 2a+2 are unique up to complement for a = 2, 4, 5, 6, 7:
  U_a = 001011 10 (010110)^(a-2) 001011 (a = 3 has a second word 00101100101011001011). For odd n = 2a+3 a word of length 9n-13 must be U V with
  U = U_a and V of length 6n-6, PL(V) = 2n-1. PLAN: show that U_a v always has a prefix of PL >= 2a+4 after boundedly many letters v, for every v
  that can start an extremal V. Then L(n) = 9n-12 for odd n >= 7 too.
- 18:50 `oddcase.py`: exhaustive search of W = U V with |U| = 3n-7, PL(U) = n-1, |V| = 6n-6, PL(V) = 2n-1, all prefixes of W with PL <= n: no word for
  n = 7, 9, 11, 13, 15, 17, 19, 21 (n = 5 has some, as it should). So L(n) = 9n-12 for these odd n, given the lower-bound theorem.
- PLAN for a self-contained proof of Ravsky's upper bound: call a word reducible if a prefix of length l is a product of k palindromes with l >= 3k (k even)
  or l >= 3k+1 (k odd). Irreducible words form a tree with ONE infinite trunk T = 001011 (100101)^inf and side branches of bounded length. PL along T grows by 2 per
  period since no palindrome longer than 4 lies in (100101)^inf; so a finite check covers all lengths.
- 18:58 `ravsky.py`: all finite checks for the self-contained proof of K(m) <= f(m) (m != 11), K(11) = 5 pass.
- 18:58 ODD CASE, proof sketch for all odd n = 2a+3 >= 7 (a >= 2). Suppose |W| = 9n-13. Then W = UV, |U| = 6a+2, PL(U) = 2a+2, |V| = 12a+12, PL(V) = 4a+5.
  Take a shortest palindromic factorisation of W with r <= n = 2a+3 parts.
  - A cut at |U| gives r >= PL(U)+PL(V) > n. So a palindrome Z = U2 V1 crosses, U = U1 U2, V = V1 V2, r >= PL(U1)+1+PL(V2).
  - |U2| >= |V1|: r >= 6a+8-PL(U2)-PL(V1) >= 6a+8-2(2a+2) = 2a+4 > n.
  - |V1| > |U2|: V1 = y rev(U2), y a palindrome, PL(V) <= 1+PL(U2)+PL(V2), so r >= 6a+7-2PL(U2), forcing PL(U2) = 2a+2, so U2 = U, U1 empty.
    Then PL(V2) = 2a+2 and PL(V1) >= 2a+3, so |V1| >= 6a+6 and |y| >= 4. A palindromic prefix y of V with |y| >= 5 contradicts PL(V) = 4a+5 by the length
    bound. So |y| = 4.
  - U = U_a up to complement (classification lemma), rev(U_a) = complement of U_a = 11010(001101)^(a-2)001110100. Of y = 0000, 1111, 0110, 1001 only 1001 passes.
  - LEFT TO CHECK: V = 1001 11010 (001101)^(a-2) 001110100 V2 cannot have PL 4a+5 (finite tree of continuations).
- 18:52 COMPLETE OUTLINE (being written up in PROOF.md): **L(n) = 9n-12 for n = 4 and all n >= 6; L(1), L(2), L(3), L(5) = 1, 7, 14, 32.**
  - Last odd step: V = Q (1 0^(t+2) 1) R with Q = 100111010(001101)^(a-2)001110, |Q| = 6a+3, PL(Q) <= 2a+1; so PL(V) <= 2a+2+K(6a+5-t) <= 4a+4. Contradiction.
  - Both families are one: V_m = 011000101(110010)^m 110001011 with m = n-4, PL(V_m) = 2m+7 = 2n-1, and W_n = U_n V_(n-4),
    U_n = (001101)^((n-5)/2) 001110100 for odd n, (101001)^((n-4)/2) 110100 for even n; |U_n| = 3n-6.
  - Prefixes <= n: W_n starts with the palindrome U_n 0110 rev(U_n) of length 6n-8. Shorter prefixes: one palindrome centred there plus a prefix of U_n
    (length <= 3n-6, so <= n-1 palindromes). Longer: that palindrome plus at most 3n-4 letters (<= n-1 palindromes, except the full length for even n,
    where the remaining word is not the extremal one).
  - F <= 2n-1: a factor of PL 2n would need length >= m(n)+m(2n) >= 9n-8.
  - Run lemma: for every rotation u of 001101 (or 110010), uuu is a product of 6 palindromes. So upper bounds for i periods pass to i+3 periods.
- 18:58 PROOF.md written in full (Theorem 1). `check_all.py` passes. Next: check each displayed identity in PROOF.md by script, an independent program for P, F and the
  table, the search for prior art, then the SAT certificates.
- 19:00 `check_text.py`: every displayed identity and inequality of PROOF.md tested (a = 2..13, n up to 79), with a separately written PL routine. All hold.
- 19:00 `indep.c` (C, from the definition, no formula): max PL for all lengths m <= 26 equals K(m); the words of length 8, 14, 20, 26 with PL 4, 6, 8, 10 are exactly those
  of Lemma 3; L(1), L(2), L(3) = 1, 7, 14; no word for n = 4 up to length 23.
- 18:55 PRIOR ART FOUND, found by web search (the earlier searches by arXiv number missed it). GitHub, the-omega-institute/trureturing-requests issue 2936, opened
  24 December 2026, states the same theorem: L(1..6) = 1, 7, 14, 24, 32, 42 and L(n) = 9n-12 for n >= 7, and asks for a Lean proof. It points to
  trureturing-research issue 267 for the mathematics. So the result is NOT new with us; our proof was found independently today and may differ in the odd case.
  Zenodo and arXiv web searches: nothing on this question. The source paper is still version 1 (21 December).
- Citation confirmed: Ravsky, "On the palindromic decomposition of binary words", J. Autom. Lang. Comb. 8:1 (2003) 75-83, arXiv:1004.1278 (abstract page read only).
- 18:57 Read research issue 267 (one page, 24 December, no review shown): same theorem; even case by the same two length minima; odd case by a computer search over suffix states
  with a shift argument. Ours: the odd case by the crossing palindrome (Proposition 4), so no state search. Not compared line by line.
- 18:57 Step (b) reduced: one SAT formula per n that says "some word of length <= T has P <= n and a factor of PL >= 2n-1", no use of the length formula; DRUP proofs + own checker.
