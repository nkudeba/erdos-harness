# mols: notes for reviewers (not shown to proposers)

## The pack
- Instance `{"n": n}`, n not a prime power, drawn uniformly from [s, 2s) (train 16, 32, 56; held 96, 110, so n <= 219).
- Certificate: k Latin squares as nested lists. Check: Latin rows and columns, then every pair orthogonal via
  `len(set(n*A + B)) == n*n`. Mark log(k)/log(n-1): the exponent e with k = (n-1)^e. 0 for one square, 1 for a complete set.
- Decoy: n = 6 (Tarry): no two orthogonal squares, so no certificate scores above 0.
- Known: 01 cyclic squares c*i + j for c < smallest prime factor (1 square for even n), 02 MacNeish (products of the
  complete sets over GF(q) for the prime-power factors; 1 square when n = 2 mod 4).
- Leftover 0.86 / 0.82 / 0.81 (train), 0.87 / 0.87 (held) in the gate run. Check 0.17 s at n = 208 with 12 squares; that
  certificate is the largest, about 2.3 MB (most are under 1 MB).

## Why the top is out of reach
No complete set of n - 1 MOLS is known for any non-prime-power n (it would give a projective plane of order n). Best known
lower bounds (Colbourn-Dinitz Handbook, table of N(n) by Abel, Colbourn, Dinitz; values from memory, check the table):
N(10) >= 2, N(12) >= 5, N(14) >= 3, N(15) >= 4, N(18) >= 3, N(20) >= 4, N(21) >= 5, N(22) >= 3, N(24) >= 7, N(26) >= 4,
N(28) >= 5, N(30) >= 4. For n in 96..219 the table entries are mostly in the 5 to 15 range, i.e. marks about 0.3 to 0.55
on this scale. MacNeish gives a mean mark near 0.14 to 0.21 here.

## Stronger methods in the literature (the room)
- Wilson's construction (1974): N(mt + u) >= min(N(m), N(m+1), N(t) - 1, N(u)) for 0 <= u <= t, via transversal designs;
  applied recursively with MacNeish as the base it beats MacNeish for most n here, and gives 2+ squares for many n = 2 mod 4.
- Bose-Shrikhande-Parker: N(n) >= 2 for all n except 2 and 6; explicit 2 MOLS for n = 2 mod 4 need a construction (e.g.
  from pairwise balanced designs or quasi-difference matrices), which is the cheapest gain here (0 -> log 2 / log(n-1)).
- Quasi-difference matrices and V(m, t) vectors (Colbourn and coauthors), transversal designs with holes, PBD closure.
- Difference matrices over non-cyclic groups (e.g. Z_2^2 x Z_3 gives 5 MOLS of order 12) for direct constructions.

## Estimate
One try from a strong proposer: Wilson's construction with MacNeish factors, maybe 2 MOLS for n = 2 mod 4 by a direct
construction. Mean mark from about 0.15 to perhaps 0.25-0.3; leftover stays above 0.65. SAT and brute force are hopeless at
n >= 96 (and almost so at n >= 16 for more than 2 squares).

## Doubts
- The log scale with the complete set as 1 means even the best published values score about 0.5; the leftover can never
  approach 0. That is by design (1 must be beyond the literature), but it compresses differences: one extra square at
  n = 150 is worth about 0.05-0.14 depending on k.
- Train size 16 has only 8 eligible orders, so its 12-instance draw is always those 8.
