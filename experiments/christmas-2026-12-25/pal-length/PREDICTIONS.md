# Predictions, written 25 December 2026, 18:12 Toronto, before the work

Question: L(n) = least length of a binary word W with P(W) = n (largest palindromic length of a prefix) and F(W) = 2n - 1 (largest
palindromic length of a factor). Bound and longer witnesses: arXiv:2612.34732.

Known when these were written: L(1..8) = 1, 7, 14, 24, 32, 42, 51, 60 from a SAT run without saved proofs (n <= 5 also from an exhaustive C
search); n = 9 has a word of length 69, and the solver said UNSAT at 67 and 68; the two families were checked for j <= 60.

| Statement | Probability |
|---|---|
| The written proof that both families have P = n and F = 2n - 1 for all j is complete, with every lemma checked by script | 0.85 |
| L(9) = 69 = 9*9 - 12 | 0.95 |
| L(10) = 78 = 9*10 - 12 | 0.85 |
| Saved UNSAT proofs for n = 6, 7, 8 accepted by an independent checker today | 0.80 |
| The same for n = 9 | 0.50 |
| The same for n = 10 | 0.15 |
| A general lower bound 9n - 12 for all n >= 6 is proved today | 0.04 |
| Some lower bound of slope larger than the trivial 6 is proved for all n today | 0.10 |
| L(n) = 9n - 12 is true for every n >= 6 | 0.60 |
