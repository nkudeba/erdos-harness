**DRAFT, NOT SENT.** For the operator to send or not.

Subject: the minimum length of the binary witness in arXiv:2612.34732

Your Discussion mentions that the minimum length of a binary word W with P(W) = n and F(W) = 2n - 1 is a separate extremal problem. We believe the answer is

  L(n) = 9n - 12 for n = 4 and all n >= 6, and L(1), L(2), L(3), L(5) = 1, 7, 14, 32.

Lower bound. If W = UVZ with PL(V) = 2n - 1, then PL(V) <= PL(U) + PL(UV) gives PL(U) >= n - 1. Ravsky's formula (arXiv:1004.1278) then bounds |U| and |V| below, which
gives 9n - 12 for even n != 2, 6 and 9n - 13 for odd n >= 5. A further argument excludes 9n - 13 for odd n >= 7; n = 3 and n = 6 are finite checks.

Words of length 9n - 12: U 011000101 (110010)^(n-4) 110001011, with U = (001101)^((n-5)/2) 001110100 for odd n >= 7 and U = (101001)^((n-4)/2) 110100 for even n >= 4.

Checked by machine: two finite trees behind the length bound and one uniqueness lemma, the small cases, and SAT proofs that no shorter word exists for n <= 8.
The proof is computer-assisted. It was written and checked with AI tools (Claude); no human has reviewed it yet.

We claim no novelty. The same formula was stated on GitHub on 24 December 2026 (the-omega-institute/trureturing-research, issue 267), before our text.
We can send the proof and the programs if they are of use.
