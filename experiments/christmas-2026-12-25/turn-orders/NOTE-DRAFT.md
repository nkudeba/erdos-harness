DRAFT, NOT SENT. Written by an AI agent on 2026-12-25; to be read and checked by a person before any use.

Subject: Conjecture 18 in "Fair turn orders for N players: the Prouhet-Thue-Morse sequence, boundary terms, and when to adapt" (arXiv:2612.33660v1)

Dear author,

Thank you for the paper. Work on Conjecture 18 with AI tools led to a strictly convex counterexample, and to a corrected version that covers your test profiles. I would be glad to know whether you agree.

Two public records are earlier than this note, and we found both only afterwards. Henry Chan Jung (https://zenodo.org/records/25634623, 25 December 2026) already gives a smooth counterexample for every n >= 2, which is neither convex nor concave, and lists the strictly convex case with a flat end as open. Burak Arslan (https://zenodo.org/records/25613647, 24 December 2026) already has the main inequality of point 2.

1. The strictly convex case. There is one smooth, positive f on [0,1] with f'' > 0 and f' < 0 on [0,1) and f'(1) = 0 for which D_R/(v_{M-n} - v_{M-1}) is unbounded, for every n >= 2 and however ties are broken. So convexity does not save the conjecture when f'(1) = 0. The proof is checked in Lean; it shows that such an f exists and does not name one.
   An explicit convex example (not strictly convex) has a slope -f' that takes the values 2^(-j^2), j = 0, 1, 2, ...: for infinitely many R one of the drops falls just before the last one or two rounds, so the range left by the earlier rounds cannot be repaid.
   A quick test on a natural profile: for f(x) = exp(-2/(1-x)) and n = 2 the ratio is about 10^5.6, 10^12.8 and 10^28.8 at R = 10, 20 and 40. This one is numerical only.

2. Corrected law. Let g_r be the smallest gap between consecutive values in round r. The argument of your Lemma 11 also gives D_{r+1} <= max(delta_r, D_r - g_r) (first published by Arslan), and hence
      D_R <= max over r < R of [ delta_r - (g_{r+1} + ... + g_{R-1}) ].
   From this, for every n >= 2, the law holds
   - with constant 1 + o(1) for every non-increasing C^1 profile with f'(1) < 0, and for exp(-5 sqrt x) and exponential order statistics;
   - with some constant when |f'(x)| is comparable to a power of 1-x near x = 1. This includes (1-x)^2 and the cosine.

3. A remark on the wording, also made by Jung. Form (19) bounds the differences of w only from above, so "beta >= 0" as written also admits the scale-free values (k+1)^(-alpha). A lower bound on the differences may be what you intended.

What is checked: Lean verifies that a strictly convex f as in point 1 exists, so that the conjecture as we restated it is false, and also the inequality and the bound in point 2. Lean cannot tell whether our restatement is what you meant, so please check that first. The explicit example in point 1 and the cases of the law in point 2 are not in Lean; they have written proofs, each read by another AI agent, and computer checks for small R. No mathematician has reviewed any of it.
We read only the web pages of the two records, not the papers in them, so please do not take our description of them on trust. Both also have versions of the law under extra conditions. We make no claim of novelty. The rule also appears in the scheduling literature as "restricted LPT", and we could not read all of those papers. The proofs and scripts are available if useful.
