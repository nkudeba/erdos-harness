# The end-of-game law for the behind-first rule: it fails for profiles that are very flat at the end, and a corrected law

Subject: Conjecture 18 of arXiv:2612.33660v1 (I. J. Lopez Diaz, "Fair turn orders for N players: the Prouhet-Thue-Morse sequence, boundary terms, and when to adapt", 20 December 2026).

**Status, 2026-12-25.**
- **The refutation is machine-checked.** Theorem 7 is proved in Lean (`lean/`, theorem `counterexampleB`), and `conjecture18_false_of_B` derives from it that Conjecture 18, as restated in section 1, is false. It does not use example A.
- **Not the first refutation.** Henry Chan Jung posted a smooth counterexample for every n >= 2 on Zenodo on the morning of 2026-12-25 (records/25634623,
  unrefereed; we read its web page, not the paper). Jung's profile is neither convex nor concave, and the strictly convex case with a flat end is listed there as open.
- **That case is settled here, in Lean:** `counterexampleB_strict` gives one C^infinity f with f'' > 0 and f' < 0 on [0,1), f'(1) = 0, and unbounded D_R/(v_{M-n} - v_{M-1})
  for every n >= 2 and any tie-breaking. Same Baire argument as the second proof of Theorem 7, with one more family of bumps, so f is not explicit. Compiled by the main
  session on its own; only the three standard axioms. A search on the evening of 2026-12-25 found no earlier claim of this case.
- **What a person must still compare with the paper** is that restatement, together with the Lean definitions that encode it. Lean cannot check that they say what the paper says.
- Also in Lean: Lemma 1, Theorem 2 and example A. Not in Lean: the explicit construction and the rate in the first proof of Theorem 7, Lemma 3, and Theorems 4, 5, 6 and 8.
- A referee agent read the first proof of Theorem 7 and all the other proofs except Theorem 8, and found no wrong step (`REFEREE.md`). It gave the idea of Theorem 8(a). The main session then checked the proofs of 8(a) and 8(b) line by line and found no error. No human has reviewed any of it.
- Scripts check finite cases. Section 6 says what was searched. No novelty is claimed.

**Results.**
- **The conjecture is false for every n >= 2.** Theorem 7 (example B) gives one C^infinity profile f, positive, convex, with f' < 0 on [0,1), for which D_R/(v_{M-n} - v_{M-1}) is unbounded for every n. This is proved in Lean. The profile has no singular part, and it is very flat at x = 1. The paper lists convex profiles with f'(1) = 0 as an open case of the conjecture, so it does not exclude them.
- **Corrected law.** The law holds in these cases, for every n >= 2:
  - f is C^1 and non-increasing with f'(1) < 0, whatever f does earlier. The constant is 1 + o(1) (Theorem 8a).
  - f is C^1 and non-increasing, and |f'(x)| is comparable to a power of 1-x near x = 1 (Theorem 8b).
  - The gaps between consecutive values are bounded above and below by the same power law, singular start included (Theorem 4). This covers all nine profiles tested in the paper. Two of them, exp(-5 sqrt x) and exponential order statistics, are listed as open for n >= 3. For these two the constant is 1 + o(1) (Theorem 5).
- **Key step, one line:** D_{r+1} <= max(delta_r, D_r - g_r), where g_r is the smallest gap in round r. **Not ours first:** Burak Arslan published it on
  24 December 2026 (Lemma A of https://zenodo.org/records/25613647), a day before this text; we found that record on the evening of the 25th. Arslan also bounds
  D_R in the open cases under finiteness conditions that are measured, not proved. The counterexample was not found anywhere (`../PRIOR-ART-2.md`). It sharpens the paper's Lemma 11, and Theorem 2 follows by induction.
- **Remark on the wording (example A).** As written, the condition beta >= 0 in the conjecture excludes nothing, because (19) bounds w only from above. This is a point about the statement, not about the idea.

## 1. The conjecture

Read on the page, from the formula source in the arXiv HTML of version 1 (Section III.4; form (19) is in Section III.3). Version 1 was the only version on 2026-12-25. The statement here is my restatement with every hypothesis and quantifier, not a transcript. Compare it with the page before quoting it.

**Setting.**
- M = nR items with values v_0, ..., v_{M-1} are picked in R rounds of n picks, one per player per round. T is the sum of the values.
- *Behind-first rule:* the players of each round pick in increasing order of their current gain, ties broken by index.
- D_r is the largest minus the smallest gain after r rounds. delta_r = v_{nr} - v_{nr+n-1} is the spread of round r (r = 0, ..., R-1). So v_{M-n} - v_{M-1} = delta_{R-1}.
- *Form (19):* v_k = a_M w(k) + f_r(k/M). Here f_r is in C^1([0,1]) with f_r'' in L^1(0,1), and w is a function of the pick index. For some β < 1, |w(k+1) - w(k)| <= C(k+1)^(β-1) and |w(k+2) - 2w(k+1) + w(k)| <= C(k+1)^(β-2).

**Conjecture 18.** Assume the values are positive, decreasing and of the form (19) with β >= 0. Then for every n >= 2 there is a constant C such that for all large M the behind-first rule gives D_R <= C (v_{M-n} - v_{M-1}) at every R. Consequently the worst-case normalised spread is at most C n (v_{M-n} - v_{M-1})/T.

**Points of reading that matter.**
- (19) bounds the differences of w from above only. Nothing bounds them, or the gaps of the values, from below.
- w = 0 is allowed: the paper tests the law on 1-x and (1-x)^2.
- "Decreasing" is taken as strictly decreasing, the reading that makes a counterexample harder.
- C may depend on n and on the profile, but not on M. A constant depending on n alone would be a stronger claim, so it is refuted too.
- After the conjecture the paper lists as open: n >= 3 with a singular part (it names exp(-5 sqrt x) and exponential order statistics); convex profiles with f'(1) = 0; and profiles neither convex nor concave.
- The abstract calls the law "proved for two players". Proposition 12(ii) proves it for n = 2 under two hypotheses: the margin has been caught up at some round, and delta_{r-1} <= 2 delta_r from then on. Examples A and B include n = 2 and violate these hypotheses, so they do not contradict Proposition 12. In A the margin is never caught up. In B the spread falls by more than a factor 2 from one round to the next near the end.

**The hypotheses, checked one by one.**

| Hypothesis | B: flat convex profile (the counterexample) | A: one valuable first item (remark on the wording) |
|---|---|---|
| positive | f >= 1 | v_{M-1} = 1/M > 0 |
| strictly decreasing | f' < 0 on [0,1) | every gap is 1/M, the first is 1 + 1/M |
| f_r in C^1([0,1]), f_r'' in L^1 | f_r = f is C^infinity | f_r(x) = 1 - x |
| w depends on k only | w = 0, as in the paper's own tests 1-x and (1-x)^2 | w(0) = 1, w(k) = 0 for k >= 1 |
| first differences of w | 0 | 1 at k = 0, else 0: C = 1 |
| second differences of w | 0 | 1 at k = 0, else 0: C = 1 |
| 0 <= β < 1 | any such β | any such β as written; not if β means the true exponent of w |
| a_M | any | 1 |
| every n >= 2, large M | fails for every n along infinitely many R | fails for every n and every R >= 2, with ratio > R/(n-1) |

## 2. The counterexample, and a remark on the wording

### B. A smooth convex profile, flat at the end

**Theorem 7.** There is a positive convex f in C^infinity[0,1] with f' < 0 on [0,1) such that, for v_k = f(k/M) and for every n >= 2, the ratio D_R/(v_{M-n} - v_{M-1}) is unbounded as R grows.

This settles one of the cases the paper lists as open, convex profiles with f'(1) = 0, in the negative for general f. For f' vanishing like a power, Theorem 8b settles it in the positive.

There are two proofs. The first is explicit and gives a rate. The second is shorter, gives existence only, and is the one checked in Lean.

**First proof (explicit).** Work with y = 1 - x and build psi(y) = -f'(1-y) from y = 1 down to y = 0.

*Data.*
- eps_j = 2^(-j^2) for j >= 0.
- n_0, n_1, ... is a sequence of integers with 2 <= n_j <= j + 2 in which every integer >= 2 occurs infinitely often (for example 2; 2, 3; 2, 3, 4; ...).
- chi: R -> [0,1] is non-decreasing and C^infinity, with chi = 0 on t <= 0 and chi = 1 on t >= 1.
- z_0 = 1, and for j >= 0: R_j = ceil(3/z_j), M_j = n_j R_j, w_j = 1/M_j, z_{j+1} = rho_j/R_j with rho_j in {1, 2} chosen below.

*Definition of psi.* psi(0) = 0, and for each j:
- psi = eps_j on [z_{j+1} + w_j, z_j];
- psi(y) = eps_{j+1} + (eps_j - eps_{j+1}) chi((y - z_{j+1})/w_j) on [z_{j+1}, z_{j+1} + w_j].

This is consistent: z_{j+1} + w_j <= (2 + 1/2)/R_j <= (5/6) z_j. Also z_{j+1} <= (2/3) z_j, so z_j -> 0 and psi is defined on [0,1]. It is non-decreasing, positive on (0,1], at most eps_j on [0, z_j], and so continuous at 0. Put f(1-y) = 1 + (integral of psi over [0,y]). Then f is C^1, positive and convex, and f' < 0 on [0,1).

*Smoothness.* On the j-th drop the i-th derivative of psi is at most c_i eps_j M_j^i, with c_i the maximum of |chi^(i)|. Elsewhere on (0,1] it is 0 for i >= 1. For j >= 1, z_j >= 1/R_{j-1}, so R_j <= 3R_{j-1} + 1 <= 4R_{j-1}. With R_0 = 3 this gives M_j <= 3(j+2)4^j, and eps_j M_j^i -> 0 as j -> infinity for each i. So every derivative of psi tends to 0 at y = 0, and psi is C^infinity on [0,1].

*The game of stage j.* Let n = n_j, R = R_j >= 3, M = M_j. The picks of round r have y = 1 - k/M in the interval [(R-r-1)/R + 1/M, (R-r)/R], whose length is (n-1)/M. Let e = (n-1) eps_j/M and e' = (n-1) eps_{j+1}/M.

- Rounds 0, ..., R-3 have y >= 2/R + 1/M. There psi is the same for both choices of rho_j, and does not involve later stages. Ranges depend only on differences of values within rounds, so X = D_{R-2} is already determined before rho_j is chosen.
- **If X >= e/2, choose rho_j = 2.** Rounds R-2 and R-1 lie in y <= 2/R = z_{j+1}, where psi <= eps_{j+1}, so their spreads are at most e'. By Lemma 1, D_R >= X - 2e' >= e/2 - 2e'.
- **If X < e/2, choose rho_j = 1.** Round R-2 lies in [1/R + 1/M, 2/R]. This is inside [z_{j+1} + w_j, z_j], because 2/R <= (2/3) z_j. So its spread is exactly e, and Lemma 1 gives D_{R-1} >= e - X > e/2. Round R-1 lies in y <= 1/R = z_{j+1}, so its spread is at most e', and D_R >= e/2 - e'.

In both cases 0 < delta_{R-1} <= e', so D_R/delta_{R-1} >= e/(2e') - 2 = 4^j - 2 for j >= 1. Each n equals n_j for infinitely many j, and R_j >= 3/z_j -> infinity. ∎

**Second proof (Baire's theorem).** It comes from the Lean file (which also allows R = 2 in step 2) and keeps the two cases of the first proof. For continuous h >= 0 on [0,1] let f_h(x) = 1 + (integral over s in [x,1] of the integral of h over [s,1]). Then f_h >= 1, f_h'' = h, f_h'(1) = 0, and f_h is convex and non-increasing. Fix n and let D_r(h) and L_R(h) be the range after r rounds and the last spread for v_k = f_h(k/M), M = nR.

1. *Continuity.* If every value changes by at most ε, then D_R changes by at most 2Rε. Indeed, after r rounds the two sorted lists of gains differ by at most rε in each place: a round adds the i-th value to the i-th smallest gain, and sorting two lists does not increase their largest difference. So D_R(h) and L_R(h) are continuous in h for the sup norm. In the same way, D_r depends only on the differences of values inside rounds, and not on how ties are broken.
2. *Two cases.* Let R >= 3, let h vanish on [1 - 2/R, 1], and let μ > 0. For i = 1, 2 let h_i = h + μ B_i, where B_1 and B_2 are translates of one smooth bump, positive exactly on the open interval of length 1/M that ends at 1 - i/R. The picks of rounds 0, ..., R-3 have x <= 1 - 2/R - 1/M. There both bumps lie to the right, so f_h1 and f_h2 have the same derivative, and by step 1 the same X = D_{R-2}.
   - If X > 0, take h_2. Its profile is constant on [1 - 2/R, 1], so the last two rounds have spread 0, and Lemma 1 gives D_R = X > 0.
   - If X = 0, take h_1. On the picks of round R-2 the slope is -μ times the integral of B_1, so delta_{R-2} > 0, and Lemma 1 gives D_{R-1} = delta_{R-2}. The last round has spread 0, so D_R = delta_{R-2} > 0.

   In both cases D_R > 0 and the last spread is 0.
3. *The space.* List the bumps B_{n,R,i} of step 2 for all n >= 2, R >= 3 and i = 1, 2 in one sequence, and let ψ_q be the q-th bump times a constant c_q > 0 so small that all derivatives of ψ_q of order at most q are at most 2^(-q). For a in the space K of all sequences with terms in [0,1], the sum h_a = Σ a_q ψ_q is C^infinity, and a -> h_a is continuous from the product topology to the sup norm. K is compact and metrizable, so Baire's theorem holds in it.
4. *Open dense sets.* For n >= 2 and N >= 1 let U_{n,N} be the set of a in K with D_R(h_a) > N L_R(h_a) for some R >= N. It is open by steps 1 and 3. It is dense: a basic open set restricts only finitely many coefficients. Keep those and set all others to 0. Then h_a vanishes near x = 1, hence on [1 - 2/R, 1] for all large R, and for large R the bumps B_{n,R,1} and B_{n,R,2} are not among the restricted ones. For small μ, step 2 says which of them to add. The set V_N of all a with a positive coefficient at some B_{2,R,1}, R >= N, is also open and dense.
5. *Conclusion.* By Baire's theorem some a lies in all U_{n,N} and all V_N. Let f = f_{h_a}. By the V_N, h_a is not identically 0 on any [s,1] with s < 1, so f' < 0 on [0,1) and every last spread is positive. By the U_{n,N}, for every n >= 2 and every N there is an R >= N with D_R > N (v_{M-n} - v_{M-1}). ∎

**Exact values (first proof).** `counterexamples.py` builds the version with chi(t) = t and a single n. That f is C^1, f'' is in L^1, and all values are rational. For n = 2:

| R | 3 | 5 | 8 | 12 | 18 | 27 |
|---|---|---|---|---|---|---|
| D_R / last spread | 23.2 | 697 | 1.77e5 | 1.34e7 | 5.89e9 | 1.09e13 |

These are the profile's own values. The script builds 14 stages, and the last drop then lies below y = 1/M, where no pick of these games falls. (An earlier version of this file cut the profile after 6 stages, which made the entries at R = 18 and 27 wrong.) The values for n = 3 and 5 are similar.

**A natural example, numerical only.** f(x) = exp(-2/(1-x)) is C^infinity on [0,1], convex and strictly decreasing, and positive on [0,1). Computed with 400 digits for n = 2, log10 of the ratio is 5.6, 12.8, 28.8, 61.9 and 95.0 at R = 10, 20, 40, 80 and 120. For n = 3 and 5 it is nearly the same. I have no proof that the ratio is unbounded for this f. The example was suggested by the referee agent.

### A. Remark on the wording: one valuable first item

    v_k = 1 - k/M  for k >= 1,     v_0 = 2.

As written, this satisfies every hypothesis: f_r(x) = 1 - x, a_M = 1, w = (1, 0, 0, ...), and the differences of w satisfy the bounds with C = 1 and every β in [0,1), for instance β = 0.

**Claim.** For every n >= 2 and R >= 2: D_R > 1/n, while the last spread is (n-1)/(nR). So the ratio exceeds R/(n-1).

*Proof.* In one round the range falls by at most the spread of that round (Lemma 1 below, or the paper's Proposition 10). Hence

    D_R >= delta_0 - (delta_1 + ... + delta_{R-1}) = 1 + (n-1)/M - (R-1)(n-1)/M = 1/n + 2(n-1)/(nR).

Divide by (n-1)/M. ∎

**What this shows, and what it does not.**
- (19) bounds the differences of w only from above. A w with a smaller true exponent also satisfies (19) with β = 0, so "β >= 0" excludes nothing as written.
- The paper's own scale-free values (k+1)^(-α) show the same. With a_M = 1 and f_r = 0 their first and second differences are at most α/(k+1) and α(α+1)/(k+1)^2, so they satisfy (19) with β = 0. Yet the paper says that the law fails for them and that β >= 0 is there to exclude them.
- **The author can fairly answer that A was meant to be excluded**, with β read as the true exponent of w. A shows a gap in the wording and is not evidence against the idea. The refutation rests on B.
- What A does show about the law: a large first spread has to be repaid by the later rounds, so some lower bound on the later gaps, or some limit on the first spreads, must be a hypothesis.

For n = 2, D_R = 1/2 + 1/R and the ratio is exactly R + 2.

## 3. The corrected law

**Setting for this section.** n >= 2, R >= 1, M = nR.
- The values are real numbers with v_{nr} >= v_{nr+1} >= ... >= v_{nr+n-1} inside each round r. Nothing is assumed about signs or about different rounds.
- delta_r = v_{nr} - v_{nr+n-1}, and g_r >= 0 is the smallest of the n-1 consecutive gaps inside round r. For n = 2, g_r = delta_r.
- Before each round the players are put in increasing order of gain. **Ties may be broken in any way**, even differently in each round.
- D_0 = 0. An empty sum is 0.

### Lemma 1 (one round)

    |D_r - delta_r| <= D_{r+1} <= max(delta_r, D_r - g_r).

*Proof.* Number the players 1, ..., n in the order in which they pick in round r, so their gains satisfy G_1 <= ... <= G_n. Player i receives w_i, with w_1 >= ... >= w_n. For i < j let

    u_ij = (G_i + w_i) - (G_j + w_j) = (w_i - w_j) - (G_j - G_i).

Here w_i - w_j is a sum of j - i >= 1 consecutive gaps of the round, so g_r <= w_i - w_j <= delta_r. Also 0 <= G_j - G_i <= D_r. Therefore u_ij <= delta_r and -u_ij <= D_r - g_r. Since n >= 2, D_{r+1} is the maximum of |u_ij| over the pairs i < j, which gives the upper bound. The pair (1, n) gives |u_1n| = |delta_r - D_r|, the lower bound. ∎

The paper's Lemma 11 is the upper bound with D_r in place of D_r - g_r.

### Theorem 2 (bound for every game)

    D_R <= max over 0 <= r < R of [ delta_r - (g_{r+1} + g_{r+2} + ... + g_{R-1}) ].

*Proof.* Induction on R. For R = 1, Lemma 1 with D_0 = 0 gives D_1 <= max(delta_0, -g_0) = delta_0. If the bound holds for R rounds, then D_{R+1} <= max(delta_R, D_R - g_R). The first entry is the new term r = R, and the second is at most the old maximum with g_R subtracted from every term. ∎

**Lower bound.** Lemma 1 also gives D_{r+1} >= D_r - delta_r, hence D_R >= D_r - (delta_r + ... + delta_{R-1}) for every r. With r = 1 and D_1 = delta_0 this is the paper's Proposition 10 for this rule.

### Lemma 3 (a sum)

Let a be real, b >= 0 and Λ > 0. For R >= 1 and 1 <= t <= R put H(t) = t^(b-1) (R+1-t)^(a-1). There is L = L(a, b, Λ), not depending on R, such that for all R >= 1 and 1 <= p <= R:

    if H(p) > (1/Λ) (H(p+1) + ... + H(R)),  then  H(p) <= L R^(b-1).

*Proof.* Let S be the sum and q = R + 1 - p >= 1. Assume H(p) > S/Λ. Put Λ' = 2^|a-1| Λ and ρ = 4 exp(Λ').

*Step 1: R <= ρp.* If p > R/2 this is clear. Let p <= R/2 and let T be the integer part of (R+1)/2, so T >= p.
- For p < t <= T, both R+1-t and q lie in [(R+1)/2, R]. So (R+1-t)^(a-1) >= 2^(-|a-1|) q^(a-1).
- Since b >= 0 and t >= p, t^(b-1) = p^(b-1) (t/p)^(b-1) >= p^(b-1) (p/t). **This is the only use of b >= 0.**
- So S >= 2^(-|a-1|) H(p) p (1/(p+1) + ... + 1/T) >= 2^(-|a-1|) H(p) p ln((T+1)/(p+1)).
- With H(p) > S/Λ this gives p ln((T+1)/(p+1)) < Λ'. Hence R/2 < T + 1 < (p+1) exp(Λ'/p) <= 2p exp(Λ'), so R < ρp.

*Step 2: if a >= 1, then q <= Q := 1 + 2^(a-1) a Λ ρ^|b-1|.* For p < t <= R, step 1 gives 1 <= t/p <= ρ, so t^(b-1) >= ρ^(-|b-1|) p^(b-1). As t runs over p+1, ..., R, R+1-t runs over q-1, ..., 1. So S >= ρ^(-|b-1|) p^(b-1) (1^(a-1) + ... + (q-1)^(a-1)) >= ρ^(-|b-1|) p^(b-1) (q-1)^a / a. If q >= 2, then q <= 2(q-1), and H(p) > S/Λ gives 2^(a-1) (q-1)^(a-1) >= q^(a-1) > (q-1)^a / (a Λ ρ^|b-1|). So q - 1 < 2^(a-1) a Λ ρ^|b-1|.

*Step 3.* By step 1, p^(b-1) <= ρ^|b-1| R^(b-1). If a < 1 then q^(a-1) <= 1. If a >= 1 then q^(a-1) <= Q^(a-1). So L = ρ^|b-1| for a < 1 and L = ρ^|b-1| Q^(a-1) for a >= 1. ∎

### Theorem 4 (end-of-game law under two-sided gap bounds)

Let n >= 2, a real, b >= 0 and 0 < c <= C. There is a constant K, depending only on n, a, b and C/c, with the following property. Let R >= 1, let λ > 0, and let the values satisfy

    (G)   c λ (k+1)^(b-1) (M-k)^(a-1)  <=  v_k - v_{k+1}  <=  C λ (k+1)^(b-1) (M-k)^(a-1)      for 0 <= k <= M-2.

Then D_R <= K (v_{M-n} - v_{M-1}).

No "large M" is needed, and λ may depend on M.

*Proof.* Let E = n^(|a-1| + |b-1|). Write a round as r = p - 1 with 1 <= p <= R, and q = R + 1 - p. The gaps inside round r have k = n(p-1), ..., n(p-1) + n - 2. For these,

    p <= n(p-1) + 1 <= k + 1 <= np - 1 < np     and     q <= n(q-1) + 2 <= M - k <= nq.

So (k+1)^(b-1) (M-k)^(a-1) lies between H(p)/E and E H(p), with H as in Lemma 3. Therefore

    g_r >= (c/E) λ H(p)     and     (n-1)(c/E) λ H(p) <= delta_r <= (n-1) C E λ H(p).

Put Λ = (n-1)(C/c)E^2. The bracket of Theorem 2 for this r is at most (n-1) C E λ [ H(p) - (H(p+1) + ... + H(R))/Λ ]. If it is positive, Lemma 3 bounds it by (n-1) C E λ L R^(b-1). Since H(R) = R^(b-1), delta_{R-1} >= (n-1)(c/E) λ R^(b-1). So every bracket is at most K delta_{R-1} with K = (C/c) E^2 L, and Theorem 2 finishes the proof. ∎

The proof uses (G) only for gaps inside rounds.

### Theorem 5 (constant 1)

Fix n, b >= 0 and 0 < c <= C. For each R let values be given that satisfy (G) with a = 1 and some λ = λ_R. Suppose that delta_{R-1-j}/delta_{R-1} -> 1 as R -> infinity for each fixed j. Then

    limsup over R of D_R/(v_{M-n} - v_{M-1}) <= 1.

*Proof.* By steps 1 and 2 of Lemma 3 with a = 1, a positive bracket in Theorem 2 has q <= Q, with Q independent of R. So it belongs to a round r = R - 1 - j with 0 <= j = q - 1 <= Q - 1. Such a bracket is at most delta_{R-1-j}. These are finitely many j, so the maximum is at most (1 + o(1)) delta_{R-1}. ∎

The constant 1 cannot be lowered: for v_k = 1 - k/M the picks of consecutive rounds are reversed, so D_r alternates between delta and 0, and D_R = delta_{R-1} for every odd R.

### Theorem 8 (only the end of the profile matters)

Let f be C^1 on [0,1] and non-increasing, let v_k = f(k/M), and fix n >= 2.

**(a)** If f'(1) < 0, then limsup of D_R/(v_{M-n} - v_{M-1}) as R -> infinity is at most 1.

**(b)** Suppose that c(1-x)^(a-1) <= |f'(x)| <= C(1-x)^(a-1) on [1-η, 1], for some a >= 1, 0 < c <= C and 0 < η < 1. Then there is a K depending only on n, a and C/c with D_R <= K (v_{M-n} - v_{M-1}) for all large R.

Nothing is assumed about convexity, and f may be constant on intervals away from x = 1. Part (a) was suggested by the referee agent, together with the principle below. Part (b) is an extension that the referee has not seen; the main session checked both proofs.

*Principle.* Let 0 <= r0 < R and K >= 1. If delta_r <= g_{r0} + ... + g_{R-1} for every r < r0, and delta_r <= K delta_{R-1} for every r >= r0, then D_R <= K delta_{R-1}. Indeed, in Theorem 2 the brackets with r < r0 are <= 0, because the subtracted sum contains g_{r0}, ..., g_{R-1}. The others are at most delta_r <= K delta_{R-1}.

*Proof of (a).* Let m = |f'(1)|, B = max|f'| and J = ceil(2(n-1)B/m). Take r0 = R - J with R > J.
- The picks of rounds r >= r0 have x >= 1 - J/R. For large R, |f'| >= m/2 on [1 - J/R, 1], by continuity. So g_r >= m/(2M) for these J rounds, and g_{r0} + ... + g_{R-1} >= Jm/(2M) >= (n-1)B/M.
- Every round has delta_r <= (n-1)B/M, by the mean value theorem. So the first condition holds.
- For r >= r0, delta_r = (n-1)|f'(ξ_r)|/M with ξ_r in [1 - J/R, 1]. So K_R = max over r >= r0 of delta_r/delta_{R-1} tends to 1, and the second condition holds with K = K_R >= 1. ∎

*Proof of (b).* Let B = max|f'| and r0 = ceil((1-η)R), with R large enough that r0 < R. For a round r >= r0 put q = R - r.
- *Gaps.* A gap inside round r is |f'(ξ)|/M with (M-k-1)/M <= 1 - ξ <= (M-k)/M and n(q-1) + 2 <= M - k <= nq. So q/M <= 1 - ξ <= nq/M, and ξ >= r0/R >= 1 - η. Since a >= 1, the gap lies between c q^(a-1) M^(-a) and C (nq)^(a-1) M^(-a). Hence g_r >= c q^(a-1) M^(-a), delta_r <= (n-1) C (nq)^(a-1) M^(-a), and delta_{R-1} >= (n-1) c M^(-a).
- *Rounds r >= r0.* The bracket of Theorem 2 is at most (n-1) C (nq)^(a-1) M^(-a) - c M^(-a) (1^(a-1) + ... + (q-1)^(a-1)), and the last sum is at least (q-1)^a/a. If the bracket is positive and q >= 2, then q <= 2(q-1) gives q - 1 < Λ := (n-1) a (2n)^(a-1) C/c. So a positive bracket has q <= Q := 1 + Λ, and it is at most delta_r <= K delta_{R-1} with K = (C/c)(nQ)^(a-1).
- *Rounds r < r0.* Here delta_r <= (n-1)B/M, which tends to 0. The subtracted sum contains g_{r0} + ... + g_{R-1} >= c M^(-a) (R - r0)^a/a >= c M^(-a) (ηR - 1)^a/a, which tends to c (η/n)^a/a > 0. So these brackets are negative for all large R. ∎

The constant 1 in (a) cannot be lowered, as 1 - x shows. Part 4 of `test_theorem.py` checks Theorem 2 and shows the ratios for three profiles that are neither convex nor concave, two of them constant on an interval.

### Which profiles are covered

| Profile (all nine tested in the paper) | Gap v_k - v_{k+1} | (a, b) | Law | limsup <= 1 |
|---|---|---|---|---|
| 1-x | 1/M | (1, 1) | yes | yes |
| exp(-x), exp(-5x) | \|f'(ξ)\|/M | (1, 1) | yes | yes |
| 1-x^2 | (2k+1)/M^2 | (1, 2) | yes | yes |
| sqrt(1-x): **not of the form (19)**, since f' is unbounded at x = 1 | between 1/2 and 1 times (M-k)^(-1/2) M^(-1/2) | (1/2, 1) | yes | yes, by concavity, see below |
| (1-x)^2 | (2(M-k)-1)/M^2 | (2, 1) | yes | no: 4/3 at n = 2 |
| (1+cos πx)/2 | sin(π/2M) sin((k+1/2)π/M) | (2, 2) | yes | see the paper's Proposition 17 |
| exp(-5 sqrt x) | between constants times (M(k+1))^(-1/2) | (1, 1/2) | yes | yes |
| exponential order statistics, H_M - H_k | 1/(k+1) | (1, 0) | yes | yes |

- *Cosine:* for 0 <= θ <= π, θ(π-θ)/π <= sin θ <= 4θ(π-θ)/π^2. With θ = (k+1/2)π/M, the gap is between constants times (k+1/2)(M-k-1/2)/M^3 for M >= 2. For k <= M-2 the product (k+1/2)(M-k-1/2) is between 3/8 and 1 times (k+1)(M-k).
- *sqrt(1-x):* the paper tested this profile, but it is not C^1 at x = 1, so the conjecture does not speak about it. Theorem 4 still applies. The spreads increase with r, so D_R <= delta_{R-1} follows from Theorem 2 alone. The same holds for all concave values.
- *General C^1 profiles* are covered by Theorem 8. If f' < 0 on all of [0,1], then (G) holds with a = b = 1, c = min|f'|, C = max|f'| and λ = 1/M, and Theorem 5 applies too.
- *(1-x)^2 with n = 2.* In units of 1/M^2 the round j places before the last has delta = g = 4j + 3. The bracket of Theorem 2 is 3 + 3j - 2j^2, that is 3, 4, 1 and then negative. So **D_R <= (4/3) delta_{R-1} for every R >= 1**. Equality holds at R = 2 (values 16, 9, 4, 1: D_2 = 4, last spread 3), and exact computation shows it at every R = 2 mod 4 up to 398. This proves the constant 4/3 that the paper observed for this profile at n = 2.

### Theorem 6 (a version without gaps, for rounds with equal values)

If some g_r = 0, Theorem 2 loses the repayment of that round. The next bound uses only the spreads. With m = n/2:

    D_R <= max over 0 <= r < R of [ m^(5/2) delta_r - (1/2) m^(-3/2) (delta_{r+1} + ... + delta_{R-1}) ].

*Proof.* Let S_r be the sum of the squared deviations of the gains from their mean after r rounds, and σ_r = sqrt(S_r).
1. Number the players as in Lemma 1. Let x_i be the centred gains (increasing) and y_i the centred round values (decreasing). Then S_{r+1} = S_r + 2 Σ x_i y_i + Σ y_i^2.
2. For centred vectors, n Σ x_i y_i = Σ_{i<j} (x_i - x_j)(y_i - y_j). Every term is <= 0, and the pair (1, n) contributes -D_r delta_r. So 2 Σ x_i y_i <= -(2/n) D_r delta_r.
3. Numbers in an interval of length ℓ have squared deviations from their mean summing to at most nℓ^2/4. So Σ y_i^2 <= n delta_r^2/4, and S_r <= n D_r^2/4, that is D_r >= 2σ_r/sqrt(n).
4. Hence S_{r+1} <= φ(σ_r) with φ(σ) = σ^2 - 4 n^(-3/2) σ delta_r + n delta_r^2/4.
5. *If σ_r > (n^(5/2)/8) delta_r:* then n delta_r^2/4 <= 2 n^(-3/2) σ_r delta_r, so S_{r+1} <= σ_r^2 - 2 n^(-3/2) σ_r delta_r <= (σ_r - n^(-3/2) delta_r)^2. The number squared is >= 0 because n^4 >= 8. So σ_{r+1} <= σ_r - n^(-3/2) delta_r.
6. *If σ_r <= (n^(5/2)/8) delta_r:* φ is convex, so it is at most the larger of its values at the ends of [0, (n^(5/2)/8) delta_r]. These are (n/4) delta_r^2 and (n^5/64 - n/4) delta_r^2. Both are at most (n^5/64) delta_r^2, because n^4 >= 16. So σ_{r+1} <= (n^(5/2)/8) delta_r.
7. Round 0 is in case 6, since σ_0 = 0. Let r be the last round in case 6. Then σ_R <= (n^(5/2)/8) delta_r - n^(-3/2) (delta_{r+1} + ... + delta_{R-1}).
8. Finally D_R^2 = (x_n - x_1)^2 <= 2 S_R. Multiply step 7 by sqrt(2): sqrt(2) n^(5/2)/8 = m^(5/2) and sqrt(2) n^(-3/2) = (1/2) m^(-3/2). ∎

So the law of Theorem 4 also holds, with another constant, if (G) is replaced by the same two-sided power bounds on the round spreads delta_r alone.

## 4. Where the hypotheses are sharp

- **Lower bounds on the gaps are needed in Theorem 4.** Example A satisfies (G) with a = b = 1, λ = 1/M, c = 1 and C = M + 1. So K must grow with C/c, and an upper bound alone gives nothing.
- **b >= 0 is needed.** For any b < 0 and n >= 2 take gaps (k+1)^(b-1) for k >= 1 and first gap ζ(1-b). This satisfies (G) with a = 1, λ = c = 1, C = ζ(1-b). By the lower bound D_R >= ζ(1-b) - Σ_{k>=1} (k+1)^(b-1) >= 1, while the last spread tends to 0. This is the paper's scale-free regime.
- **b = 0 is included.** The sum of 1/k diverges, so the first rounds are repaid in the end, but this can take a number of rounds exponential in C/c.
- **The end exponent a must stay bounded.** For n = 2, R = 2 and (1-x)^a the ratio is (4^a - 3^a)/(2^a - 1) - 1, which tends to infinity with a. Theorem 7 is the limiting case.
- **Theorem 2** is an equality for many games: every game of one round, (1-x)^2 with n = R = 2, and about a quarter of the random rounds in the tests.

## 5. What is still open

1. The exact condition at the end when f'(1) = 0. Power behaviour suffices (Theorem 8b), and some infinitely flat profiles fail (Theorem 7). I have not shown that every infinitely flat one fails, not even exp(-2/(1-x)).
2. Best constants when a > 1. For (1-x)^2, Theorem 2 gives 2.5 at n = 3 and 4.67 at n = 5. The largest ratios seen for R = 97 to 128 are 1.00 and 1.04.
3. How large M must be in Theorem 5. The proof charges only the smallest gap of a round for the repayment, so it starts late. For exponential order statistics with n = 5, the bound of Theorem 2 is 186 last spreads at R = 128, 3728 at R = 10^4 and 1 at R = 10^5, while the true ratio near R = 128 is 0.50. For exp(-5 sqrt x) it reaches 1 by R = 1024 for n = 3 and 5 (floating point). The constant K of Theorem 4 is explicit but far too large to be useful.
4. The size of D_R when b < 0, beyond the round bound.
5. The paper's statements about random values (its Proposition 19 and Section IV) are not touched here.
6. Independent human review, above all of section 1 and the Lean definitions against the paper's page. Theorems 4, 5, 6 and 8 are not in Lean.

## 6. Related work, and what was searched

All on 2026-12-25. Pages other than the paper itself were read through a page tool that summarises.

**The rule is old in scheduling.** It is the LD algorithm of Coffman and Sethi (Acta Informatica 6, 1976, 1-14), up to a final reversal of the schedule: jobs are taken in ranks of m, largest rank first, and inside a rank the largest job goes to the least loaded machine. It is also called restricted LPT (RLPT). The paper does not mention this literature. The words "scheduling" and "LPT" do not occur in it.

**What that literature gives, as far as I could read it.**
- Ravi, Tuncel and Huang (arXiv:1312.3345), Lemma 10, and Ravi and Tuncel (arXiv:1505.01005), Lemma 5. For a minimal counterexample to a makespan conjecture, the least final load is at least the makespan minus the largest rank spread over ranks 2, ..., k. This is close to the consequence D_R <= max delta_r of the paper's Lemma 11.
- Neither text, as summarised, has a bound that subtracts a gap, as Lemma 1 and Theorem 2 do. Their aim is the ratio of makespans, not the final range.
- Coffman, Frederickson and Lueker (Math. Oper. Res. 9, 1984, 260-266) and Tsai (SIAM J. Comput. 21, 1992, 59-64) study expected or almost sure differences for random values. That is according to Wikipedia's article on balanced number partitioning, which lists no deterministic bound on the difference.
- Loulou (Math. Oper. Res., 1984) has deterministic bounds for LPT and an online rule RLP; the record I read does not state them.
- Walter (Cent. Eur. J. Oper. Res. 21, 2013, 125-139) compares LPT and RLPT for the smallest load.

**Not readable, so unchecked:** the full texts of Coffman-Sethi, Coffman-Frederickson-Lueker, Tsai, Loulou and Walter. The SIAM, INFORMS, CORE and zbMATH pages refused the request (403), and Semantic Scholar was rate-limited (429). I did not try again.

**Searched for the conjecture itself:**
- arXiv listing: version 1 only.
- Zenodo record of the paper (10.5281/zenodo.25454263): one version listed (3.0, 20 December 2026). Its description mentions no correction.
- GitHub issues for "2612.33660": 0 results.
- Web searches for the title, the arXiv number, "behind-first" and "end-of-game law": nothing on this paper.
- Citing papers: not checked, because Semantic Scholar was unavailable. The paper is five days old.

**Conclusion.** I found no earlier refutation of Conjecture 18 and no earlier statement of Theorem 2. Lemma 1 is so short that it may well be known in the scheduling literature I could not read. Before anyone calls it new, a person with library access should check those five papers.

## 7. Files and checks

- `counterexamples.py`: examples B and A in exact rational arithmetic, and exp(-2/(1-x)) with 400-digit decimals. Standard library, about 30 seconds.
- `check_independent.js`: examples B and A again, in JavaScript with integers only. It shares no code with the Python script and represents the game differently (a sorted list of gains, no players). For example B it takes the drop positions (rho = 2 at every stage) as given and tests the result.
- `test_theorem.py`: about 20 seconds.
  - Lemma 1, Theorem 2 and Theorem 6 on 60,000 random games with ties: 391,353 rounds, no violation.
  - The nine profiles for n = 2, 3, 5 and R = 97 to 128. The ratios agree with those the paper reports for R in (512, 1024].
  - Lemma 3, steps 1 and 2, on random exponents.
  - Three non-increasing profiles of the kind in Theorem 8, in exact arithmetic.
- `REFEREE.md`: report of the referee agent on the version of 18:41. This version follows it.
- `lean/`: Theorem 7 (second proof), Lemma 1, Theorem 2 and example A. `lean/README.md` lists the theorems and the choices made in the definitions. I compiled the file on 2026-12-25 after part 5 was added: no errors, and only the three standard axioms.
