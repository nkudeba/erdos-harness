# Referee report on turn-orders/RESULTS.md

Written 25 December 2026, 18:42 to about 18:55 Toronto time. Status: complete. No human has checked this report.

## Step 1. The paper's Conjecture 18, read before opening any file of ours

Source: arXiv:2612.33660v1, HTML version. My page tool passes the text through a small model, so I asked
several overlapping narrow questions. Confidence is given per item.

- Setting (Sec. II; high confidence). n players, M = nR picks, R rounds, common values
  v_0 >= v_1 >= ... >= v_{M-1} > 0. Weak order in the setting; positive values.
- Behind-first rule (Sec. III.4; high). In every round the players pick in increasing order of current gain,
  ties by player index; the j-th picker of round r gets v_{nr+j-1}.
- D_r = max gain - min gain after r rounds; delta_r = v_{nr} - v_{nr+n-1} (high). So
  v_{M-n} - v_{M-1} = delta_{R-1}, the spread inside the last round.
- Form (19) (high on the formula, medium on what is meant to be uniform): v_k = a_M w(k) + f_r(k/M),
  with f_r in C^1[0,1], f_r'' in L^1(0,1), and for some beta < 1 and a constant C
  |w(k+1)-w(k)| <= C (k+1)^{beta-1}, |w(k+2)-2w(k+1)+w(k)| <= C (k+1)^{beta-2}.
  w is a function of the pick index only; the paper states no restriction on a_M that I could find
  (its examples: -5 M^{-1/2}, -1, 1, and ~M^{1/a}). No size condition on w(0) or v_0, no slope condition at 1.
- Conjecture 18 (high on hypotheses and conclusion). Values positive, decreasing, of the form (19) with
  beta >= 0. For every n >= 2 there is a constant C such that for all large M, behind-first gives
  D_R <= C (v_{M-n} - v_{M-1}) at every R; hence the normalised worst-case spread is at most
  C n (v_{M-n} - v_{M-1})/T. The value sequence is fixed first, so C may depend on it and on n (my reading:
  the sentence order supports it; the text does not say so explicitly). "Large M" is explicit.
- Discussion after it (high). C = 4/3 is enough in all runs, R in (512,1024], n = 2,3,5,10, nine profiles:
  1-x, 1-x^2, 1-x sqrt(1-x), (1-x)^2, e^{-x}, e^{-5x}, e^{-5 sqrt x}, the cosine, exponential order
  statistics. Open cases named by the paper: singular part with n >= 3; convex with f'(1) = 0; neither convex
  nor concave. So profiles flat at the end are INSIDE the conjecture on the paper's own account.
- Anything that excludes a very valuable first item? The paper says beta >= 0 is needed because for beta < 0
  the round bound (Prop. 10: D_R >= (v_0 - v_{n-1}) - sum_{r>=1} delta_r) keeps the spread large, and says this
  bound is empty when beta >= 0. That is the author's INTENDED exclusion, but (19) only bounds w from above, so
  a w with small beta also satisfies (19) with beta = 0. See Step 2.
- Anything that excludes an infinitely flat end? I found nothing.

## Verdicts, worst first

| Item | Verdict |
|---|---|
| Counterexample A as a refutation of what the author means | weak: it satisfies the hypotheses as written, but the author would reasonably answer "excluded by beta >= 0" |
| "The nine profiles" as cases of the conjecture | small inaccuracy: sqrt(1-x) is not of the form (19) at all, because f' is infinite at 1. Theorem 4 still covers it |
| Ratios quoted under Theorem 7 for R = 18 and 27 | inaccurate label: they belong to a profile cut after 6 stages, not to the f of the theorem |
| Counterexample A as mathematics | correct |
| Theorem 7 / counterexample B | correct, and it refutes the conjecture on any fair reading |
| Lemma 1, Theorem 2, lower bound | correct |
| Lemma 3 | correct |
| Theorem 4, Theorem 5, Theorem 6 | correct |
| Table of nine profiles | correct, all nine, every n >= 2 |
| (1-x)^2, n = 2, constant 4/3 | correct |
| Section 4 (sharpness) and the numbers in Section 5 that I recomputed | correct |

I found no wrong statement in any proof.

## Step 2. Restatement compared, and do the counterexamples meet every hypothesis?

The restatement in RESULTS.md agrees with my own reading on every point: setting, rule, ties, D_r, delta_r, form (19),
beta < 1 with beta >= 0, order of quantifiers, "for all large M", "at every R", the open cases, Propositions 10 and 12.
It takes "decreasing" as strict, which is the harder reading. Remaining doubt: both of us read the page through a tool
or by eye, and the paper does not say in words what C may depend on. B refutes both readings of C.

One apparent difference, resolved. My tool printed one tested profile as "1-x sqrt(1-x)"; RESULTS.md has sqrt(1-x).
RESULTS.md is right. 1 - x sqrt(1-x) increases on (2/3, 1), so it is not a decreasing profile, and the paper
calls the profile concave with worst ratios 0.65 to 0.71; I compute 0.677, 0.690, 0.706 for sqrt(1-x) at n = 2, 3, 5.

**A (one valuable first item).** Literally meets every hypothesis: positive, strictly decreasing, f_r = 1-x, a_M = 1,
w = (1,0,0,...), both difference bounds with C = 1 and beta = 0. But (19) bounds w only from above, so the literal
condition "beta >= 0" excludes nothing. The paper's own scale-free values (k+1)^(-alpha) also satisfy (19) with beta = 0
(I checked the constants for alpha = 1/2, 1, 2: all below 1), and the paper itself says the law fails for them. So the
author plainly means beta to be the true exponent of w. On that reading A has no beta >= 0 and is excluded.
**The author could reasonably say "obviously excluded".** A shows a defect in the wording, not a failure of the idea.
RESULTS.md says this in one sentence; it should lead with B and present A as a remark on the wording.

**B (flat smooth convex profile).** Meets every hypothesis on any reading: w = 0 (as for the paper's own test cases 1-x and
(1-x)^2), f is C^infinity on [0,1], positive, f' < 0 on [0,1), convex. One f works for all n and C may depend on f.
The paper lists convex profiles with f'(1) = 0 as open, so it does not consider them excluded. **The author could not say
"obviously excluded".** They could say that B is artificial. That answer is weak too: for the natural profile
f(x) = exp(-2/(1-x)) (C^infinity, convex, decreasing; add 1 if f(1) > 0 is wanted) I find, with 40 digits to spare in the
precision, log10 of D_R/(last spread) = 5.6, 12.8, 28.8, 61.9, 95.0 at R = 10, 20, 40, 80, 120 for n = 2, nearly the same for
n = 3 and 5, and no small value at any R from 20 to 60. This is numerical evidence, not a proof, but it is the example to
show a reader first.

## Step 3. Proofs, line by line

**Counterexample A.** delta_0 = 1 + (n-1)/M, delta_r = (n-1)/M after that, so D_R >= 1 - (R-2)(n-1)/(nR) = 1/n + 2(n-1)/(nR). Correct.
Exact check for n = 2..8, R = 2..40: no failure; n = 2 gives D_R = 1/2 + 1/R and ratio R + 2 exactly. The unproved remark (even
R <= 28, n <= 7) also holds in my runs.

**Lemma 1, Theorem 2, lower bound.** Correct. For i < j, g_r <= w_i - w_j <= delta_r and 0 <= G_j - G_i <= D_r give both bounds; the
induction is right, including R = 1 and ties. Exact test: 54,240 random games (269,644 rounds; n = 2 to 8; ties, negative
values, values from 2^-30 to 2^30, non-monotone between rounds, three tie rules): 0 violations.

**Lemma 3.** Correct. Points I tried to break: T >= p and T + 1 > R/2 hold; (R+1-t)/q lies in (1/2, 1), so 2^(-|a-1|) is right for both signs
of a-1; (t/p)^(b-1) >= p/t is exactly b >= 0; the integral comparison in step 2 needs a >= 1 and has it; p = R (empty sum) is
covered because L >= 1; step 3 is right for b < 1 and b >= 1. Test of all three steps with their explicit rho, Q, L: 60,903 choices
of (a, b, Lambda, R), a from -4 to 6, b from 0 to 4 with b = 0 and 10^-6 included, Lambda from 10^-3 to 10^3, R up to about 4000: 0
violations. Negative control b = -1/2: the bound grows like R^(3/2), so the test can fail.

**Theorem 4.** Correct. p <= k+1 <= np and q <= M-k <= nq hold for the gaps inside a round (n = 2 included); Lambda = (n-1)(C/c)E^2 and
K = (C/c)E^2 L follow. No "large M" is needed.

**Theorem 5.** Correct. With a = 1, step 2 gives q <= Q independent of R, and only finitely many brackets remain.

**Theorem 6.** Correct. I recomputed the constants: phi at the right end is (n^5/64 - n/4) delta^2; n^4 >= 8 and n^4 >= 16 hold for n >= 2;
sqrt(2) n^(5/2)/8 = m^(5/2); sqrt(2) n^(-3/2) = m^(-3/2)/2. 0 violations in the same 54,240 games.

**Theorem 7.** Correct. Checked: z_{j+1} + w_j <= (5/6) z_j; the pieces fit at every z_j; all derivatives tend to 0 at y = 0, so f is
C^infinity there; X does not depend on rho_j (also confirmed numerically to 10^-45); in the case rho_j = 1 round R-2 lies in the flat
piece because 2/R_j <= (2/3) z_j; both cases give ratio >= 4^j - 2; each n occurs infinitely often. My own construction with a smooth
chi (one f for all n, 60 digits, cut after 9 stages) gives ratios 19, 736, 2.4e5, 1.0e7, 1.7e11, ... for stages 0 to 8, all above 4^j - 2.
- *Label to fix.* RESULTS.md quotes 7.1e8 and 2.7e8 at R = 18 and 27 for n = 2. The script cuts the construction after 6 stages and continues
  linearly to 0. The last round of stage j also lies under the drops of the next two or three stages, so these two numbers are
  effects of the cut. With 10 stages I get 5.9e9 and 1.1e13. The first four numbers (23, 697, 1.8e5, 1.3e7) agree with mine. Nothing in the proof is affected.

## Step 4. The nine profiles

All nine satisfy (G) with the exponents in the table (constants measured for M from 2 to 5000, k <= M-2): 1-x [1, 1]; e^-x [0.37, 1];
e^-5x [0.034, 5.0]; 1-x^2 [1, 2]; sqrt(1-x) [0.50, 0.59]; (1-x)^2 [1.5, 2]; cosine [2.0, 6.3]; e^(-5 sqrt x) [0.017, 4.83]; order statistics [1, 1].
These agree with the hand proofs, which I also checked. The largest true ratio I see (n = 2, 3, 5, 10; R = 97-128 and 513-520) is
1.333, for (1-x)^2 at n = 2, as in the paper. The "limsup <= 1" column is right; sqrt(1-x) gets it from concavity, not from Theorem 5, as the file says.
- The proof of 3, 4, 1, then negative for (1-x)^2, n = 2, is correct, and equality holds exactly at R = 2 mod 4 up to 398.
- Section 5's figures 186, 3728, 1 for order statistics at n = 5 and 2.5, 4.67 for (1-x)^2 are reproduced.
- sqrt(1-x) is not C^1 at 1, so it lies outside (19). The paper tested it anyway; RESULTS.md should say so.

## A simplification the authors missed

Theorem 4 is stronger than needed in one way and weaker in another: (G) forbids any flat spot, even in the middle of the game,
where it does no harm. Theorem 2 gives at once, with no power law:

> If for some round r0 every delta_r with r < r0 is at most g_{r0} + ... + g_{R-1}, and every delta_r with r >= r0 is at most K delta_{R-1},
> K >= 1, then D_R <= K delta_{R-1}.

(Brackets with r < r0 are <= 0, the others <= K delta_{R-1}.) Consequence: for v_k = f(k/M) with f in C^1, non-increasing and **f'(1) < 0 only**, the law holds for all large M with
constant 1 + o(1), whatever f does before the end; Theorem 5 asks for f' < 0 on all of [0,1]. Reason: delta_r <= (n-1) max|f'|/M,
the last rounds repay at least a constant times 1/M each, so only boundedly many final rounds matter, and there delta_r/delta_{R-1} -> 1.
My numerical check with f' = 0 at x = 1/2 gives ratios 0.50 to 0.54 (R from 30 to 1500; n = 2, 3, 5). This covers most of the
"neither convex nor concave" case the paper lists as open, and shows that A fails precisely because the first spread is not repaid.

## Interest, 0 to 3

- A alone: 0. It is a remark about the wording of (19).
- Lemma 1 and Theorem 2: 1. One line, useful, may well be known in the scheduling papers that could not be read.
- B with Theorems 4 and 5: 2, at the lower end. It answers a conjecture of a five-day-old preprint in both directions and settles two of its open cases (singular with n >= 3 for
  its two examples; f'(1) = 0). Worth a short note to the author. Not important beyond that.
- Theorem 6: 1.

**Overall: 2 (low), provided B leads and A is presented as a remark.** Novelty is not established by RESULTS.md, and it says so.

## What I did not check

Section 6 (literature) beyond the paper itself, the JavaScript file, and the paper's own proofs. I read the paper only through a summarising tool.
My scripts are in C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\ref-turns (t1, t3, t4, t7 to t12).

**Later change noticed.** RESULTS.md was edited at 18:49, while I was working: its status line, and at least one item of its list of open points, now mention a new
Lean folder. I read the version of 18:41, then re-read the opening, the end and the lines on Lean and on B in the new one. The quoted ratios for
R = 18 and 27 are still there. I did not check the Lean files or whether they compile. By the
file's own account Lean covers Lemma 1, Theorem 2 and counterexample A, not B. So "refuted in Lean" would describe only the
literal reading of the conjecture that the author can reasonably disown; it should not be used as the headline.
