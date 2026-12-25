# Referee report on turn-orders/RESULTS.md

Started 25 December 2026, 18:42 Toronto time. Status: IN PROGRESS (saved as I go).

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
