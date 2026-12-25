# Fresh open questions: sciences with exact or machine-checkable answers

Scouted 2026-12-25, 04:13 to 04:35 and 17:02 to 17:45 Toronto.

- Work files: `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\fresh-science\` (subfolders `turns`, `fer`, `dyck`, `wronsk`, `lambda`).
- arXiv pages were read through a page tool that summarises. Compare every formula with the paper before publishing anything.
- Probabilities are my own estimates.

| Rank | Question | Source | Settled in 3 h | Improves knowledge | First experiment |
|---|---|---|---|---|---|
| 1 | End-of-game law for fair turn orders, N players | arXiv:2612.33660, Conjecture 18 | 0.90 | 0.90 | The conjecture as stated fails on two explicit profiles. A corrected bound passed 77,907 exact tests. **Follow-up: `../turn-orders/RESULTS.md`.** |
| 2 | Convergence radius of the Fer expansion for a qubit: finite or infinite? | arXiv:2611.18249, discussion | 0.07 | 0.35 | Drives of size up to 1885 all converge. Drives that survive J steps need a size growing from 6.21 to 7.74 for J = 1 to 7. |
| 3 | Spectral gap of the exchange chain on Dyck paths equals n | arXiv:2612.13484, section 6 | 0.12 | 0.35 | The open sector has much slack (12.7 against 9 needed at m = 8). A new comparison route was tried and fails. |

Candidate 1 is the one to do now. It is the least interesting of the three and by far the surest.

## 1. End-of-game law for fair turn orders

**Question.** M = nR items with positive decreasing values v_0 > v_1 > ... are picked by n players in R rounds, one item each per round.
- *Behind-first rule:* in each round the players pick in increasing order of their current total, ties broken by index.
- D_R is the largest total minus the smallest after R rounds.
- Conjecture 18: for values v_k = a_M w(k) + f(k/M), f in C^1 with f'' integrable, first and second differences of w bounded by C(k+1)^(b-1) and C(k+1)^(b-2), b >= 0, and
  every n >= 2, there is a constant C with D_R <= C (v_{M-n} - v_{M-1}) for all large M.
- The paper says this is proved for two players and conjectured for more.

**Answer and check.** Explicit counterexamples in exact arithmetic, plus a corrected theorem with a one-page proof. Both can be checked by hand and by a short program.

**Prior art, searched today.**
- arXiv: version 1 only (20 Dec 2026).
- GitHub issue search for the arXiv number: nothing. Web search for the rule and the law: nothing on this conjecture.
- The rule is known in scheduling as restricted LPT (Coffman, Frederickson and Lueker 1984; Tsai, SIAM J. Comput. 1992). Their bounds must be read before the corrected law is
  described as anything but "not found in our search".

**First experiment** (`turns/law.py`, `turns/law2.py`).
- f(x) = 1 + integral from x to 1 of exp(-1/(1-u)) du is smooth, convex, decreasing and positive, and flat to infinite order at x = 1. The ratio D_R/(v_{M-n} - v_{M-1}) is, for n = 2,
  121 at R = 10, 1.4e6 at R = 20 and 1.9e14 at R = 40. For n = 3 and 5 it behaves the same way.
- One valuable first item (v_0 = 3, then v_k = 1 - k/M; b = 0, w = (1, 0, 0, ...)): the ratio is 32, 122, 482 at R = 10, 40, 160 for n = 2. It grows like 3R.
- Corrected bound: with delta_r the spread and g_r the smallest gap of round r, and kappa_r = delta_r/g_r,
  D_R <= sqrt(n/2) max_r [ (kappa_r + 1) delta_r - (1/2) sum_{r<s<R} g_s ].
  No violation in 77,907 random exact tests, n = 2 to 6. Largest ratio of D_R to the bound: 0.500.
- Proof idea: the squared distance of the totals from their mean falls by at least g sqrt(n) |x| - n delta^2/4 per round.

**Follow-up the same day.** `../turn-orders/RESULTS.md` has the statement re-read on the page, simpler counterexamples, and a stronger and shorter bound than the one above:
D_R <= max_r [ delta_r - sum_{r<s<R} g_s ]. The rule is also the LD algorithm of Coffman and Sethi (1976).

**Why the authors did not do it.** They tested profiles with a non-degenerate end, and used the exact two-player recursion, which has no analogue for n >= 3. A Lyapunov function works for all n.

**Who cares.** People who design draft orders, shoot-outs and picking sequences, and anyone who uses restricted LPT.

## 2. Convergence radius of the Fer expansion for a qubit

**Question.** U' = -iH(t)U with H(t) a traceless Hermitian 2x2 matrix. The Fer expansion writes U = exp(F_1) exp(F_2) ..., with F_j = -i times the integral of H_j, H_1 = H, and
H_{j+1} = e^{-F_j} H_j e^{F_j} - integral over [0,1] of e^{-sF_j} H_j e^{sF_j} ds. Let K_j be the integral of the operator norm of H_j. Find the largest R such that K_1 < R forces convergence (K_j -> 0).
The paper proves R >= 6.2106 and says the exact radius is open.

**Answer and check.** Either a drive with finite K_1 whose expansion diverges (interval arithmetic plus a self-similar construction), or a proof that all drives converge. A certified
better lower bound would be partial progress.

**Prior art.**
- Physics Commons issues 1988 and 2379 (17 Dec 2026) claim R >= 6.2107034, not independently reviewed. No upper bound and no divergent drive found there, on arXiv (2609.28302, 2610.27979) or
  by web search. A Zenodo search page returned no readable results, so Zenodo is unchecked.

**First experiment** (`fer/fer.py`, `opt.c`, `grad.c`, `verify.py`).
- Rotating and random drives with K_1 up to 1885 all converge, after at most about 20 steps.
- Smallest K_1 found for which K_{J+1} still reaches 6.2106 after J steps, by numerical optimisation. These are upper bounds on the true minimum, not certificates:

| J | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| K_1 | 6.2125 | 6.2134 | 6.5312 | 6.5766 | 7.0603 | 7.2832 | 7.7431 |

- At J = 1 the known exact value is 6.2106, so the grid costs about 0.002. Separate code on a finer grid reproduces the drives for J = 2 to 7.
- J = 3, 4 and 6 gave the same value from two starts; J = 5 and 7 did not. My optimiser was unstable for J >= 8 and gave nothing usable.
- If these values keep growing without bound, every drive converges and R is infinite. If they level off, R is finite. Seven values do not decide it.
- One exact fact for a construction: on a circle of radius r with tan(2r) = 2r (r = 2.2467), one Fer step turns the drive into a constant direction and lengthens it by 1.247.

**Why it is hard.** A certified bound for J = 3 is a control problem in six variables, too large for a quick interval computation. J = 2 gains only about 0.001.

**Who cares.** Quantum control and numerical integrators: the comparison is with the Magnus expansion, whose radius is exactly pi.

## 3. Exact spectral gap of the exchange chain on Dyck paths

**Question.** L_n is the graph Laplacian on Dyck words of length 2n, two words being adjacent when they differ by swapping one U and one D. Conjecture: gap(L_n) = n for all n >= 2.
Known: (n+6)/3 <= gap <= n, and numerics to n = 19. The paper reduces it to gap(N_{0,m}) >= m + 1 for a weighted Motzkin chain, m = n - 1.

**Answer and check.** A proof for all n (large n by an argument, small n by the known computation), checked step by step.

**Prior art.** GitHub `the-omega-institute/trureturing` issue 42485 (10 Dec 2026): open. Its comments rule out three routes: uniform contraction in the swap metric, leave-one-out
induction, and endpoint averaging. No proof found on arXiv, GitHub or the web.

**First experiment** (`dyck/native.py`, `cycle.py`, `cycle_inv.py`, `nested.py`).
- Gap of the reduced chain for m = 3 to 9: 6.00, 7.20, 8.51, 9.89, 11.31, 12.74, 14.15, against m + 1 = 4 to 10. The needed bound is weaker than the truth by a factor of about 1.4.
- New route tried: by the cycle lemma, Dyck words are the rotation classes of words with n U and n + 1 D. The free exchange chain there has gap exactly 4n, so "free form <= 4 times Dyck form" would
  prove the conjecture. It is false: the best constant is 4.87 at n = 3, and on the open sector it passes 4 at n = 6 (4.23) and reaches 4.73 at n = 8.
- The bound does not extend to all nested matroids: the word 0100001 has gap 3.

**Why the authors did not do it.** Their all-cut argument loses a factor of 3, and the standard inductions fail at the boundary.

**Who cares.** The Markov chain community: an exact gap for a constrained exclusion process, in the spirit of Aldous's conjecture.

## Dropped

- **Shah-Kiselev valuation conjecture**, v_p(c(p)) = p - 1 (arXiv:2611.39941, Conjecture 8.6). GitHub `trureturing` issue 37804 (1 Dec 2026) reports a complete Lean proof, not yet merged. I
  found the same key fact (a residue equal to 1 mod p) and tested it for p = 2 to 13 before finding that issue.
- **Uniform average mixing on paths** (arXiv:2612.12347, Conjecture 1.5): `open_quantum_problems` issue 147 lists it as claimed solved, with a Lean proof (17 Dec 2026).
- **Doubly exponential growth of the dimer constants**, Lambda = 1.3197 (arXiv:2611.39910, Conjecture 6.1). The normalised recursion shows no fixed point in six stages (h_2 = -0.16, -16.1, 1.13, -1.18, 6.22, 0.53).
  A proof would have to keep a wandering orbit away from zero.
- **Toric dimers and e-positivity** (arXiv:2612.21013, Conjecture 1.3): contains Stembridge's open interval-product conjecture.
- **Planks through points** (arXiv:2612.32629, Conjecture 2): the simplex case in dimension 4 looks testable by optimisation. Not tried.

**Lesson.** A plain GitHub issue search for the arXiv number found the competing work on candidates 2 and 3 and on both answered questions. arXiv, OEIS and web search had missed it.
