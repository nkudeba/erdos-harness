# Fresh open questions: logic, automata, complexity, coding, quantum information

Scouted 25 December 2026, 04:15-04:35 and 17:00-18:58 Toronto. Scripts and outputs are in
`C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\fresh-logic` (temporary).

## Result of the scouting

**Of my four candidates, three were already answered, or claimed answered, by other people within days of the papers.** I found this only on a second
search at 18:53-18:56. My first search looked for the arXiv number on GitHub and Zenodo; the second used topic words restricted to those sites, and found all three.
Every other scouting report should repeat its prior-art check the second way.

| Question | State on 25 December, 18:56 | Settle in 3 h | Improve in 3 h |
|---|---|---|---|
| A. Least number of keys K* where the anticommuting unclonable-bit conjecture fails | open as far as I found | 2% | 12% |
| B. Circular Florentine arrays with p rows at order p^2, first open case p = 11 | open as far as I found, poor odds | 3% | 5% |
| C. Shortest binary word attaining the sharp palindromic-length bound | same theorem claimed 24 December; proved here independently | done | - |
| D. Uniform average mixing on paths | full conjecture claimed solved with a Lean proof, about 16-17 December | done by others | - |
| E. Three-error entropy maximisers | insertions claimed proved; deletions claimed false from length 63 or 64 | done by others | - |

None of the outside claims has been checked by me. I read one page or a search summary for each.

## A. The least number of keys at which the anticommuting unclonable-bit conjecture fails

**Question.** arXiv:2612.27196, Section 1.5. For K pairwise anticommuting reflections, the conjectured best cloning attack wins with
probability 1/2 + 1/(2 sqrt K). The paper proves this for K <= 76 by exact sums of squares and refutes it for K >= 205 by explicit attacks. It
asks for the least failing K, called K*, so 76 < K* <= 205.

**What an answer looks like.** A lower upper bound: an explicit state and measurements with a rigorous bound on the winning probability.
A higher lower bound: an exact sum-of-squares certificate at K = 77 or more.

**First experiment (arithmetic on the paper's published error budget).**
- At K = 205 the attack clears the threshold by about 0.0091. The paper's estimates give away at most 0.0221 + 0.0096 = 0.0317 more.
- If the attack's correction term stays about constant in K, moving from 205 to 204 costs 0.0551, more than the 0.0408 available.
- So tightening the error analysis alone should not reach 204. A better state is needed, and I have not built one.

**Prior art.** Searched again at 18:55 by topic words on GitHub, Zenodo and arXiv: only the paper, its own code repository (not opened) and one open
request to review it. No improvement of 76 or 205 found.

**Why the authors did not do it.** The certificates grow quickly with degree (degree 5 is already needed at K = 71), and their attack family
stops near 205.

**Interest.** Quantum cryptographers studying unclonable encryption. The best payoff here, and the lowest odds.

## B. Circular Florentine arrays (arXiv:2612.41127, Conjecture 4.5)

**Question.** F_c(N) is the largest number of rows of a circular Florentine array of order N. Is F_c(p^2) >= p for every prime p >= 5? Known: p = 5 (older) and p = 7
(the paper). The first open case is F_c(121) >= 11.

**What an answer looks like.** An 11 x 121 array, checked in a second by the difference condition; or a general construction.

**First experiments.** The orbit method behind the 7-row array looks hopeless at p = 11: a first-moment count gives ln E of about 12 for p = 5 and 13 for p = 7, but
-85 for p = 11. This is a heuristic, and structured arrays can beat it. My own search found 5 rows at order 25 and only 5 at order 49, against the paper's 7.

**Prior art.** Topic search at 18:56 found only the paper. A record of 25 December (Zenodo 25630144) treats obstructions and leaves p = 11 open.

**Why the authors did not do it.** Their search relies on an orbit structure that becomes too sparse. **Interest.** Sequence designers for radar and communication.

## C. Shortest binary word attaining the sharp palindromic-length bound (answered)

arXiv:2612.34732 (21 December) proves F(W) <= 2P(W) - 1 and leaves the shortest binary witness length L(n) open.
- **Answer: L(n) = 9n - 12 for n = 4 and all n >= 6; L(1), L(2), L(3), L(5) = 1, 7, 14, 32.** Full proof and checks: `../pal-length/PROOF.md` and `RESULTS.md`.
- **Not new.** GitHub issue 267 of the-omega-institute/trureturing-research, opened 24 December, claims the same theorem. It shows no review, and its odd case relies on a
  computer search over states. The proof here handles that case by a short argument about the one palindrome crossing the cut.
- What may still be useful: the shorter proof, the independent check, and a Lean formalisation, which that project requests.

## D. Uniform average mixing on paths (answered by others)

arXiv:2612.12347, Conjecture 1.5: the path on q - 1 vertices has uniform average mixing exactly when no parity collision occurs.
- The repository Kuprel/oqm-60 claims the full equivalence for every q >= 3 with a Lean proof. Its page says Open Quantum Problems marked the problem "Claimed solved" on
  17 December. DrJayYuan/prime-power-quantum-mixing claims odd prime powers.
- I had found a proof for odd prime powers today, before seeing these. **It is not a new result.** It is kept here because it is short.
- My floating-point certificates for q = 65, 68, 69, 70, 76, 77, 80, 81, 85, 87, 88, 91, 92 and 93 agree with the claimed theorem.

**Proof for q = p^k, p an odd prime, n = q - 1.** Write t_r = 2cos(pi r/q) and B = (p^(k-1) - 1)/2.
1. *Target.* It is enough to average exp(it(t_r - t_s)) to -1/n for r - s even and nonzero, and to 0 for r - s odd. With
   E_r(a,b) = (2/q) sin(pi ra/q) sin(pi rb/q), let x = 1 if a = b and y = 1 if a + b = q (0 otherwise). Then sum E_r^2 = (1 + (x+y)/2)/q, and the
   squares of the even-r and odd-r sums of E_r add up to (x+y)/2. The averaged entry is
   (1 + 1/n)(1 + (x+y)/2)/q - (x+y)/(2n) = 1/n.
2. *Relations.* t_(q-r) = -t_r, so even r suffice. For each a not 0 modulo 2p^(k-1), the p even indices r = a or -a modulo 2p^(k-1) form
   a block with sum t_r = 0. There are B blocks, and (p-1)/2 even indices lie in none. The blocks are disjoint, so these relations
   leave a free group of rank (q-1)/2 - B = phi(q)/2. That is the rank of the group G spanned by the t_r, so there are no other relations.
3. *Limits of time.* By Kronecker's theorem the points (exp(it t_r))_r are dense in Hom(G, circle): all (z_r) with z_(q-r) the conjugate of
   z_r and product 1 over each block.
4. *Labels.* Put N = q - 2. Choose distinct nonzero g_r in Z/N for the even r, with sum 0 over each block.
   - For q = 9: 1, 2, 4 on the block and 3 on the free index.
   - Otherwise set T = ceil(B/2) and take T disjoint triples (d, x, x+d), d = 1..T, inside [1, 3T+1]. They exist by nesting pairs of even
     difference and pairs of odd difference. Here 3T + 1 <= (N-1)/2.
   - Each triple gives two zero-sum sets {d, x, -(x+d)} and its negative. Fill each block with pairs {c, -c}. The number of elements needed is at
     most (q-1)/2 + 4 <= N - 1.
5. *Measure.* Take w uniform among the p-th roots of unity, j uniform in 1..N-1, and z_r = w exp(2 pi i j g_r/N) for even r. Each block has
   product 1. For even r != s the mean of z_r conj(z_s) is -1/(N-1). For all even r, s the mean of z_r z_s is 0, because w^2 averages to 0. So odd
   gaps average to 0.
6. *Exact value.* Use this measure with weight (N-1)/n = (q-3)/(q-1), and Haar measure with the remaining weight 2/(q-1). Haar averages every
   t_r - t_s, r != s, to 0. The mixture meets the target.
7. *Real times.* A linear functional that supports the convex hull of the limit points at the target would be constant on the support of the
   mixture. That support is everything, because Haar has positive weight. So the target is in the relative interior of the hull, hence in the
   convex hull of the real times themselves. Finitely many times suffice.

## E. Three deletions or insertions (answered by others)

arXiv:2611.01064, Conjecture 6.2: alternating words are the only entropy maximisers for three deletions (all n) and three insertions (n >= 7).
- **Deletions: claimed false.** Zenodo 25193654 reports a word of length 64 that beats the alternating one; the GitHub repository lcjnzkl/binary-trace-entropy puts the change at length
  63. **My own guess was wrong.** I had checked n <= 16 and written that a counterexample looked unlikely.
- **Insertions: claimed proved** for all n >= 7 (the same Zenodo record; mxym/math pull request 157). My check up to n = 22 agrees.

## Other questions dropped earlier

- **Equal runs (arXiv:2612.24304, Conjecture 22, and the 2017 Debski-Lonc-Rzazewski conjecture).** It was my first choice, and I had certified the
  2017 conjecture exactly for k <= 20. James Ide proved both on 23 December (Zenodo 25547838); the record says the main theorem is formalised in
  Lean. I read the abstract, not the proof.
- **Double occurrence words (arXiv:2612.00880, Conjecture 6.1).** My count confirmed the cubic formula for n = 3 to 32, but Zenodo 25413989
  (19 December) proves it and credits an earlier proof of 3 December.
- **Integer sequences with nonzero Hankel determinants (arXiv:2612.10148).** Whether 3 letters suffice is open, but it needs a new p-adic argument.
- **Additive cubes over {0,1,2} and {0,1,3}.** The two November papers do not cover these alphabets, and their authors are active on the problem.
- **Local identifying codes (arXiv:2612.16099) and Christoffel words (arXiv:2612.25283).** Each paper settles its question and poses no new one.

## Coverage and limits

- I listed all of cs.FL for November and December, cs.DM for December, about a quarter of cs.IT for December, and abstracts containing
  "conjecture" in computer science and quant-ph. I did not list math.LO, cs.LO, cs.CC or cs.DS separately, so logic is thinly covered.
- Paper contents were read through a page-reading tool that summarises. Check exact statements against the papers before publishing.
- A few arXiv pages were requested at the same moment, against the three-second rule; I then spaced them. GitHub's API
  returned a rate limit at 17:22 and I did not use the API again; at 18:53-18:55 I read three GitHub pages as ordinary pages.
- The second prior-art search was not repeated for the questions under "Other questions dropped earlier" that I left for difficulty.
