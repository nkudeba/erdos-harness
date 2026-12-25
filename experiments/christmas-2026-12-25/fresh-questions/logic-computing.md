# Fresh open questions: logic, automata, complexity, coding, quantum information

Scouted 25 December 2026, 04:15-04:35 and 17:00-18:30 Toronto. Scripts and outputs are in
`C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\fresh-logic` (temporary).

**Read this first.** Three good questions died in the prior-art check: other people using AI answered them within days (see
"Dropped"). Search GitHub issues and Zenodo by arXiv id again before starting any candidate below.

Probabilities are my own estimates. "Settle" means the question as stated is answered. "Improve" means a new certified fact.

| Order | Question | Settle in 3 h | Improve in 3 h |
|---|---|---|---|
| 1 | Shortest binary word attaining the sharp palindromic-length bound | 15% | 90% (first results below) |
| 2 | Uniform average mixing on paths beyond 63 vertices | 3% (the full conjecture) | Done in part: a new infinite family, with proof below |
| 3 | Least number of keys K* where the anticommuting unclonable-bit conjecture fails | 2% | 12% |
| 4 | Three-error entropy maximisers: alternating words at every length | 8% | 20% beyond longer tables |

## 1. How short can a binary word be that attains the sharp palindromic-length bound?

**Question.** The palindromic length PL(u) of a word is the least number of palindromes whose concatenation is u. Let P(W) be the
largest PL of a prefix of W and F(W) the largest PL of a factor. arXiv:2612.34732 (21 Dec 2026) proves F(W) <= 2P(W) - 1 and gives,
for every n, a binary word with P(W) = n and F(W) = 2n - 1. For n >= 5 its words have length 9n - 7. The authors remark that the
minimum length of such a binary witness is a separate extremal problem, and leave it. Find L(n), that minimum length.

**What an answer looks like.** A formula for L(n), with an explicit family (upper bound) and a proof that nothing shorter works.
- Upper bounds are checked by a short dynamic program, and for all n by an induction like the paper's.
- For fixed n the lower bound is a small SAT instance. "PL >= 2n - 1" has a short certificate: a potential d on positions with
  d(j) <= d(i) + 1 whenever W[i..j) is a palindrome. So existence at length T is one formula, and UNSAT is a proof.

**First experiments.**

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| L(n) | 1 | 7 | 14 | 24 | 32 | 42 | 51 | 60 | <= 69 (67 and 68 excluded) |
| 9n - 7 | 2 | 11 | 20 | 29 | 38 | 47 | 56 | 65 | 74 |

- n <= 5: exhaustive C search (`pal.c`). For n = 2 to 5 the SAT program (`palsat.py`, CaDiCaL) agrees at L(n) and L(n) - 1.
- n = 6, 7, 8: SAT finds a word at the stated length and reports UNSAT at every shorter length down to the trivial bound (the least
  length at which any binary word has palindromic length 2n - 1). The C search also excludes n = 6 up to length 39. No UNSAT proof
  files were saved.
- That trivial bound uses Ravsky's formula for the largest palindromic length of a binary word; I checked it by brute force only
  to length 20.
- **New family of length 9n - 12**, five shorter than the paper's. Both words can be pumped, and each step adds 18 letters and 2 to n:
  - odd n = 7 + 2j: `(001101)^j 001101001110100011000101 (110010)^(2j) 110010110010110010110001011`
  - even n = 8 + 2j: `(010110)^j 010110010110001011100111010 (001101)^(2j) 001101001101001101001101001110100`
  - A second program confirmed P = n, F = 2n - 1 and length 9n - 12 for j = 0 to 60, so for every n from 7 to 128. This is a check,
    not yet a proof for all j.
- L(6) = 42 also equals 9*6 - 12. The natural conjecture is **L(n) = 9n - 12 for n >= 6**.

**Prior art.** Web search, Zenodo by arXiv id (0 records), GitHub issues by arXiv id (1 hit, titled as a formalisation of the paper; I
did not open it). Nothing found on minimum length. Not checked: zbMATH, MathOverflow.

**Follow-up.** Work on this question continues in `../pal-length/`; see `RESULTS.md` there for the current state.

**Three-hour plan.** Prove the family by the paper's recurrence method (about 90%). Extend the exact table to n = 9 and 10 with saved
UNSAT proofs. Then try the lower bound for all n: a transfer argument showing that raising n by 2 costs 18 letters. That last step
needs an idea, hence 15%.

**Why the authors did not do it.** They needed one word for each n, and minimality was outside their theorem.

**Interest.** People in combinatorics on words who work on the Frid-Puzynina-Zamboni palindromic-length questions. It is a niche result.

## 2. Uniform average mixing on paths: beyond 63 vertices

**Question.** arXiv:2612.12347, Conjecture 1.5. Let q = n + 1 and let the path on n vertices have eigenvalues 2cos(pi r/q). The path has
uniform average mixing if some probability distribution on times makes the averaged quantum-walk mixing matrix equal to J/n. The conjecture:
this holds exactly when no "parity collision" occurs, meaning no eigenvalue difference arises from two index pairs whose gaps have
different parity. The paper settles q <= 64. Kang's preprint, which the paper calls unrefereed, covers q a power of two, a prime or twice a
prime (mixing), and 6 | q with q >= 12, 15 | q or 21 | q (no mixing).

**What an answer looks like.** For one q: finitely many times with positive weights solving a linear system, checked by interval
arithmetic. For a family: a proof that a suitable measure exists. A counterexample: a separating trigonometric polynomial.

**First experiments.**
- A sufficient condition, checked numerically for q = 4 to 40 (error 2e-16): it is enough to find a measure whose characteristic function
  is -1/n at every even-gap difference and 0 at every odd-gap one. Kang's "forced coherence values" are probably the same fact, so I do
  not claim it as new.
- The arithmetic rule (collision exactly when 6 | q with q >= 12, 15 | q or 21 | q) matches a floating-point computation for every q from 4
  to 400. So the remaining question is only whether mixing holds for all other q.
- That leaves 39 undecided q from 65 to 150, starting 65, 68, 69, 70, 76, 77, 80, 81.
- **New numerical cases.** A maximum-entropy solver (`uamme.py`) finds strictly positive weights on a few thousand integer times for the
  undecided cases q = 65, 68, 69, 70, 76, 77, 80, 81, 85 and 87. Averaging the mixing matrix directly gives J/n to about 1e-12. These are floating-point results with wide
  margins, not yet interval proofs.
- **New infinite family: mixing holds for every odd prime power q.** The authors ask (Section 7) for a uniform construction outside
  Kang's families. The argument below is mine, has not been refereed, and was checked by script for q = 9, 25, 27, 49, 81, 121, 125, 169 and
  243: exact relations and labels, and the final matrix to 3e-16 (`primepower.py`).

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

**Prior art.** Web search, GitHub issues and Zenodo by arXiv id: 0 hits each. Version 2 of the paper still lists the conjecture and the
infinite-family question as open, and says nothing about odd prime powers beyond its finite list (q <= 64). I did not read Kang's
preprint, so check it for the prime-power argument first.

**Three-hour plan.** Referee and formalise the prime-power proof, then try q = 2p^k and q with two prime factors. There the rotation w is no
longer available, so step 5 needs a new idea. Turning the numerical cases into interval proofs is routine.

**Why the authors did not do it.** Their certificates are found one q at a time, and they say the rational relations make a uniform proof hard.

**Interest.** Researchers on continuous-time quantum walks and algebraic graph theory.

## 3. The least number of keys at which the anticommuting unclonable-bit conjecture fails

**Question.** arXiv:2612.27196, Section 1.5. For K pairwise anticommuting reflections, the conjectured best cloning attack wins with
probability 1/2 + 1/(2 sqrt K). The paper proves this for K <= 76 by exact sums of squares and refutes it for K >= 205 by explicit attacks. It
asks for the least failing K, called K*, so 76 < K* <= 205.

**What an answer looks like.** A lower upper bound: an explicit state and measurements with a rigorous bound on the winning probability.
A higher lower bound: an exact sum-of-squares certificate at K = 77 or more.

**First experiment (arithmetic on the paper's published error budget).**
- At K = 205 the attack clears the threshold by about 0.0091. The paper's estimates give away at most 0.0221 + 0.0096 = 0.0317 more.
- If the attack's correction term stays about constant in K, moving from 205 to 204 costs 0.0551, more than the 0.0408 available.
- So tightening the error analysis alone should not reach 204. A better state is needed, and I have not built one.

**Prior art.** Web search; GitHub (one open request to review the paper, no improvement); Zenodo keyword search found nothing. I did not
open the author's own code repository.

**Why the authors did not do it.** The certificates grow quickly with degree (degree 5 is already needed at K = 71), and their attack family
stops near 205.

**Interest.** Quantum cryptographers studying unclonable encryption. The best payoff here, and the lowest odds.

## 4. Three deletions or insertions: do alternating words maximise the input entropy at every length?

**Question.** arXiv:2611.01064, Conjecture 6.2. For uniform inputs and exactly three deletions, the only received words of length n >= 1 with
maximal input entropy are 0101... and its complement. For three insertions the same holds for n >= 7. The paper proves the two-error case and
checks three errors for n <= 12 (deletions) and 7 <= n <= 18 (insertions).

**What an answer looks like.** An inequality for all words, comparing each word with the alternating one, with a finite base case checked by
two programs; or one counterexample word.

**First experiments** (`ent3.c`, double precision, all words up to complement).
- Insertions: the conjecture holds for n = 19, 20, 21, 22. The program reproduces the paper's exceptions at n = 5 and 6.
- Deletions: it holds for n = 13, 14, 15, 16.
- The runner-up is always the alternating word with one doubled letter near the middle. The insertion gap is about 0.07 n^2 and the deletion gap
  about 8n, so a counterexample at larger n looks unlikely.

**Prior art.** Web search; GitHub (a pre-registration of 4 November: a 446-second attempt found no proof or counterexample, and a note of
10 November still calls it open).

**Why the authors did not do it.** With three errors, coincidences are no longer confined to adjacent pairs, so their two-error argument does
not carry over.

**Interest.** Coding theorists working on deletion channels and DNA storage.

## Dropped, with reasons

- **Equal runs (arXiv:2612.24304, Conjecture 22, and the 2017 Debski-Lonc-Rzazewski conjecture).** It was my first choice, and I had certified the
  2017 conjecture exactly for k <= 20. James Ide proved both on 23 December (Zenodo 25547838); the record says the main theorem is formalised in
  Lean. I read the abstract, not the proof.
- **Double occurrence words (arXiv:2612.00880, Conjecture 6.1).** My count confirmed the cubic formula for n = 3 to 32, but Zenodo 25413989
  (19 December) proves it and credits an earlier proof of 3 December.
- **Circular Florentine arrays (arXiv:2612.41127, Conjecture 4.5: at least p rows at order p^2).** Still open at p = 11, but a poor bet.
  - The orbit method that gave 7 rows at order 49 looks hopeless at p = 11: a first-moment count gives ln E of about 12 for p = 5 and 13 for
    p = 7, but -85 for p = 11. This is a heuristic, and structured arrays can beat it.
  - A record posted today (Zenodo 25630144) covers part of the area. It asks whether 8 rows are possible at order 49 within the orbit method.
- **Integer sequences with nonzero Hankel determinants (arXiv:2612.10148).** Whether 3 letters suffice is open, but it needs a new p-adic argument.
- **Additive cubes over {0,1,2} and {0,1,3}.** The two November papers do not cover these alphabets, and their authors are active on the problem.
- **Local identifying codes (arXiv:2612.16099) and Christoffel words (arXiv:2612.25283).** Each paper settles its question and poses no new one.

## Coverage and limits

- I listed all of cs.FL for November and December, cs.DM for December, about a quarter of cs.IT for December, and abstracts containing
  "conjecture" in computer science and quant-ph. I did not list math.LO, cs.LO, cs.CC or cs.DS separately, so logic is thinly covered.
- Paper contents were read through a page-reading tool that summarises. Check exact statements against the papers before publishing.
- A few arXiv pages were requested at the same moment, against the three-second rule; I then spaced them. GitHub's API
  returned a rate limit at 17:22, and I stopped using it.
