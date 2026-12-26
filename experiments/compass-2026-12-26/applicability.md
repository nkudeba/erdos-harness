# Can a program measure "warmer" on open Erdős problems? A sample of 40

Standard: RULER_PROMPT in `compass.py`. Is there a family of concrete instances of growing size such that a proof of the
statement yields, for each instance, a certificate that an exact program checks quickly, and such that a recipe settling more
hard instances is real progress on the problem? Where I doubted between a real label and WEAK, I chose WEAK.

## Result

| | Part 1 (on paper) | Part 2 (after building) |
|---|---|---|
| WITNESS | 3 (#1107, #885, #242) | 0 honest rulers |
| GRADED | 0 | - |
| DUAL | 0 | - |
| WEAK | 20 | +2 (#1107, #242 on reflection) |
| NONE | 17 | |

On paper, 3 of 40 (7.5%) have the right shape. None of the three gave an honest ruler. Two passed the gate, and in both the
reading would reward something other than progress: a known family with larger parameters (#242), or search speed (#1107).
The third (#885) cannot pass, because it has only one instance per size. **The measured share in this sample is 0 of 40.**
With 0 of 40 the 95% upper bound is about 7%, and the paper count gives the same ceiling, 3 of 40.

## Part 1: the 40 problems

| # | Problem | Label | Reason |
|---|---|---|---|
| 153 | Sidon set: mean squared gap of A+A tends to infinity | NONE | A limit over all Sidon sets. Any given set's gap statistic is computed directly, and there is no threshold to certify. |
| 1002 | Distribution function of f(α,n) | NONE | A measure-theoretic limit in a real parameter, with nothing finite to certify. |
| 103 | h(n) (minimal-diameter sets) tends to infinity | NONE | A configuration's optimality has no short certificate, and the claim is a limit of counts. |
| 790 | Large sum-free subsets, l(n) | WEAK | A recipe could return sum-free subsets of the given sets. But l(n) is a minimum over all sets, the worst sets are unknown, and the question is about an exponent. |
| 530 | Sidon subsets of real sets, ℓ(N) ~ N^{1/2} | WEAK | Sampled sets say nothing about the worst set, and the constant 1 is asymptotic: at checkable N it is drowned in lower-order terms. |
| 489 | Limit of the second moment of gaps of B | NONE | Whether a limit exists for an infinite sieved set. |
| 1146 | {2^m 3^n} is an essential component | NONE | A claim about every set of positive Schnirelmann density, with no finite instance. |
| 701 | Chvátal's conjecture (down-sets) | WEAK | Each down-set is a finite instance, but the bound on intersecting subfamilies is a coNP claim. Its LP or clique-cover duals need not reach the star's size, and at checkable sizes random down-sets are settled by exact search. |
| 107 | Erdős–Szekeres, f(n) = 2^{n-2}+1 | WEAK | The O(N^3) dynamic program finds a convex n-gon in a given point set exactly, so per-instance witnesses measure speed, not the universal claim. |
| 1066 | Independence number of penny graphs | WEAK | Exact or local search finds large independent sets in given graphs. The open question is about the worst configuration, which instances do not sample. |
| 25 | Logarithmic density of a sieved set | NONE | Whether an infinite sieve has a logarithmic density. |
| 727 | (n+k)!^2 divides (2n)! for infinitely many n | WEAK | Kummer's theorem checks a witness n. But "infinitely many" guarantees none in a given window, and where witnesses exist they are dense enough that a scan finds them. |
| 1107 | Every large N is a sum of r+1 r-powerful numbers | WITNESS, then WEAK | For r = 3, each large N has a representation by at most 4 cube-full numbers that can be checked exactly, and searches miss at large N. Part 2: what a ruler measures is search reach. |
| 400 | Asymptotics of g_k(n) | NONE | Claims about averages and almost all n. Individual values certify nothing. |
| 962 | k(n): runs of integers with no k-smooth number | WEAK | Long runs give checkable lower bounds, but the question is an asymptotic upper bound, which no finite run certifies. |
| 195 | Monotone APs in permutations of Z | NONE | A claim about bijections of Z, whose finite pieces do not compactify. |
| 968 | Positive density of n with p_n/n increasing | NONE | The density of a set defined through all primes. |
| 1084 | f_d(n), unit distances among separated points | WEAK | Lattice-cluster constructions can be checked, but the open part is a lower-order constant. The upper bound has no short certificate. |
| 1087 | Degenerate 4-point sets, f(n) ≤ n^{3+o(1)} | WEAK | The count is computed directly for any point set. A construction can only refute the claim, and the exponent is asymptotic. |
| 912 | Number of distinct exponents in n! | NONE | h(n) is computed directly; the claim is an asymptotic with an unknown constant. |
| 725 | Asymptotics of k×n Latin rectangles | NONE | An asymptotic counting formula. |
| 528 | Connective constants C_k | WEAK | Rigorous bounds for one constant per dimension come from enumeration or transfer matrices. There is no family of instances and no conjectured value. |
| 100 | Separated distances force diameter ≫ n | WEAK | A small-diameter set could refute the claim, but a finite set proves nothing toward the linear lower bound. |
| 680 | p(n+k) > k^2+1 for some k | WEAK | A witness k is short and checkable, but sieving n+1, n+2, ... settles each n. The open content, whether bad n built by CRT stop existing, is not finite. |
| 885 | k numbers whose factor-difference sets share k elements | WITNESS | For each k a witness is checked exactly (every 4N_i + d_j^2 a square), and known methods stop at k = 4. Part 2: only one instance per k. |
| 155 | F(N+k) ≤ F(N)+1 for Sidon F | WEAK | Values of F(N) need exhaustive search (an upper bound has no short certificate), and the claim is for large N only. |
| 242 | Erdős–Straus (distinct denominators) | WITNESS, then WEAK | Each prime has a triple that can be checked exactly; this is the harness's own worked example. Part 2: honest known methods leave nothing. |
| 939 | Coprime r-powerful sums | WEAK | Solutions can be checked, but the questions ask for one solution or for infinitely many, with no guarantee at any size. |
| 132 | Distances that occur at most n times | WEAK | The claim is computed directly for any point set; only a counterexample search is possible. |
| 1170 | Consistency of ω2 → (α)^2_2 | NONE | Set-theoretic consistency. |
| 1154 | Subrings of R of every Hausdorff dimension | NONE | Existence of fractal subrings. |
| 1060 | Number of solutions of kσ(k) = n | NONE | f(n) is computed directly; the claim is an asymptotic upper bound. |
| 15 | Convergence of Σ(-1)^n n/p_n | NONE | Convergence of a series over all primes. |
| 614 | f(n,k): (k+2)-sets with maximum degree ≥ k | WEAK | Constructions can be checked, but the extremal numbers behave like degenerate Turán numbers, so a finite edge count has no scale. The lower bound has no short certificate. |
| 838 | Number of convex subsets of n points | WEAK | Convex subsets are counted exactly, but the question is a limiting constant in log f / (log n)^2. |
| 222 | Gaps between sums of two squares | WEAK | Long gaps have checkable certificates, but record gaps are numerics on an asymptotic question. |
| 684 | Smallest k with u > n^2 in a binomial | NONE | f(n) is computed directly; the question asks for asymptotic bounds. |
| 676 | Every large N = ap^2 + b with 0 ≤ b < p | WEAK | Witnesses can be checked, but the sieve heuristic predicts infinitely many exceptions (about a 1/log N share), so the statement is probably false. An exhaustive O(N^{1/3}) scan settles each instance. |
| 950 | liminf and limsup of Σ 1/(n-p) | NONE | Limit statements over all n. |
| 665 | Pairwise balanced designs with blocks > n^{1/2} - C | WEAK | Designs can be checked, but at a fixed C and checkable n the truth is unknown, so an instance may have no witness. Known constructions differ by prime-power gaps, which is noise at these sizes. |

## Part 2: the rulers

Only three problems got a real label, so all three were built (the task asked for five). Packs are in
`scratchpad\packs\open-<number>`, gated with `bin/w.sh cg.sh open-<number> gate`
(the frozen compass in WSL). Each pack holds its last attempt; earlier attempts are under `...\scratchpad\aw\att1-*`.

A side note: the worked example `packs/example` itself fails this gate copy ("only 14 different instances of 24 at a train size").
At size 1000 its mod-840 trick yields few distinct primes.

### #1107, r = 3: sums of at most four cube-full numbers. Passed the gate on attempt 2; I would not trust it.

- Ruler: N random in [size, 2·size). The certificate is at most four factorizations [[p, e], ...] with e ≥ 3. Primes are checked
  by Miller–Rabin with 13 bases, which is deterministic below 3.3e24, and larger primes are refused. The sum must equal N exactly.
  There are no decoys: there is no natural false neighbour at large N.
- Known methods: `01-greedy` (largest cubes, a short descent in the third, remainder cube-full by trial division) and
  `02-descent` (descent with backtracking over three large cubes, remainder looked up in a table of the cube-full numbers up to
  10^12, the shape of the four-cubes searches of Deshouillers–Hennecart–Landreau).
- Attempt 1 (train 10^12, 10^15, 10^18): failed, "known method 01-greedy settles nothing".
- Attempt 2 (train 10^6, 10^9, 10^12; held 10^22, 10^24): passed. Train: greedy 6%, descent 100%, so a proposer would see no
  unsettled training instance at all. Held: greedy 0%, descent 25%. **The strongest known method leaves 75% of the held
  instances unsettled.**
- Why I do not trust it. Representations are abundant (heuristically about N^{1/3} of them). The obvious search settles every
  sample up to 10^20 in under 0.3 s, and at 10^24 it settles 4 of 6 within 8 s instead of 2 s. So the held leftover is search
  reach. The literature has no structural partial method, such as an identity covering a residue class. The gate needs some
  known method to work on part of the held sizes, so held sizes must stay within search reach, and there a faster search reads
  as warmer. Only a rule would work at 10^40, but then every known method settles 0, and the gate refuses that. A variant with a
  table to 10^15 read "same wall", so the gate does not reward trivial tweaks. It still measures computation, not mathematics.
  Revised label: WEAK.

### #885: common factor differences. Cannot pass.

- Ruler: an instance is {"k": k}; the certificate is N_1 < ... < N_k and distinct d_1..d_k, with every 4N_i + d_j^2 a perfect square.
  Known methods: listing D(N) up to two bounds.
- Attempt 1: "only 1 different instances of 12" at every size. The problem has exactly one instance per k. The map
  (N, d) → (t^2·N, t·d) sends a witness to a witness, so a prescribed lower bound on N_1, or any other added parameter, is
  trivial. The gate needs at least max(4, 0.6k) distinct instances per size. Any way around that would be forced, so I made no
  further attempt.
- The frontier is k = 5: a k = 4 witness is in formal-conjectures PR #6509 (Atlas finding). One certified k = 5 witness would
  itself be a new result. It needs no ruler: `check` above verifies it directly.

### #242: Erdős–Straus. Passes only with a crippled strongest method; the gated ruler is not honest.

- Ruler: as in the worked example, but with distinct denominators, as #242 states. Instances are primes, half of them in the
  six classes mod 840 that Mordell's identities leave open. Decoys are m/n > 11/6, never a sum of three distinct unit fractions.
- Attempt 1: 01 mod 3, 02 mod 3 and 4 (Mordell), 03 the type I/II parametrization (first denominator a = (n+r)/4, r ≡ 3 mod 4
  up to 23, divisors of a^2 and n·a^2). Failed: "known methods already settle almost everything". An offline check
  (`aw\m242.py`) shows why: the same family with r < 200, using only divisors from the primes below 3000, settled 40 of 40
  sampled primes, hard-class half included, at every size from 10^6 to 10^50, in milliseconds.
- Attempt 2: 03 cut back to r ∈ {3, 7}, as in the worked example (train 10^6, 10^9, 10^12; held 10^20, 10^30). Passed. Held:
  33%, 46%, 92%. **The strongest known method leaves 8% of the held instances unsettled** (4 of 48, all in the hard classes).
- Then the same family with every r ≡ 3 mod 4 below 200 (`aw\more-r.py`) was submitted. It read **SETTLES ALL**, train and
  held. A known method with a larger parameter scores as a breakthrough, so the ruler rewards rediscovering the literature, not
  ideas. The worked example has the same weakness, since its own strongest method is limited to r ∈ {3, 7}. Revised label: WEAK.
- A harder sample, built from primes that the r < 200 family misses, would only move the wall: larger r or a larger divisor
  bound would settle it. I made no third attempt.

## Where "warmer" would mean the most

#885. A certified witness at k = 5 is new mathematics on its own, and an exact check needs no ruler. On #242 a warmer reading
comes from enlarging a known parameter, and on #1107 from a faster search.
