# cg16x-3: Zhao's question (Green's problem 16), x+2y+3z = x'+2y'+3z'

## VERDICT
**failed** on tasks (1) and (2). I did not prove g(N) = o(N^{1/3}), and I did not get a constant below 1.59.

Task (3) is done, with proofs:
- an exact reformulation of validity (Theorem R);
- a finitary relaxation barrier (Theorem F) that covers every route on the list;
- a new non-coarse inequality (Theorem M, Mahler measure). It provably cannot beat the barrier unless near-extremal sets have Mahler measure larger than random polynomials do.
- the "crux" statement (Theorem C): the whole problem is equivalent to one triple-correlation inequality on the minor arcs.

## RESULT
1. **Theorem R (proved; checked on every test family).** A ⊂ Z is valid iff
   - A is Sidon, and
   - D = A − A has no solution of u + 2v = 3w other than u = v = w.

   Equivalently, D contains no 3-point pattern {w, w+s, w+3s} with s ≠ 0.
2. **Theorem C (proved).** Notation: A ⊂ [N] valid, k = |A|, ρ = k^3/N, G(t) = F(t)F(2t)F(3t), and m = k^{-3} ∫_{|t| > K/N} |G|^2.
   - Along any subsequence where A/N converges weakly to ν: ρ·Q(ν) = 1 − m + o(1), where Q(ν) = ∫ g_ν^2 and g_ν is the density of X+2Y+3Z.
   - Since Q ≥ 1/6, ρ ≤ 6(1 − m) + o(1).
   - Hence **g(N) = o(N^{1/3}) iff m → 1**, i.e. iff the three dilates |F(jt)|^2 decorrelate at triple order on the minor arcs. They are exactly uncorrelated in pairs.
   - **Beating 1.59 needs m ≥ 0.2195** for near-extremal sets.
3. **Theorem F (proved, using x2's certified measure).** There are smooth weights f_N : [N] → [0,1] with
   - Σ f_N = (1 − ε)(4.0212 N)^{1/3}, and
   - r_σ(f_N)(n) ≤ 1 for every n and all four sign patterns σ.

   So any argument that remains valid for [0,1]-weights obeying the representation bounds is capped at the constant 4.0212^{1/3} = 1.5904. This includes counting, kurtosis, moments, sub-intervals, residue/Bohr increments, energy upper bounds and L^2/L^4 Fourier.
4. **Theorem M (proved).** ρ·Q(ν) ≤ 1 − c^3 + o(1), where c = liminf M(F_A)^2/|A| and M is the Mahler measure.
   - This uses integrality plus the dilation invariance of ∫ log|F|, so it is not coarse.
   - It improves the barrier only if c > 0.6031.
   - Every valid set tested has c in [0.565, 0.583], and random sets give c → e^{−γ} = 0.5615.
   - So this route is dead unless near-extremal sets are abnormally flat.
5. **Data.**
   - Exact minimum spans: n(3) = 7, n(4) = 23, n(5) = 53, n(6) > 111.
   - Minimum cyclic moduli: M_min(k) = 7, 37, 119, 259 for k = 2..5. Only k = 2 is perfect (M = k^3 − k + 1).
   - Greedy grows like N^{1/5}.

## KEY IDEA
Three facts together pin down what an upper-bound proof must contain:
- **Validity is a Roth-type condition on D = A − A, inside a Sidon set (Theorem R).** At k ≍ N^{1/3} a typical n has Θ(1) expected representations. So the constraint lives in the Poisson regime, below the square-root-cancellation scale where increments and energy can see anything.
- **Everything coarse is realised by smooth weights (Theorem F).** Integrality matters only through Σ r^2 ≥ Σ r (r is integer-valued). Equivalently: the L^2 mass of G = F(t)F(2t)F(3t) off the central arc is k^3(1 − ρQ), not ρQ·k^3·(something small).
- **So an upper bound must lower-bound the minor-arc triple correlation m (Theorem C).** The only free lower bound I found is Jensen plus the Mahler dilation identity (Theorem M), giving m ≥ c^3 ≈ 0.177. It falls short of the 0.2195 needed.

## PROOF

### Notation
- A ⊂ [N], k = |A|, ρ = k^3/N, F(t) = Σ_{a∈A} e(at).
- r(n) = #{(x,y,z) ∈ A^3 : x+2y+3z = n}. More generally r_σ for the four sign patterns (1, ±2, ±3).
- Valid means: only trivial solutions (the identity, and the swaps (a,a,b) ~ (b,b,a)).
- Validity is equivalent (x2) to: T = x+2y−3z is injective off the diagonal, and the diagonal maps to 0.

### Lemma P (pair injectivity)
x+2y, x+3y and 2x+3y are each injective on A^2.

**Proof.** Fix the third variable z. If x+2y+3z = x'+2y'+3z, the swap is excluded because it has z ≠ z'. So (x,y) = (x',y'). The same works for the other two maps.

**Consequences.**
- E(A, 2A) = E(A, 3A) = E(2A, 3A) = k^2, where E denotes the number of solutions of the corresponding pair equation.
- ∫ P(t)P(jt) = k^2 for P = |F|^2 and the pairs (1,2), (1,3), (2,3).
- Σ r^2 = k^3 + k^2 − k.
- E(A, A) = 2k^2 − k, since A is Sidon (Theorem R).

### Theorem R
**(⇒) Sidon.** Suppose a+b = c+d with {a,b} ≠ {c,d}. Then a ∉ {c,d}. The triples (a,a,b) and (c,c,d) give equal sums 3(a+b) = 3(c+d). The value a carries coefficient ≥ 3 on the left and 0 on the right, so the solution is nontrivial.

**(⇒) D-condition.** Let u = a−a', v = b−b', w = c−c' with u+2v = 3w. Then a+2b+3c' = a'+2b'+3c. Validity leaves two cases:
- The identity: u = v = w = 0.
- The swap (a,b,c') = (s,s,t), (a',b',c) = (t,t,s): then u = v = w = s − t.

**(⇐)** Suppose x+2y+3z = x'+2y'+3z'. Put u = x−x', v = y−y', w = z'−z. Then u+2v = 3w, so u = v = w = d.
- If d = 0, the solution is the identity.
- If d ≠ 0: x+z = x'+z' with x ≠ x', so the Sidon property gives x = z', z = x'. Likewise y+z = y'+z' gives y = z', z = y'. So (x,y,z) = (a,a,b) and (x',y',z') = (b,b,a), the swap.

**Fourier form.** With P = |F|^2 and D̂ = P − (k−1): ∫ D̂(t)D̂(2t)D̂(3t) dt = k^2 − k + 1.

### Theorem C (triple-correlation equivalence)
G(t) = Σ_n r(n)e(nt). Parseval and Lemma P give ∫|G|^2 = k^3 + k^2 − k.

**Central arc.** Pass to a subsequence where A/N → ν weakly, and let φ be the characteristic function of X+2Y+3Z with X, Y, Z i.i.d. ν.
- G(θ/N)/k^3 → φ(θ) uniformly on |θ| ≤ K.
- So ∫_{|t| ≤ K/N} |G|^2 = (k^6/N)(∫_{|θ| ≤ K} |φ|^2 + o(1)).
- Let K → ∞ slowly and apply Plancherel: this tends to ρQ·k^3.

**Conclusion.** ρQ = 1 − m + o(1).

**Bound via Q.** g_ν is a density supported on an interval of length 6, so Cauchy–Schwarz gives Q ≥ 1/6. Hence ρ ≤ 6(1 − m).

**Pairwise behaviour.** ∫_0^1 u(t)u(2t) dt = 1 = (∫u)^2 for u = |F|^2/k. The central-arc share of this integral is O(k^2/N) → 0. So all pair correlations equal 1 on the minor arcs, and the problem sits exactly at triple order.

**Values at the barrier.** With x2's barrier measure (Q_* = 0.194117, ρ_* = 4.0212) we get m_* = 1 − 0.78059 = 0.21941. A lower bound m ≥ m_* + η for near-extremal sets would push the min-max below 4.0212 (see mahler_coarse.py for the coupled optimisation).

### Theorem F (relaxation barrier)
**Construction.** Let h be x2's piecewise-constant density (M = 240 bins; x2_minmax_M240_P4_s3.json). Take
- λ = ρ_*^{1/3} N^{−2/3}, and
- f_N(x) = (1 − ε) λ h(x/N).

**Size.** For large N, f_N ≤ 1 and Σ f_N = (1 − ε)(ρ_* N)^{1/3}(1 + o(1)).

**Representation bound.** r_σ(f_N)(n) = (1 − ε)^3 λ^3 [N^2 g_σ(n/N) + O(N)]. The O(N) is the Riemann-sum error for a piecewise-constant h, and covers the P2 diagonal as well. This is ≤ (1 − ε)^3 ρ_* ‖g_σ‖_∞ (1 + O(1/N)) < 1, because ρ_* ‖g_σ‖_∞ ≤ 1. I recomputed sup g_σ = 0.248683 for all four σ (q_of_barrier.py).

**The class covered.** Every genuine 1_A, and every f_N, satisfies: r_σ(f)(n) ≤ 1 except on ≤ k^2 values n, where r_σ(f)(n) ≤ 2 (for P2, off the diagonal). So no argument valid on this class can prove a constant below 1.5904.

**What the class covers:**
- all image-distribution arguments: counting (6N)^{1/3} and x2's kurtosis 5.3238;
- sub-interval counts (f_N is smooth at every scale ≫ 1);
- residue and Bohr-set increments (f_N is equidistributed mod q, and on bounded-rank Bohr sets, up to O(q/N));
- additive-energy upper bounds: E_{λ,μ}(f_N) ≍ k^4/N ≪ k^2, so f_N satisfies every energy upper bound that valid sets do;
- Fourier L^2/L^4 arguments using Σ r^2 ≤ (max r)·Σ r.

**What escapes the class.** Only consequences of f^2 = f at main-term order, namely Σ r^2 ≥ Σ r. For f_N, Σ r^2 = ρQ·Σ r, whereas for sets Σ r^2 ≈ Σ r. This difference is exactly the minor-arc mass of Theorem C.

**Uniform weight.** f ≡ (3/N^2)^{1/3} already gives ρ = 3, because max_n #{x+2y±3z = n} = N^2/3 (verified).

### Theorem M (Mahler)
- ∫_0^1 log|F(jt)| dt = ∫_0^1 log|F(t)| dt = m(F) for every integer j ≠ 0. So ∫ log|G|^2 = 6 m(F) = 3 log(M(F)^2) ≥ 3 log(ck).
- On |t| ≤ K/N, log|G|^2 ≤ 6 log k. So the central arc contributes ≤ (2K/N)·6 log k → 0 to the integral.
- Jensen on the complement, which has measure 1 − O(K/N), gives ∫_minor |G|^2 ≥ (1 − o(1)) c^3 k^3.
- So m ≥ c^3, and by Theorem C, ρQ ≤ 1 − c^3 + o(1).

**When it bites.** At the barrier this constrains only if c^3 > 0.21941, i.e. c > 0.6031. Numerically (mahler_coarse_output.txt) the coupled min-max is:
- unchanged for c ≤ 0.58;
- 3.93 at c = 0.62;
- 3.79 at c = 0.65;
- 3.52 at c = 0.70.

For smooth f the Mahler measure is tiny (c = 0), so this inequality genuinely uses integrality. But it needs c > 0.603, while valid sets of every type have c ≈ e^{−γ} = 0.5615 + O(1/k) (table below). For general 0/1 polynomials, M(F) can even equal 1 (digit sets, verified). I know of no lower bound M(F_A)^2 ≥ c|A| for Sidon sets.

### Route-by-route barriers (task 3)
- **Freiman / BSG / Plünnecke.** A is Sidon with |A+A| = C(k+1, 2). Every pair energy E(λA, μA) is the trivial k^2 (Lemma P). Doubling is ≍ k and energy is minimal, so the structure theorems have no input. Barrier: maximal dissociation.
- **AP / Bohr density increments.**
  - Validity is affine-invariant, so restricting to a progression P of length L gives a valid set with |A ∩ P| ≤ (5.32 L)^{1/3}.
  - Covering [N] by N/L such pieces gives k ≲ N L^{−2/3}. This is worse unless L ≍ N, because x ↦ x^{1/3} is concave, so subdivision loses.
  - Increments also need density ≫ N^{−o(1)}, but here the density is N^{−2/3}.
  - Finally, f_N is equidistributed in all bounded-complexity Bohr sets, so Theorem F caps any increment scheme.
- **Additive energy.** All 4-variable energies are forced to their minimum. The first nontrivial count is the 6-variable Σ r^2 = k^3 + k^2 − k, which is Parseval. The relaxed class satisfies all energy upper bounds, so energy arguments are capped at 1.59 (Theorem F).
- **Fourier L^4 / L^6.** The identities ∫ P^2 = 2k^2 − k, ∫ P(t)P(jt) = k^2 and ∫ G·Ḡ = k^3 + k^2 − k are all satisfied up to lower-order terms by f_N-type objects. The only main-term integral inequality is minor mass ≥ (1 − ρQ)k^3, so a proof needs a lower bound on the minor-arc triple correlation (Theorem C). L^p norms of a single dilate give no information about it, because the three dilates are pairwise uncorrelated. The L^0 version (Theorem M) is the one free bound, and it falls short (c ≈ 0.56 < 0.603).
- **Sub-intervals / positions.** The joint distribution of (position, residue, scale) is realised by f_N, which is smooth at every scale ≫ 1 (Theorem F).
- **Polynomial / slice rank (F_p^n model).**
  - Slice rank on the D-formulation gives |A| ≤ Γ_p^{n/2}, worse than counting p^{n/3}.
  - Grouping pairs gives (0.45p)^n.
  - The F_p^n analogue is equally open.
- **Tilings.** Exact cyclic tilings A ⊕ 2A ⊕ 3A = Z_M are impossible for k ≥ 3 (Coven–Meyerowitz T1). Near-tilings are unconstrained by this. The data show cyclic density decreasing in k: 1.14, 0.73, 0.54, 0.48 for k = 2..5.

## COMPUTATION
All files are in `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\big\crux\cg16x-3\`.

- **Shared code.** `common.py`: validity test (fast and brute), Sidon test, greedy. `testsets.py`: the families (natural-order greedy, random-order greedy, the base-14 construction, and the N^{1/4} construction A_{p,T} from cg16-2). All of them are validated.
- **test_reform.py → test_reform_output.txt.**
  - 4000 random sets: 1477 valid; 0 mismatches between fast and brute validity; 0 mismatches with Theorem R.
  - 400 perturbed greedy sets: 29 valid, 0 mismatches.
- **verify_lemmas.py → verify_lemmas_output.txt.** Theorem R and every identity of Lemma P hold exactly on:
  - greedy sets (k = 8, 14, 20);
  - random-greedy sets;
  - base-14 sets with k up to 25;
  - quarter-construction sets for p = 17..109.

  It also checks max_n r_σ = N^2/3 for the uniform weight (N = 300, 1000).
- **mahler.py → mahler_output.txt.** The dilation identity holds to Monte Carlo accuracy. Values of M^2/k:

  | family | M^2/k |
  |---|---|
  | greedy | 0.578, 0.571, 0.568 |
  | random greedy | 0.568 – 0.577 |
  | base-14 | 0.576 → 0.565 (k = 37) |
  | quarter construction | 0.582 → 0.575 |
  | random sets | 0.563 – 0.572 |
  | digit set | 1/64 |

- **q_of_barrier.py.** For x2's ν: sup g_σ = 0.248683 and Q = 0.194117, identical for all four σ.
- **mahler_coarse.py → mahler_coarse_output.txt.** The coupled min-max V(c), at M = 120:

  | c | V(c) |
  |---|---|
  | 0 | 3.992 |
  | 0.5615 | 3.992 |
  | 0.58 | 3.992 |
  | 0.62 | 3.934 |
  | 0.65 | 3.791 |
  | 0.70 | 3.516 |

- **exact_span.py → exact_span_output.txt.** Complete DFS for minimum spans (k^3/(n+1) in brackets):
  - n(3) = 7, A = {0, 1, 7} [3.375]
  - n(4) = 23, A = {0, 1, 19, 23} [2.667]
  - n(5) = 53, A = {0, 1, 8, 47, 53} [2.315]
  - n(6) > 111 [< 1.93]

  ub_search.py gives the upper bounds n(6) ≤ 150, n(7) ≤ 330, n(8) ≤ 520.
- **cyclic_min.py → cyclic_min_output.txt.** Complete search for the minimum modulus M of a valid k-set in Z_M (T injective mod M off the diagonal; such sets lift to valid integer sets):

  | k | M_min | example | perfect M |
  |---|---|---|---|
  | 2 | 7 | {0,1} | 7 (attained) |
  | 3 | 37 | {0,1,11} | 25 |
  | 4 | 119 | {0,1,7,29} | 61 |
  | 5 | 259 | {0,1,28,49,223} | 121 |

- **greedy_scan.py → greedy_scan_output.txt.** Natural greedy to N = 200000 gives k = 23. k^5/N stays at 30–41, so the greedy exponent is about 1/5.

## STILL MISSING
- Tasks (1) and (2) themselves.
- The precise open target this work isolates: prove (1/k^3)∫_{|t| > K/N} |F(t)F(2t)F(3t)|^2 dt
  - ≥ 0.2195 + η for valid A with |A| ≍ N^{1/3} (this beats 1.59), or
  - → 1 (this gives o(N^{1/3})).
- Jensen with Mahler gives only (M(F)^2/k)^3, which is about 0.177 for random-like sets, and no unconditional lower bound on M(F_A)^2/k is known for Sidon A.
- A proof must use the D-structure (Theorem R) of near-extremal sets, beyond one-variable distributional information about |F|.
- Not done:
  - a rigorous certificate for the min-max V(c) (it is numerical);
  - n(6) exactly;
  - M_min(6) (perfect value 211).
- Atlas and harness were not updated, because the task confined writing to this folder.
