# cg16x-4: Zhao's question (Green OP 16), g(N) for x+2y+3z = x'+2y'+3z'

## VERDICT
partial. No construction with exponent > log2/log14 ≈ 0.2627 was found. Proved instead:

- **(A)** The base-14 scheme is correct, with a short complete proof, so g(N) ≥ N^{log2/log14 − o(1)}. It is checked exhaustively for m ≤ 11.
- **(B)** A sharp barrier: no scheme of the form "binary digits in base 7 plus any appended check" can exceed log2/log14. So the scheme is optimal in its class. This improves ANSWER-x1's B4 cap of 0.3101 to 0.2627.
- Exhaustive and structural evidence that the other routes asked about do not beat it:
  - product D-blocks;
  - ternary D-hosts;
  - thinning the Singer, Bose–Chowla, Erdős–Turán and Ruzsa sets.

## RESULT
1. **Lower bound (confirmed).** Take B ⊂ [0,2^m) with no nontrivial u+2v=3w (Behrend-type, |B| = 2^{m−O(√m)}), a prime p > 3·2^m and K ≥ 7^m. Then
   A = { τ(n) + K·(n² mod p) : n ∈ B }, where τ(n) = Σ n_i 7^i over the binary digits n_i of n,
   is valid. Here |A| = |B| and max A < (p+1)·K ≈ 3·14^m, so g(N) ≥ N^{log2/log14 − o(1)}, with log2/log14 = 0.26264.
2. **Barrier (new).** Let T ⊂ {0,1}^m, let f : T → [0,Q) be any integer function, and let K ≥ 7^m/3. If A = {τ_7(t) + K f(t)} is valid (in fact, if it is merely Sidon), then |A| ≤ N^{log2/log14 + o(1)}.
   - Digit alphabets: for an alphabet Δ (|Δ| = d) in a carry-free base B > |Δ−Δ| with an appended check, the same proof gives ≤ log d/log(dB).
   - Product D-hosts: built from a block H_0 (h points, span s), they give ≤ r/(1+r) with r = log h/log(6s+1).
3. **No block beats the cube.** Every H_0 ⊂ [0,s] with H_0 − H_0 pattern-free and s ≤ 140 has log h/log(6s+1) ≤ log2/log7, with equality only for the binary cubes {0,1}, {0,1,7,8} and {0,1,7,8,49,50,56,57}. There is no 9-point block with span ≤ 140. In {0,1,2}³ the largest D-condition set has 8 points (the binary cube).
4. **Thinning classical Sidon sets.** Their largest valid subsets (greedy, 30 restarts, up to N ≈ 7300) grow with local exponent 0.16–0.19. That is consistent with the random-like N^{1/5} and well below 0.2627.
5. **Pure binary cube in base 7, no check.** Here valid ⇔ T is a Sidon set in Z^m. I prove that binary Sidon codes have rate ≤ 3/4, so the exponent is ≤ 0.2672. This alone does not exclude the route. If the Cohen–Litsyn–Zémor rate bound ≈ 0.5753 holds (recalled from memory, not checked: no web), the cap drops to ≈ 0.205.

## KEY IDEA
**Theorem R** (ANSWER-x3, re-derived here): A is valid ⇔ A is Sidon and A−A has no pattern u+2v=3w other than u=v=w. The Sidon half alone gives the barrier.

- **Every check must be injective on fibers.** In an appended scheme, the difference of two elements is (host difference) + K·(check difference). For a fixed host difference δ, the pairs (t, t+δ) with both in T (the fiber S_δ) must have pairwise distinct check differences. So f(t+δ) − f(t) is injective on S_δ, which forces Q ≥ |S_δ|/2.
- **Projection finds a big fiber.** Freeze all but w = (1−R)m + 1 binary coordinates. The fibers of this projection then average 2 points, and their differences fall into only 3^w − 1 classes. So some δ has |S_δ| ≥ |T|/3^{(1−R)m+1}.
- **Optimising over R gives exactly log2/log14.** N ≥ 7^m·|S_δ|/6, and the resulting exponent R·log2 / (log7 + R·log2 − (1−R)·log3) increases in R, so its largest value is at R = 1.
- **The scheme meets the barrier with equality.** Its quadratic check turns pair-structured host collisions into the single linear equation n1 + 2n2 = 3n3', which Behrend kills. The check range p ≈ 3·2^m is within a constant of the barrier's forced Q ≈ 2^{m−1}.

## PROOF

### 1. Theorem R, the direction used: valid ⇒ Sidon
Suppose a − b = c − d = δ ≠ 0 with {a,d} ≠ {b,c}. Then a + 2c + 3b = b + 2d + 3a. Compare the coefficient each value carries on the two sides: (a:1, c:2, b:3) against (b:1, d:2, a:3). The cases c = b, d = a and so on are checked by hand, and in every case some value carries different weight on the two sides. So the solution is nontrivial. ∎

### 2. Correctness of the base-14 scheme (RESULT 1)
Let x = a(n1), y = a(n2), z = a(n3), and similarly x', y', z', and suppose x+2y+3z = x'+2y'+3z'.

**The equation splits.** The host part τ(n1) + 2τ(n2) + 3τ(n3) lies in [0, 7^m − 1], because τ(n) ≤ (7^m − 1)/6. Since K ≥ 7^m, the equation splits into a host equation and an exact check equation.

**Host equation.** Every base-7 digit of b1 + 2b2 + 3b3 with bits b_i is at most 6, so there are no carries and the equation holds digit by digit. Among the eight bit triples, only the digit value 3 has two representations, (1,1,0) and (0,0,1). So for each digit position i there is δ_i ∈ {−1,0,1} with
n1_i − n1'_i = n2_i − n2'_i = n3'_i − n3_i = δ_i.
Hence n1' = n1 − d, n2' = n2 − d and n3' = n3 + d as integers, where d = Σ δ_i 2^i.

**Check equation, taken mod p.** Substituting gives d·(−2n1 − 4n2 + 6n3 + 6d) ≡ 0, that is, d·(n1 + 2n2 − 3n3') ≡ 0 (mod p).
- If d = 0, the two triples are identical.
- If d ≠ 0, then p ∤ d because |d| < 2^m < p. Also n1 + 2n2 − 3n3' lies in (−3·2^m, 3·2^m), so n1 + 2n2 = 3n3' exactly. B has no nontrivial solution, so n1 = n2 = n3' =: n. Then n1' = n2' = n3 = n − d. So (x,y,z) = (a,a,b) and (x',y',z') = (b,b,a): the permitted swap.

**Size.** A Behrend set B ⊂ [0,2^m) avoiding u+2v=3w with |B| = 2^m·e^{−O(√m)} exists: the sphere construction with strict convexity, as in ANSWER-2, Lemma 5. Therefore |A| = N^{log2/log14 − o(1)}. ∎

### 3. The barrier (RESULT 2)
Let A = {τ_7(t) + K f(t)} be Sidon, with K ≥ 7^m/3, 0 ≤ f < Q, T ⊂ {0,1}^m and |T| = 2^{Rm}.

**Step 1: the check is injective on each fiber.** For δ ∈ {−1,0,1}^m, |τ_7(δ)| ≤ (7^m − 1)/6 < K/2. So each difference of A determines its host part τ_7(δ) and its check part f(t+δ) − f(t). The Sidon property makes all differences of distinct ordered pairs distinct. Hence g_δ = f(·+δ) − f(·) is injective on S_δ = {t ∈ T : t+δ ∈ T}. Its values lie in (−Q, Q), so |S_δ| ≤ 2Q − 1.

**Step 2: some fiber is large.** Fix a set W of w coordinates and group T by its coordinates outside W. There are 2^{m−w} classes of sizes n_j. The number of ordered pairs of distinct points in a common class is Σ n_j(n_j − 1) ≥ |T|²/2^{m−w} − |T|. Every such pair has a difference δ ≠ 0 supported in W, and there are at most 3^w − 1 such δ. Take w = ⌈(1−R)m⌉ + 1. Then |T|²/2^{m−w} ≥ 2|T|, so some δ ≠ 0 has |S_δ| ≥ |T|/3^w.

**Step 3: the bound.** N ≥ K(Q − 1) ≥ (7^m/3)·(|T|/(2·3^w) − 1). Hence
log|A|/log N ≤ R·log2 / (log7 + max(0, R·log2 − (1−R)·log3)) + o(1).
Write a = log2, b = log7, c = log3.
- On the branch where R·a ≥ (1−R)·c, the expression R·a/(b − c + R(a+c)) has derivative proportional to a(b−c) > 0, so it is largest at R = 1, where it equals a/(a+b) = log2/log14.
- On the other branch it is R·a/b ≤ (c/(a+c))·(a/b) ≈ 0.218.

∎

**Generalisations.**
- **Digit alphabets.** Replace 2 by d = |Δ| and 3 by e = |Δ−Δ|, in a base B > e with no carries. The same argument gives ≤ log d/log(dB).
  - Binary (B = 7): 0.2627.
  - Valid 3- and 4-letter digit sets ({0,1,7} in B = 43, {0,1,19,23} in B = 139): 0.226 and 0.219.
  - {0,1,2} in B = 13: only ≤ 0.300, so this alphabet is NOT excluded. There the host no longer satisfies the D-condition automatically: per coordinate there are 4 nontrivial solutions of u+2v=3w in {−2,…,2}. The check must then kill a 2-parameter family of linear relations rather than the single relation n1 + 2n2 = 3n3' (heuristic obstruction only).
- **Product D-hosts.** Take H = H_0^{⊕m} in base 6s+1. The D-condition is coordinatewise, because the digits of u+2v−3w lie in [−6s, 6s]. A one-block δ has fiber ≥ h^{m−1}. So the general cap θ/(1+σ) (|H| = M^θ, largest fiber M^σ, from Step 1) becomes ≤ r/(1+r) with r = log h/log(6s+1). This beats 0.2627 iff r > log2/log7.

### 4. Binary Sidon codes have rate ≤ 3/4 (RESULT 5)
Let X1, X2 be independent and uniform on a Sidon set T ⊂ {0,1}^m. The Sidon property gives H(X1+X2) ≥ 2·log|T| − 1. Subadditivity gives H(X1+X2) ≤ Σ_i H(X1_i + X2_i). If coordinate i equals 1 with probability p_i, the law of X1_i + X2_i is (q², 2pq, p²), whose entropy is 2h(p) − 2p(1−p) ≤ 3/2 bits, with the maximum at p = 1/2. So R ≤ 3/4 + o(1). Since base-7 binary T satisfies the D-condition automatically (Section 3), valid ⇔ Sidon, and the exponent is ≤ (3/4)·log2/log7 = 0.2672.

### 5. Why thinning structured Sidon sets fails (heuristic plus data)
- **Random-like count.** For a Sidon set of size ≈ N^{1/2}, the nontrivial solutions of x+2y+3z = x'+2y'+3z' form about N² six-term edges. A random-like subset of density ρ survives only if ρ⁶N² ≲ ρN^{1/2}, which gives |A| ≈ N^{1/5}.
- **No Behrend-type thinning.** On the Erdős–Turán set {2pk + (k² mod p)}, the only linear relation on the 4-parameter solution family is the six-term equation itself. So no Behrend-type thinning exists.
- **Singer and Bose–Chowla.** These tori have ≫ q³ collisions (ANSWER-x1, B2).
- **Data.** The measured local exponents below (0.16–0.19) agree.

## COMPUTATION
All runs are in Python on Windows, each under 10 minutes. Files are in this folder.

- **`verify_base14.py 11`** (literal check `valid_brute` for m ≤ 8; distinct-sum count `valid_count` for all m):
  - Every m = 2…11 is valid. With the check removed, the set is invalid from m = 4 on, so the check is needed.
  - The greedy B has sizes 3, 4, 7, 10, 16, 25, 37, 57, 83, 120 (about 2^{0.63m}), so the measured exponent is only ≈ 0.150. The limit 0.2626 needs Behrend density close to 1 and is approached only very slowly.
- **`sidon_thin.py 30 61`.** Largest valid subsets, every one re-verified exhaustively:

  | Set | Largest valid subset | Local exponent (p = 13 → 61) |
  |---|---|---|
  | Erdős–Turán, p = 61 | 10 of 61, N = 7321 | 0.162 |
  | Ruzsa | 9 of 60, N = 3569 | 0.180 |
  | Bose–Chowla | 9 of 61, N = 3664 | 0.189 |
  | Singer | 9 of 62, N = 3781 | 0.193 |
  | Greedy on all of [0, 7321] | 11 | 0.192 |

  The raw exponents at these sizes (0.26–0.27) are small-N artefacts and fall steadily.
- **`block_search.py 80`.** Largest h per span:

  | h | Span | Block | r = log h/log(6s+1) |
  |---|---|---|---|
  | 3 | 7 | [0,1,7] | 0.292 |
  | 4 | 8 | [0,1,7,8] (cube) | 0.356 |
  | 5 | 38 | [0,1,11,37,38] | 0.296 |
  | 6 | 44 | [0,1,10,34,43,44] | 0.321 |
  | 7 | 56 | — | 0.334 |
  | 8 | 57 | [0,1,7,8,49,50,56,57] (cube) | 0.356 |

- **`block_search2.py 9 58 140`.** No 9-point block with span ≤ 140 (444.6 s). Beating the cube would need h = 9 at s ≤ 79, h = 10 at s ≤ 106, h = 11 at s ≤ 139, h = 12 at s ≤ 179, or h = 16 at s ≤ 399.
- **`ternary_dhost.py`.** Exact maximum of a D-condition set in {0,1,2}^m (vectors): 4 for m = 2, and 8 for m = 3 (the binary cube; 28.8 s; no assumption that the set contains the origin). A 16-point set would have given 0.2648.

## STILL MISSING
- **The main goal:** any exponent above 0.2627. Routes not closed by the barrier:
  - checks interleaved with the host digits (K < 7^m/3);
  - non-digit D-hosts with σ well below θ;
  - alphabets of size ≥ 3 (e.g. {0,1,2} base 13, cap 0.300), where the check must also kill host patterns;
  - bases B < 7 with carries (entropy sketches leave narrow windows that I did not re-verify);
  - base-3 Cantor-type sets, where there is no product structure, so finite data says nothing about the asymptotics.
- **A proof of the block conjecture:** every H ⊂ [0,s] with H−H pattern-free has |H| ≤ (6s+1)^{log2/log7}. Exhaustive evidence covers s ≤ 140.
- **A counting bound σ ≥ φ(θ)** that would cap the general D-host framework below 1/3. I could only re-derive σ ≥ 3θ − 1, which allows 1/3.
- **The Cohen–Litsyn–Zémor value 0.5753** for binary Sidon codes is recalled from memory and was not checked.
- Nothing was written to the harness or the Atlas: the task confined writing to this folder.
