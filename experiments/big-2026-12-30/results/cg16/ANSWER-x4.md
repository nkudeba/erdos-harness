# cg16x-4: Zhao's question (Green OP 16), g(N) for x+2y+3z = x'+2y'+3z'

## VERDICT
partial. No construction with exponent > log2/log14 ≈ 0.2627 was found, including in the follow-up on the two open routes (see FOLLOW-UP at the end: route (2) is closed by a proof; route (1) is open only if product ternary D-codes reach rate 2.4934). Proved instead:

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

## FOLLOW-UP (coordinator request): the two open routes
Short answer: **neither route gives an exponent above log2/log14 in any form I could build.**

- **Route (2), interleaved checks:** closed by a proof. Spreading check digits never beats appending the check, and spreading them over Θ(m) positions strictly loses.
- **Route (1), alphabet {0,1,2} in base 13:**
  - The digit-level condition that forces the one-parameter family is a global "ternary D-code" condition, not a digit-by-digit one. No Behrend-type (3^{m−o(m)}) set satisfies it.
  - After the check, the exponent is log c/log(13c) for any tensor-product host, where c is the code's rate per coordinate.
  - Beating 0.2627 needs c > 2.4934. I found codes with c = 2.115 and proved c ≤ 2.6431, so the case is not excluded but not supported either.

### Route (1): alphabet {0,1,2}, base 13

**(1a) Digit-level patterns.** Take digits in {0,1,2} and base 13. Then x+2y+3z = x'+2y'+3z' has no carries and holds coordinate by coordinate. Write (u_i, v_i, w_i) = (x_i − x'_i, y_i − y'_i, z'_i − z_i). Each coordinate's triple satisfies u_i + 2v_i = 3w_i with entries in {−2,…,2}, and there are exactly 9 such triples (enumerated):

- 5 one-parameter triples, u_i = v_i = w_i = δ_i ∈ {−2,…,2};
- 4 others: ±(2,−1,0) and ±(−1,2,1).

Each of the 4 others has a digit difference of ±2 in u or v. Two consequences:

- **Per-digit forcing reduces to binary digits.** A coordinate forces the one-parameter family on its own iff its digit set has a pattern-free difference set, which within {0,1,2} means at most 2 digits. A 3-letter digit set needs span ≥ 7 ({0,1,7}, exhaustive block search), hence base 43, and caps the exponent at log3/log129 = 0.226.
- **The global condition is a ternary D-code.** Every collision is one-parameter, (x', y', z') = (x − δ, y − δ, z + δ) with δ a vector, iff T − T has no nontrivial u + 2v = 3w in Z^m. Call such T a ternary D-code. Products of D-codes are D-codes, so the best rate is a supremum over block sizes.

**(1b) Size of ternary D-codes.**

*Upper bound (proved, `tern_entropy.py`).*
- Let X, Y, Z be independent and uniform on a D-code C. Then S = X+2Y+3Z determines (Q, P) = (X−Y, X+Z), and given (Q, P), X determines Y and Z.
- Hence 3·log|C| = H(S) + H(X | Q, P) ≤ Σ_i [H(S_i) + H(X_i | Q_i, P_i)], where (X_i, Y_i, Z_i) are i.i.d. with the marginal p_i of coordinate i.
- Maximising the bracket over p numerically gives 4.20675 bits at p = (0.316, 0.368, 0.316). So |C| ≤ 2^{1.40225m} = 2.6431^m.
- The same computation for binary digits gives exactly 2^m, which is tight (the cube).

*Lower bound (computed).* The largest D-codes found are:

| m | Size | Rate per coordinate | How found |
|---|---|---|---|
| 1 | 2 | 2 | — |
| 2 | 4 | 2 | — |
| 3 | 8 | 2 | exact search |
| 4 | **20** | 2.115 | iterated greedy, two seeds |
| 5 | 42 | 2.112 | iterated greedy |
| 6 | 80 | 2.075 | product of the 20-point and 4-point codes (iterated greedy alone found 75) |

Each code was re-verified by brute force over its difference set (`tern_ls.py`). New: ternary D-codes beat the binary cube, 20 > 2^4. One 20-point code, used below:
{0001, 0102, 0110, 0121, 0211, 0222, 1001, 1012, 1100, 1102, 1121, 1201, 1220, 1222, 2012, 2100, 2111, 2201, 2212, 2220}.
Its largest fiber has 8 points, and 104 of its 162 nonzero differences occur at least twice.

**(1c) The check kills the one-parameter family (proved).**

*Construction.*
- C_0 is a D-code block in {0,1,2}^{m_0}, and φ : C_0 → [0, ℓ_0) is an injective linear map.
- The host is C = C_0^k, with Φ(t) = Σ_j φ(t^{(j)})·ℓ_0^j, a Freiman 2-homomorphism that is injective with range ℓ_0^k.
- T = {t ∈ C : Φ(t) ∈ B + s}, where B is a Behrend set avoiding u+2v=3w and the translate s is chosen so that |T| ≥ |C|·ℓ_0^{−o(k)}.
- p is a prime in (3ℓ_0^k, 6ℓ_0^k), K = 13^{m_0 k}, and A = { h(t) + K·(Φ(t)² mod p) : t ∈ T }, where h(t) reads the digits of t in base 13.

*Proof of validity.*
1. The host part h(x) + 2h(y) + 3h(z) is less than K, so the equation splits into a host part and a check part.
2. By the D-condition, the host collision is one-parameter with a vector δ.
3. Because Φ is a Freiman 2-homomorphism, the check difference is ≡ 2Φ(δ)·(Φ(x) + 2Φ(y) − 3Φ(z')) (mod p).
4. Φ(δ) ≢ 0, because Φ is injective and 0 < |Φ(δ)| < p. And |Φ(x) + 2Φ(y) − 3Φ(z')| < p. So Φ(x) + 2Φ(y) = 3Φ(z').
5. Behrend then gives Φ(x) = Φ(y) = Φ(z'), and injectivity gives x = y = z'. This is the permitted swap.

*Exponent.* The construction gives |A| = N^{e − o(1)} with
e = log|C_0| / log(13^{m_0}·ℓ_0).
- For the 20-point block, the best linear φ has λ = (−2, −5, 0, 6) and ℓ_0 = 25, so e = log20/log(13^4·25) = **0.2223**.
- With an ideal ℓ_0 = 20 it would be 0.2260. Both are below 0.2627.

*Exhaustive verification* (`tern_construct.py`; distinct-sum count, plus a literal check for k = 1):

| k | |T| | N | Valid? | Measured exponent |
|---|---|---|---|---|
| 1 | 9 | 1,861,056 | yes | 0.152 |
| 2 | 55 | 1.49·10^{12} | yes | 0.143 |

The same T without the check is invalid.

**(1d) Obstruction for every tensor-product host, with any appended check.**
- For C = C_0^k, some difference supported on one block has fiber ≥ |C_0|^{k−1}.
- The Sidon half of Theorem R forces Q ≥ |C_0|^{k−1}/2, as in Section 3, Step 1.
- So e ≤ log c / log(13c), where c = |C_0|^{1/m_0}.
- This exceeds log2/log14 iff c > 13^{log2/log7} = 2.4934.

Known: 2.115 ≤ sup c ≤ 2.6431. A product ternary D-code of rate > 2.4934 would give an exponent above 0.2627 at once. No data supports one: the rate is flat at about 2.11 for m = 4, 5, and m = 6 gives 80 = 20·4, so its own search found nothing better than products. Such a code would also contradict the block conjecture of RESULT 3, since a code in base 13 is an integer D-block with 6s+1 = 13^m.

**(1e) Non-product ternary codes.**
- The projection bound alone only needs c > 3^{0.648} = 2.038, which the codes above already exceed.
- To use that room, the check range must be about the largest fiber, which is far below |T|. The quadratic check needs Φ(a) ≢ Φ(b) (mod p) whenever a − b occurs at least twice in T.
- A random Φ followed by deleting bad elements brings p back to about |T|. Taking subsets of products does not help, because the exponent is increasing in the outer rate.
- Open: a D-code with largest fiber M^σ, σ well below θ, together with a structured Φ. I have no candidate.

### Route (2): interleaved checks

**Lemma (interleaving, proved).**

*Setting.*
- Each element is written in mixed radix with m data positions, each holding a bit and having radix ≥ 7.
- There are J check positions. Position j holds a digit in [0, q_j] (q_j ≥ 1) and has radix ≥ 6q_j + 1, so x+2y+3z never carries.
- A is a set of such numbers with data part t ∈ T ⊂ {0,1}^m and check part c(t). The positions may be in any order, e.g. interleaved.

*Claim.* If A is merely Sidon, then:
- (i) its largest fiber satisfies F ≤ Π_j (2q_j + 1);
- (ii) N ≥ 7^{m−1}·Π_j (6q_j + 1) ≥ 7^{m−1}·(7/3)^J·F;
- (iii) log|A|/log N ≤ R·log2 / (log7 + (J/m)·log(7/3) + R·log2 − (1−R)·log3) + o(1) ≤ log2/log14, where |T| = 2^{Rm}, with strict loss whenever J ≥ εm.

*Proof.*
1. Differences decode position by position, because each digit difference is smaller in absolute value than half its radix.
2. So the Sidon property makes the check-difference vectors c(t) − c(t−δ) distinct over the fiber S_δ. These vectors lie in Π_j [−q_j, q_j], which gives (i).
3. For (ii), look at the top position: some element has a nonzero digit there. If it is a check position, N ≥ q_top·Π(lower radices) and q_top ≥ (6q_top + 1)/7. If it is a data position, N ≥ Π(lower radices).
4. Also 6q + 1 ≥ (7/3)(2q + 1) for q ≥ 1.
5. For (iii), combine with the projection bound F ≥ |T|/3^{(1−R)m+1} and optimise over R exactly as in Section 3. ∎

So any carry-free placement of check digits is at best equivalent to one appended check digit. Many small interleaved check digits strictly lose, because each pays radix 6q + 1 for only 2q + 1 distinct differences.

**Exhaustive check** (`route2_exhaustive.py`): least check on the full binary cube in base 7, every result re-verified by distinct-sum count.

| m | Appended: least Q | Appended: N | Interleaved check bits: least J | Interleaved: N |
|---|---|---|---|---|
| 2 | 2 | 57 | 1 | 57 (the two schemes coincide) |
| 3 | 5 (barrier: Q ≥ 3) | 1428 | 2 (barrier: 3^J ≥ 4) | 2752 |

The m = 4 run was stopped to respect the one-heavy-job rule.

**If carries are allowed in the data digits (base < 7) instead:** collisions are no longer one-parameter. For example, in base 6 the binary cube's difference set contains (u, v, w) = (−7, 5, 1), with balanced digits (−1,−1), (−1,1), (1,0) and −7 + 10 = 3. The check then faces a multi-parameter family of linear relations, the same obstacle as in (1e).

### Still missing (routes 1 and 2)
- Decide whether product ternary D-codes reach rate 2.4934. The entropy bound leaves room up to 2.6431; data from m ≤ 6 says about 2.11.
- A D-host with σ < θ and a structured check (1e).
- Base < 7 with carries.

## FINAL STEP (coordinator request): large ternary D-codes vs the 2.4934 threshold
Question: does some block C_0 ⊂ {0,1,2}^{m_0} with C_0 − C_0 pattern-free (a D-code) have rate |C_0|^{1/m_0} > 2.4934? Only then can route (1) beat 0.2627 with tensor products.

The threshold also covers every subset of a product of a fixed block. For T ⊂ C_0^k, the projection argument inside the product goes through because the differences of C_0 number at most 5^{m_0} < 13^{m_0}. The exponent is still ≤ log c/log(13c).

**Answer: not decided asymptotically, but excluded for every block of dimension ≤ 7.** No search found a block above rate 2.13.

### Exact and best-found sizes
Best codes are saved as JSON in this folder, `tern_best_m{m}.json`. Each file holds the code, its size and how it was verified.

| m | Best size | Rate | How | Target 2.4934^m | Proved upper bound on f(m) |
|---|---|---|---|---|---|
| 3 | 8 | 2.000 | exact (`ternary_dhost.py`) | 15.5 | 8 |
| 4 | **20** | 2.115 | **exact** (`tern_exact4.py`) | 38.7 | **20** |
| 5 | 43 | 2.122 | iterated greedy, 4 unseeded runs (40, 43, 41, 42) plus 1 seeded run | 96.4 | 60 |
| 6 | 86 | 2.101 | product 43 × 2; a 400 s seeded search (1,614 rounds) found no improvement | 240.3 | 180 |
| 7 | 172 | 2.086 | product 43 × 4; a 420 s seeded search (141 rounds) found no improvement | 599.2 | 540 |
| 8 | 400 | 2.115 | product 20 × 20 (D-codes multiply; factors verified), not re-verified directly | 1494 | 1620 |

**f(4) = 20 exactly.**
- If some code had ≥ 21 points, a last-coordinate slice would have ≥ 7 points. Up to the reflection x_4 → 2 − x_4, that slice is slice 0 or slice 1. Up to the 48 symmetries of the other three coordinates, it contains one of 168 orbit representatives, out of 6,028 three-dimensional D-codes with ≥ 7 points.
- Branch and bound then uses two facts: every axis slice is a 3-dimensional D-code, so it has ≤ 8 points; and the code stays a D-code when points are removed. The search found no 21-point code: 94,690 nodes, 168 s.
- Sanity run: with target 20 the same search finds a 20-point code at once.

**Finite exclusion (proved).**
- Slicing along one coordinate gives f(m) ≤ 3·f(m−1). With f(4) = 20 this gives f(5) ≤ 60, f(6) ≤ 180 and f(7) ≤ 540, which are below 2.4934^m (96.4, 240.3, 599.2).
- So **no D-code block of dimension ≤ 7 has rate > 2.4934**, and no product of such blocks, or subset of one, beats 0.2627 in route (1).
- Dimension 8 would also be excluded by f(5) ≤ 55, since 27·55 = 1485 < 1494. This is not proven.

**Verification.**
- The m = 4, 5 and 6 codes: brute force over all pairs in C − C.
- The m = 7 code: every nontrivial coordinate pattern, 9^m − 5^m of them, is tested against a freshly recomputed C − C. This checker agrees with brute force on the m = 4 and m = 5 codes, and rejects corrupted copies of both.

### Upper bound: tightened from 2.6431^m to 2.5774^m (proved)
- **(1,2)-Sidon lemma.** Put w = 0 in the D-condition. Then x + 2y = x' + 2y' with x, y, x', y' ∈ C forces x = x' and y = y'. Equivalently, (C−C) ∩ 2(C−C) = {0}. This property also forbids 3-point lines.
- **Entropy step.** For X, Y independent and uniform on C:
  2·log|C| = H(X + 2Y) ≤ Σ_i H(X_i + 2Y_i) ≤ m·max_p H(p ∗ 2p) = 2.731804·m bits,
  with the maximum near p = (0.314, 0.372, 0.314) (`tern_entropy3.py`). Hence **|C| ≤ 2.5774^m**.
- **What did not help.**
  - The four sign variants X ± 2Y ± 3Z of the three-variable bound, alone or in any convex combination, all give 2.6431 (`tern_entropy2.py`).
  - Block versions of either bound can only be weaker, because the projection of a D-code is unconstrained.
  - Density (slice) arguments cannot give a rate below 3.
- **Where the slack is.** The remaining gap, 2.122 ≤ sup rate ≤ 2.5774, lies in the per-coordinate subadditivity step. It treats coordinates as independent, while a D-code needs the other coordinates to resolve each coordinate's ambiguity.
- **Not attempted.** A Delsarte-type linear programme does not apply directly: no single difference is forbidden, and the constraints involve pairs and triples of differences.

### Verdict on the last opening
- Rate > 2.4934 is **not proven impossible**: the proved bound is 2.5774.
- It **is** impossible for blocks of dimension ≤ 7, and exact or heuristic data for m ≤ 8 gives rates 2.10–2.12.
- So route (1) through product ternary D-codes needs a block of dimension ≥ 8 with rate > 2.4934, far above the observed 2.10–2.12. No evidence of one was found.
