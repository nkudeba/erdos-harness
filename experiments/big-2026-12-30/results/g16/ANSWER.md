VERDICT: partial

RESULT: For every k >= 1 there is an explicit set A_k ⊆ {1,...,2*28^k} with |A_k| = 2^k and no nontrivial solution of x+2y+3z = x'+2y'+3z' (here "trivial" is the brief's per-value definition). Hence g(N) >= (N/56)^θ for all N >= 56, where θ = log 2/log 28 = 0.20801... So g(N) >> N^0.208. This beats the greedy exponent 1/5, which the brief gives as the best known for the coefficients (1,2,3). It does not answer Zhao's question (exponent 1/3 - o(1)), which stays open. I also prove two generalizations (Theorem 2: good seeds mod L; Theorem 3: integer digit sets whose difference set is (1,2,-3)-free, which allows "shift" coincidences) and limits on the method (Section 5 and the remark after Theorem 3). Computer search shows that no small seed beats the binary one.

KEY IDEA: Write the elements in base 7 using only the digits 0 and 1. Then any solution must be a trivial solution in every single digit: either the identity, or the swap (1,1,0 | 0,0,1). So the only way to get a nontrivial global solution is "mixing": swap digits on a set S and proper-identity digits on a disjoint set I. To rule that out, append one check coordinate r(c) = (sum c_i 4^i)^2 mod P, with P a prime larger than 4^k. For a mixed configuration, the weighted sum of the squares factors exactly as 2·(sum over S of ±4^i)·(sum over I of d_i 4^i) with d_i in {±1,±2,±3}. Both factors are nonzero integers smaller than P, so the check equation fails mod P. A quadratic check is the right tool because, along the six points of the mixing pattern, the 6-term weighted sum of any quadratic form collapses to a single S-by-I bilinear term.

PROOF.

Notation. Let w = (w_1,...,w_6) = (1,2,3,-1,-2,-3). A 6-tuple (a_1,...,a_6) of integers is a solution if sum_j w_j a_j = 0, i.e. a_1+2a_2+3a_3 = a_4+2a_5+3a_6. By the brief's per-value definition, a solution is trivial iff either (a_1,a_2,a_3) = (a_4,a_5,a_6), or a_1 = a_2 = a_6 and a_3 = a_4 = a_5. The second case is (x,y,z) = (a,a,b), (x',y',z') = (b,b,a).

Construction. Fix k >= 1 and a prime P with 4^k < P <= 2*4^k (Bertrand). For c = (c_0,...,c_{k-1}) in {0,1}^k put
  x(c) = sum_i c_i 7^i,   v(c) = sum_i c_i 4^i,   r(c) = the residue of v(c)^2 mod P in {0,...,P-1},
  a(c) = 1 + x(c) + 7^k r(c),   A_k = { a(c) : c in {0,1}^k }.
Size and range: 0 <= x(c) <= (7^k-1)/6 < 7^k, so a(c) - 1 ≡ x(c) (mod 7^k) determines x(c), and the base-7 digits of x(c) determine c. Hence |A_k| = 2^k. Also 1 <= a(c) <= 1 + (7^k-1)/6 + 7^k(P-1) < 7^k P <= 2*28^k.

Lemma 1 (lowest nonzero digit). Let K >= 2 and let f_0,...,f_{n-1} be integers, not all 0, such that K does not divide f_i whenever f_i != 0. Then sum_i f_i K^i != 0.
Proof. Let i0 be the least index with f_{i0} != 0. Then the sum is ≡ f_{i0} K^{i0} (mod K^{i0+1}), and this residue is nonzero because K does not divide f_{i0}. ∎

Lemma 2 (one binary digit). For b in {0,1}^6, sum_j w_j b_j = 0 iff (b_1,b_2,b_3) = (b_4,b_5,b_6) or b is (1,1,0,0,0,1) or (0,0,1,1,1,0).
Proof. The map (b_1,b_2,b_3) -> b_1+2b_2+3b_3 takes the values 0,1,2,3,3,4,5,6 on 000,100,010,110,001,101,011,111. The only coincidence is 110 / 001. ∎

Lemma 3. If p,q,s are in {0,1} and not all equal, then p+2q-3s is in {±1,±2,±3}.
Proof. The six cases 100,010,110,001,101,011 give 1, 2, 3, -3, -2, -1. ∎

Theorem 1. A_k has no nontrivial solution.
Proof. Let a(c^1),...,a(c^6) in A_k satisfy sum_j w_j a(c^j) = 0. Write c^j = (c^j_0,...,c^j_{k-1}).

Step 1 (split). Since sum_j w_j = 0, we get 0 = X + 7^k R, where X = sum_j w_j x(c^j) and R = sum_j w_j r(c^j). Here X = sum_i e_i 7^i with e_i = sum_j w_j c^j_i in [-6,6]. So |X| <= 6(7^k-1)/6 < 7^k. Since 7^k divides X, X = 0 and hence R = 0. Each nonzero e_i satisfies |e_i| <= 6, so 7 does not divide it, and Lemma 1 (K = 7) gives e_i = 0 for every i.

Step 2 (digit types). By Lemma 2 every digit i is one of three types:
- swap: (c^1_i,...,c^6_i) is (1,1,0,0,0,1) or (0,0,1,1,1,0);
- constant: all six bits are equal;
- proper identity: (c^1_i,c^2_i,c^3_i) = (c^4_i,c^5_i,c^6_i) and these three bits are not all equal.
Let S, B, I be the sets of swap, constant and proper-identity digits.

Step 3 (no mixing means trivial). If S is empty, every digit has (c^1_i,c^2_i,c^3_i) = (c^4_i,c^5_i,c^6_i). So c^1 = c^4, c^2 = c^5, c^3 = c^6, and the solution is the identity. If I is empty, every digit has c^1_i = c^2_i = c^6_i and c^3_i = c^4_i = c^5_i. So c^1 = c^2 = c^6 and c^3 = c^4 = c^5, the solution has the form (a,a,b,b,b,a), and it is trivial.

Step 4 (mixing is killed by the check). Assume S and I are both nonempty. For i in S put α_i = c^1_i; then c^1_i = c^2_i = c^6_i = α_i and c^3_i = c^4_i = c^5_i = 1-α_i. For i in I put (p_i,q_i,s_i) = (c^1_i,c^2_i,c^3_i) = (c^4_i,c^5_i,c^6_i). For i in B let b_i be the common bit. Put
  σ = sum_{i in S} α_i 4^i,   σ' = sum_{i in S} (1-α_i) 4^i,   β = sum_{i in B} b_i 4^i,
  Π = sum_{i in I} p_i 4^i,   Q = sum_{i in I} q_i 4^i,   Σ = sum_{i in I} s_i 4^i.
Since v is additive over digits:
  v(c^1) = σ+Π+β, v(c^2) = σ+Q+β, v(c^3) = σ'+Σ+β, v(c^4) = σ'+Π+β, v(c^5) = σ'+Q+β, v(c^6) = σ+Σ+β.
Using u^2 - u'^2 = (u-u')(u+u'):
  sum_j w_j v(c^j)^2 = (σ-σ')(σ+σ'+2β+2Π) + 2(σ-σ')(σ+σ'+2β+2Q) - 3(σ-σ')(σ+σ'+2β+2Σ)
                     = 2(σ-σ')(Π+2Q-3Σ),
because the terms in σ+σ'+2β cancel (1+2-3 = 0).
- σ-σ' = sum_{i in S} (2α_i-1) 4^i has coefficients ±1 on the nonempty set S.
- Π+2Q-3Σ = sum_{i in I} (p_i+2q_i-3s_i) 4^i has coefficients in {±1,±2,±3} on the nonempty set I (Lemma 3).
By Lemma 1 (K = 4) both are nonzero, and each has absolute value at most 3(4^k-1)/3 < 4^k < P. Since P is a prime greater than 2, P does not divide 2(σ-σ')(Π+2Q-3Σ). But r(c) ≡ v(c)^2 (mod P), so 0 = R ≡ sum_j w_j v(c^j)^2 (mod P). This is a contradiction. ∎

Corollary. For N >= 56 let k = floor(log(N/2)/log 28) >= 1. Then A_k ⊆ {1,...,2*28^k} ⊆ {1,...,N}, and 28^{k+1} > N/2. So g(N) >= 2^k = (28^k)^θ > (N/56)^θ with θ = log 2/log 28 = 0.208014...

Theorem 2 (general seeds; same proof). Let A0 ⊆ {0,...,L-1} be an m-element set that is good mod L: the values x+2y+3z mod L (x,y,z in A0) are distinct except the forced coincidences (a,a,b) ~ (b,b,a). Let T ⊆ {0,...,K-1} be an m-element set with p+2r-3s ≢ 0 (mod K) unless p = r = s, and let φ: A0 -> T be a bijection. Take digits c_i in A0, x(c) = sum c_i L^i, v(c) = sum φ(c_i) K^i, a prime P with 3K^k < P <= 6K^k, and a(c) = 1 + x(c) + 6L^k (v(c)^2 mod P). The resulting set has m^k elements, lies in [1, 36 (LK)^k], and has no nontrivial solution. So g(N) >> N^{log m/log(LK)}.
Proof. As in Theorem 1:
- |X| < 6L^k, so X = 0.
- If a digit sum e_i is ≡ 0 mod L, goodness mod L makes that digit a trivial solution mod L, hence exactly trivial, so e_i = 0. Lemma 1 then gives e_i = 0 for all i.
- Every digit is identity or swap (a,a,b,b,b,a) with a ≠ b. Step 3 is unchanged.
- In Step 4 the coefficients φ(α_i)-φ(β_i) and φ(p_i)+2φ(r_i)-3φ(s_i) are nonzero mod K, and the two sums are smaller than 3K^k < P in absolute value. ∎
The binary seed (m=2, L=7, K=4) is Theorem 1. Exhaustive search (seeds.py, seeds.txt) gives the least moduli for small m: L_3 = 37 and K_3 = 7, so θ = 0.1977; L_4 = 119 and K_4 = 16, so θ = 0.1836. Both are worse than the binary seed's 0.2080, so small seeds do not improve Theorem 1.

Theorem 3 (integer digit sets with shift coincidences; same proof idea). Let T ⊆ {0,...,w} with 0 in T and |T| = m. Assume T-T is (1,2,-3)-free over Z: if D1+2D2 = 3D3 with D1,D2,D3 in T-T, then D1 = D2 = D3. Let B >= 2 be such that the values in V0 = {x+2y+3z : x,y,z in T} are pairwise incongruent mod B. Let K >= 2 divide no nonzero element of E = {x+2y-3z : x,y,z in T}. For c in T^k put x(c) = sum c_i B^i and v(c) = sum c_i K^i. Take a prime P > 3w(K^k-1)/(K-1), P > 2, an integer M > 6w(B^k-1)/(B-1), and a(c) = 1 + x(c) + M·(v(c)^2 mod P). Then {a(c)} has m^k elements, lies in [1, O_{w}((BK)^k)], and has no nontrivial solution. So g(N) >> N^{log m/log(BK)}.
Proof.
- Injectivity: T is incongruent mod B (because t+0+0 is in V0), so the digits of c can be read off from x(c) mod B, mod B^2, ...
- Split: X = sum_j w_j x(c^j) = sum e_i B^i with e_i in V0-V0, so |X| < M, hence X = 0. A nonzero e_i is not divisible by B, so Lemma 1 gives e_i = 0 for every i.
- Each digit: c^1_i+2c^2_i+3c^3_i = c^4_i+2c^5_i+3c^6_i, i.e. (c^1_i-c^4_i) + 2(c^2_i-c^5_i) = 3(c^6_i-c^3_i). By freeness this is a shift: c^1_i-c^4_i = c^2_i-c^5_i = c^6_i-c^3_i =: d_i.
- Put D = sum d_i K^i and v_j = v(c^j). Then v_4 = v_1-D, v_5 = v_2-D, v_6 = v_3+D, and a direct expansion gives sum_j w_j v_j^2 = 2D·F with F = v_1+2v_2-3v_6 = sum f_i K^i, where f_i = c^1_i+2c^2_i-3c^6_i is in E.
- If D = 0: a nonzero d_i = a-b satisfies 3d_i = a+2a-3b in E \ {0}, so K does not divide d_i. Lemma 1 gives all d_i = 0, and the solution is the identity.
- If F = 0: Lemma 1 gives all f_i = 0. Then (c^1_i-c^6_i) + 2(c^2_i-c^6_i) = 3·0, so freeness gives c^1_i = c^2_i = c^6_i, and then c^3_i = c^4_i = c^5_i = c^1_i - d_i. So c^1 = c^2 = c^6 and c^3 = c^4 = c^5, which is the trivial swap.
- Otherwise 0 < |D|, |F| < P, P is a prime greater than 2, and 2DF ≡ sum_j w_j r(c^j) = 0 (mod P). This is a contradiction. ∎
T = {0,1} (B = 7, K = 4) is Theorem 1. Search (tseeds.py, files tseeds_m*_w*.txt), all T with 0 in T, up to reflection:
- m = 3, w <= 40: best θ = 0.1977 (e.g. T = {0,1,11}, B = 37, K = 7).
- m = 4, w <= 45: best θ = 0.20801 exactly. This is achieved only by embedded squares {0,1}^2 such as {0,20,21,41}, with B = 49 and K = 16, i.e. Theorem 1 again.
- m = 5, w <= 40: best θ = 0.1763.
Remark (why Theorem 3 is the most general "factoring" version). Restrict q(U) = sum_j w_j U_j^2 to the hyperplane sum_j w_j U_j = 0 and work modulo translation. In the coordinates A1 = U1-U3, A2 = U2-U3, D1 = U1-U4, D2 = U2-U5 it is q = 2(A1D1+2A2D2) - (D1^2 + 2D2^2 + (D1+2D2)^2/3). This form is nondegenerate of rank 4, so it is not a product of two linear forms.
- Identity solutions span the plane D1 = D2 = 0, and swaps span the line (1,1,1,1). These solutions exist for every digit set, so the digit solutions span at least the 3-space {D1 = D2}.
- The only way to keep the weighted check sum a product of two linear forms (the mechanism of all proofs above) is for every digit solution to lie in {D1 = D2}. That is, every digit solution must be a shift, which is exactly the hypothesis of Theorem 3.
- For linear images of cubes {0,1}^n the cost is exactly 7^n · 4^n (V0 has 7^n elements; the bound K >= 4^n is the Minkowski argument in 5(a)). So among the sets tried, nothing beats 28 per bit.

5. Limits of the method (barriers; proved, but not the goal).
(a) Quadratic checks cannot be cheaper. Keep the binary base-7 part and the full cube {0,1}^k. Let the check be any function h(c) = sum_{i<=i'} η_{ii'} c_i c_{i'} + sum_i η_i c_i + η_0 with coefficients in an abelian group G.
- The proof of Theorem 1 shows that, for a mixed configuration, the weighted check sum is sum_{i in S, i' in I} ±η_{ii'}(p_{i'}+2q_{i'}-3s_{i'}). Monomials that miss S or miss I contribute 0.
- Take S = {s}. The sum becomes ±λ(d), where λ(e) = sum_i η_{si} e_i and d = p+2q-3s can be any vector with entries in [-3,3]\{0} on any nonempty I.
- So the 4^{k-1} values λ(e), for e in {0,1,2,3}^{[k]\{s}}, must be pairwise distinct, and |G| >= 4^{k-1}. For integer-valued h with range H the same argument gives H >= 4^{k-1}/(12k).
- Hence 28 per digit is optimal for "binary base 7 + quadratic check".
(b) Any check needs at least about 2^k values. Take S = {s} and p = q (so s is the complement of p on I). The function g(t) = h(1,t) - h(0,t) must then satisfy g(t) ≠ g(t') for all t ≠ t' in {0,1}^{k-1}, so the check takes at least 2^{k-2} values. This caps "binary base 7 + any check on the full cube" at exponent log 2/log 14 = 0.2627.
(c) Carries do not work. Experiments with a smaller base L in the x-part and check weights K^i:
- L = 4 with K in {2,3,4}: no prime P < 20 K^k works for k = 4, 5 (explore_bases.txt).
- L = 6, K = 4: works for k <= 5, but for k = 6 no prime in [4^6/2, 12*4^6) works (explore_carry.py).
(d) Algebraic observation (heuristic barrier). Take any commutative algebraic group G of dimension 3 and a curve γ: C -> G. The map Φ(x,y,z) = γ(x)+2γ(y)+3γ(z) from C^3 to G is never generically injective modulo the forced swaps, even allowing inseparability. Reason: Φ(a,a,b) = Φ(b,b,a), and generic points of the divisor {x=y} are isolated in their fibres. If K(C^3)/K(G) were purely inseparable, Zariski's Main Theorem would make Φ injective near those points, which is a contradiction. So the separable degree is at least 2, and Bose–Chowla-type sets of size q in groups of order q^3 have about q^3 collisions unless the cover is exceptional. Collision counts confirm this for all degree-4 moduli on P^1 (genjac.py: Θ(p^3) collisions).

COMPUTATION (all scripts are in this folder):
- construct28.py builds A_k and checks k = 1..8 exhaustively. For k = 8, |A| = 256 and max A ≈ 3.8·10^11. The check: the number of distinct values of x+2y+3z over A^3 equals |A|^3 - C(|A|,2), which is equivalent to having only trivial solutions.
- verify28.py checks the same for k = 1..8. For k <= 5 it also enumerates every pair of triples with equal sums and tests the brief's literal per-value definition: no nontrivial solution. It also checks |A| = 2^k and A ⊆ [1, 2*28^k]. Output is in verify28_output.txt.
- sanity28.py:
  - Without the check coordinate, the base-7 binary set has nontrivial (mixed) solutions, e.g. 0+0+3·8 = 1+2·1+3·7.
  - The identity sum_j w_j v^2 = 2(σ-σ')(Π+2Q-3Σ) and the nonvanishing claims hold on 20000 random mixed configurations.
- seeds.py / seeds.txt: least moduli L_m (good m-sets mod L) and K_m ((1,2,-3)-free m-sets mod K) for m <= 4.
- tseeds.py / tseeds_m{2,3,4,5}_w*.txt: search for Theorem 3 digit sets T. Best: m=3 0.1977, m=4 0.20801 (squares only), m=5 0.1763.
- verify_t3.py / verify_t3_output.txt: builds the Theorem 3 sets for T = {0,1} (k <= 5), {0,1,11} (k <= 3), {0,20,21,41} (k <= 2) and {0,2,17,37,39} (k <= 2). Each passes the distinct-count check and the literal per-value check: no nontrivial solution.
- explore_bases.py / explore_bases.txt and explore_carry.py: experiments with smaller x-part bases (carries); negative.
- genjac.py: collision counts for generalized-Jacobian (Bose–Chowla-type) sets; all Θ(p^3).

STILL MISSING:
- Zhao's question itself (exponent 1/3 - o(1)) remains open.
- Within this method, beating log 2/log 28 needs one of two things. Option 1: a digit set T and a direct analysis of the rank-4 quadric q when digit solutions are not shifts (no factorization is available then). Option 2: a check that is not quadratic and uses about 2^{k+o(k)} values instead of 4^k. That would be a "Behrend-type" check: every directional difference t -> h(α,t) - h(ᾱ,t) must be free of X+2Y = 3Z. The obstruction to a block-Behrend design is mixing inside a block.
- Getting past 1/4 would require dropping the digit-by-digit forcing of the base-7 part, which alone costs 7 per bit.
