VERDICT: partial

RESULT:
Theorem A (construction). Let p >= 7 be a prime such that
    S(v) = 12v^6 - 12v^5 - 160v^4 - 240v^3 - 180v^2 - 42v - 3
has no root mod p. This holds in particular whenever p ≡ 1 (mod 3) and 10 is not a cube mod p. Let
T ⊆ {0,1,...,floor((p-1)/3)} be any set with no solution of 2u + w = 3v with u ≠ w. Then
    A_{p,T} = { 1 + sum_{i=1..4} (t^i mod p)·(6p)^{i-1} : t in T } ⊆ [1, (6p)^4]
has |A_{p,T}| = |T| and no nontrivial solution of x+2y+3z = x'+2y'+3z' (brief's per-value definition of trivial).

Theorem B (new bound). g(N) >= N^{1/4} exp(-3 sqrt(log N)) for all N >= N_0. So g(N) >= N^{1/4 - o(1)}.

Comparison with the frontier: the best known exponent was log 2/log 28 = 0.2080 (the previous refereed digit
construction; greedy gives 1/5). Theorem B raises it to 1/4 - o(1). The brief calls 1/4 the threshold for
"substantial". The upper bound stays O(N^{1/3}), and Zhao's question (exponent 1/3 - o(1)) stays open.
Group version: the additive group G = F_p^4 contains a set of size p^{1-o(1)} = |G|^{1/4-o(1)} with no nontrivial
solution.
Theorem B uses the Chebotarev density theorem only to find a good prime in every interval (X/2, X]. Theorem A
needs no such input: for every good p, g(1296 p^4) >= (p/3) exp(-4 sqrt(log p)) for p large.

KEY IDEA: Put the set on the moment curve t -> (t,t^2,t^3,t^4) in F_p^4. There the equation says that the two
weighted sextics (X-x)(X-y)^2(X-z)^3 and (X-x')(X-y')^2(X-z')^3 differ by a polynomial of degree <= 1. This is a
rigid condition, of Belyi/Davenport–Stothers type: up to affine maps t -> αt+β of F_p it has only finitely many
nontrivial solutions, and I compute them exactly by elimination. There is one rational configuration,
(x,y,z | x',y',z') = (0,9,4 | 10,1,6), and there are six conjugate ones, cut out by the irreducible sextic S. For
primes where S has no root, every nontrivial solution is an affine copy of (0,9,4,10,1,6). Every such copy
contains the three-term pattern 2u + w = 3v, and a Behrend sphere set T avoids that pattern while keeping p^{1-o(1)}
points. In dimension 4 the swap family (a,a,b) ~ (b,b,a) has exactly the expected dimension 2. That is why
dimension 4 works here, while dimension 3 is ruled out by barrier (d) of the brief.

PROOF.

Notation. w = (w_1,...,w_6) = (1,2,3,-1,-2,-3). A 6-tuple (t_1,...,t_6) is a solution if sum_j w_j t_j = 0. By the
brief's per-value definition it is trivial iff (t_1,t_2,t_3) = (t_4,t_5,t_6), or t_1 = t_2 = t_6 and
t_3 = t_4 = t_5. All primes p below satisfy p >= 7.

Lemma 0 (triviality as a measure). Let t_1,...,t_6 lie in a field F of characteristic 0 or p >= 7. For each value c,
put μ(c) = sum_{j : t_j = c} w_j, an integer with |μ(c)| <= 6. Then μ(c) = 0 in F for all c iff the tuple is
trivial.
Proof. Since |μ(c)| <= 6 < p, μ(c) = 0 in F iff μ(c) = 0 in Z. Now μ ≡ 0 means: for every value c, the total
weight of the left-hand variables equal to c equals that of the right-hand variables equal to c. The left
multiplicity pattern of (t_1,t_2,t_3) with weights 1,2,3 is:
- {1,2,3} at three distinct values if t_1,t_2,t_3 are distinct;
- {3,3} if t_1 = t_2 ≠ t_3;
- {4,2} if t_1 = t_3 ≠ t_2;
- {1,5} if t_2 = t_3 ≠ t_1;
- {6} if all are equal.
The same holds on the right. These five patterns are pairwise different, so both sides have the same shape. In the
shapes {1,2,3}, {4,2}, {1,5} and {6}, the weight at each value determines which variable sits there, so
(t_1,t_2,t_3) = (t_4,t_5,t_6). In the shape {3,3}, the sets {t_1,t_3} and {t_4,t_6} coincide (with t_2 = t_1 and
t_5 = t_4). That gives either the identity, or t_4 = t_3 and t_6 = t_1, which is the swap
t_1 = t_2 = t_6, t_3 = t_4 = t_5. The converse is clear. ∎

Lemma 1 (nontrivial solutions on the moment curve have six distinct points). Let t_j ∈ F_p with
sum_j w_j t_j^i = 0 for i = 1,2,3,4. If the tuple is nontrivial, then t_1,...,t_6 are pairwise distinct.
Proof. Let V be the set of distinct values, with μ as in Lemma 0. Then sum_{c in V} μ(c) c^i = sum_j w_j t_j^i = 0
for i = 0,...,4 (for i = 0 because sum_j w_j = 0). If |V| <= 5, the Vandermonde matrix (c^i), c ∈ V,
0 <= i < |V|, is invertible over F_p. Hence all μ(c) = 0, and the tuple is trivial by Lemma 0. ∎

Lemma 2 (polynomial form and affine invariance).
(a) If (t_j) is a solution of the system sum_j w_j t_j^i = 0 (i = 1..4), then so is (α t_j + β) for all α, β ∈ F_p.
    Indeed sum_j w_j (α t_j + β)^i = sum_k C(i,k) α^k β^{i-k} sum_j w_j t_j^k = 0, using k = 0 too.
(b) Put P_+(X) = (X-t_1)(X-t_2)^2(X-t_3)^3 and P_-(X) = (X-t_4)(X-t_5)^2(X-t_6)^3. If (t_j) solves the system, then
    P_+ - P_- has degree <= 1.
    Proof: the power sums of the roots of P_+, counted with multiplicity, are t_1^i + 2t_2^i + 3t_3^i, and
    similarly for P_-. So the first four power sums agree. Newton's identities k e_k = sum_{i=1}^k (-1)^{i-1}
    e_{k-i} p_i, with k = 1,...,4 invertible mod p, then show by induction that e_1,...,e_4 agree. These are the
    coefficients of X^5,...,X^2. ∎

Lemma 3 (all nontrivial solutions, good primes). Let p >= 7 be a prime with no root of S mod p. If (t_j) ∈ F_p^6 is
a nontrivial solution of sum_j w_j t_j^i = 0 (i = 1..4), then 2t_3 + t_4 = 3t_6 and t_3 ≠ t_4. In fact (t_j) is an
affine image of (0,9,4,10,1,6).
Proof.
- Normalize. By Lemma 1, t_3 ≠ t_6. Applying the affine map t -> (t - t_3)/(t_6 - t_3), which is allowed by
  Lemma 2(a), we may assume t_3 = 0 and t_6 = 1. The relation 2t_3 + t_4 - 3t_6 = 0 and the condition t_3 ≠ t_4 are
  preserved by affine maps, since 2+1-3 = 0. Write (t_1,t_2,t_4,t_5) = (x,y,u,v).
- Coefficient equations. Put a = u+2v, b = 2uv+v^2, c = uv^2, so that (X-u)(X-v)^2 = X^3 - aX^2 + bX - c. Then
  P_- = (X-1)^3 (X^3 - aX^2 + bX - c)
      = X^6 - (a+3)X^5 + (b+3a+3)X^4 - (c+3b+3a+1)X^3 + (3c+3b+a)X^2 - (3c+b)X + c,
  and P_+ = X^3 (X-x)(X-y)^2 has zero X^2-coefficient. By Lemma 2(b):
  (E2) 3c + 3b + a = 0, i.e. u(3v^2+6v+1) + v(3v+2) = 0;
  (EK) (X-x)(X-y)^2 = K(X) := X^3 - (a+3)X^2 + (b+3a+3)X - (c+3b+3a+1).
- Solve (E2) for u. Put D(v) = 3v^2+6v+1 and N(v) = -v(3v+2). If D(v) = 0, then (E2) gives v(3v+2) = 0. But v = 0
  gives D = 1, and v = -2/3 gives D = -5/3 ≠ 0 (p ≠ 3, 5). So D(v) ≠ 0 and u = N(v)/D(v).
- Eliminate. By (EK), K has a repeated root, so disc_X(K) = 0. Here disc_X(K) ∈ Z[u,v] has degree 4 in u. The
  following identity holds in Z[v]:
      D(v)^4 · disc_X(K)(N(v)/D(v), v) = 27 v^4 (2v+3) S(v)              (*)
  The left side is a polynomial of degree <= 12, the right side has degree 11. check_R.py checks (*) by exact
  expansion. check_R_independent.py checks it again by exact rational evaluation at 28 points, using the explicit
  formula for the discriminant of a cubic. Reduced mod p, (*) gives 27 v^4 (2v+3) S(v) = 0 in F_p. Since S has no
  root mod p, v = 0 or v = -3/2.
- Case v = 0. Then u = 0, K = (X-1)^3, and (EK) forces x = y = 1. The normalized tuple (1,1,0,0,0,1) has t_1 = t_2,
  which contradicts Lemma 1. (It is the swap.)
- Case v = -3/2. Then D = -5/4 and N = -15/4, so u = 3. Hence t_4 = 3 = 3t_6 - 2t_3, and t_3 = 0 ≠ 3 = t_4.
  Moreover a = 0, b = -27/4, c = 27/4, so K = X^3 - 3X^2 - (15/4)X + 25/2 = (X+2)(X-5/2)^2. Since -2 ≠ 5/2 (p ≠ 3),
  (EK) gives y = 5/2 and x = -2. The normalized tuple (-2, 5/2, 0, 3, -3/2, 1) is the image of (0,9,4,10,1,6)
  under t -> (t-4)/2. ∎
(The configuration (0,9,4 | 10,1,6) really is a solution, even over Z:
 0+2·9+3·4 = 10+2·1+3·6 = 30, and likewise 210, 1650, 13890 for squares, cubes and fourth powers. The fifth powers
 differ.)

Lemma 4 (an explicit family of good primes). If p >= 7, p ≡ 1 (mod 3) and 10^{(p-1)/3} ≢ 1 (mod p), then S has no
root mod p.
Proof. Let g(T) = T^3 - T^2 - 3T - 3 and
    R(v) = (1857 + 15205v + 22550v^2 + 16660v^3 + 1500v^4 - 1272v^5)/125.
Then g(v + R(v)) = S(v)·Q(v) for some Q ∈ Z[1/5][v]. good_criterion.py checks this exactly: the remainder is 0, and
Q has denominator 5^9. (R is the Galois-equivariant pairing of the six roots of S; v+R(v) generates the cubic
subfield.)
Suppose S(v_0) ≡ 0 (mod p). Since p ≠ 5, β_0 = v_0 + R(v_0) satisfies g(β_0) ≡ 0. Here β_0 ≢ 0 because g(0) = -3.
Put α_0 = 1 + 3/β_0. The identity (β+3)^3 - 10β^3 = -9 g(β) gives α_0^3 = ((β_0+3)/β_0)^3 ≡ 10. So 10 is a cube
mod p, and for p ≡ 1 (mod 3) that means 10^{(p-1)/3} ≡ 1. This is a contradiction. (g is the minimal polynomial of
(1 + 10^{1/3} + 10^{2/3})/3.) ∎

Lemma 5 (Behrend set for 2u + w = 3v). Let d >= 2, n >= 1 and B = 3d - 2. For R >= 0 let
T_R = { sum_{i<n} x_i B^i : x ∈ {0,...,d-1}^n, sum x_i^2 = R }. Then T_R ⊆ [0, B^n) has no solution of 2u + w = 3v
with u ≠ w, and some R has |T_R| >= d^n/(n(d-1)^2 + 1).
Proof. Let u, v, w have digit vectors X, Y, Z. The digits of 2u + w are 2x_i + z_i <= 3d-3 < B, and those of 3v are
3y_i <= 3d-3 < B. Uniqueness of base-B digits gives 2X + Z = 3Y. With |X|^2 = |Y|^2 = |Z|^2 = R this gives
9R = |2X+Z|^2 = 5R + 4<X,Z>, so <X,Z> = R. Then |X-Z|^2 = 0, so u = w. The last claim is pigeonhole over
R ∈ {0,...,n(d-1)^2}. ∎
Consequence. Given M large, take n = ceil(sqrt(log M)) and d = floor((M^{1/n}+2)/3). Then B^n <= M and
d >= M^{1/n}/6, so |T_R| >= d^{n-2}/n >= M·M^{-2/n}·6^{-n}/n >= M exp(-4 sqrt(log M)), using 2 + log 6 < 4.

Proof of Theorem A. Let L = 6p and a(t) = 1 + sum_{i=1}^4 ρ(t^i) L^{i-1}, where ρ(t^i) ∈ [0,p-1] is the residue of
t^i mod p.
- Injectivity and range. a(t) ≡ 1+t (mod L) with 1+t < L, so a is injective on T. Also
  1 <= a(t) <= 1 + (p-1)(L^4-1)/(L-1) < L^4, since (p-1)/(L-1) < 1/6.
- Lift. Suppose sum_j w_j a(t_j) = 0 with t_j ∈ T. The constant 1 cancels because sum_j w_j = 0, leaving
  sum_{i=1}^4 e_i L^{i-1} = 0 with e_i = sum_j w_j ρ(t_j^i) and |e_i| <= 6(p-1) < L. If some e_i ≠ 0, let i_0 be the
  least such index. The sum is ≡ e_{i_0} L^{i_0-1} ≢ 0 (mod L^{i_0}), which is a contradiction. So every e_i = 0,
  and hence sum_j w_j t_j^i ≡ 0 (mod p) for i = 1..4.
- Conclusion. By Lemma 3, either (t_j) is trivial, or 2t_3 + t_4 ≡ 3t_6 (mod p) with t_3 ≠ t_4. In the second case
  the integers t_j ∈ [0, (p-1)/3] satisfy |2t_3 + t_4 - 3t_6| <= p - 1, so 2t_3 + t_4 = 3t_6 in Z with t_3 ≠ t_4.
  T excludes this. So (t_j) is trivial (per value), and since a is injective, so is (a(t_j)). ∎

Proof of Theorem B. By Lemma 4, every prime p >= 7 with Frobenius a 3-cycle in Gal(Q(ζ_3, 10^{1/3})/Q) ≅ S_3 is
good. These are exactly the primes p ≡ 1 (mod 3) for which 10 is not a cube mod p. By the Chebotarev density
theorem they have density 1/3, so for X >= X_0 there is such a prime p ∈ (X/2, X].
Given N, let X = (N/1296)^{1/4} and pick such a p. Then (6p)^4 <= N. Take M = floor((p+2)/3) >= p/3 and T the
Behrend set from Lemma 5. By Theorem A and the monotonicity of g:
    g(N) >= g((6p)^4) >= (p/3) exp(-4 sqrt(log p)) >= (X/6) exp(-4 sqrt(log X)) >= N^{1/4} exp(-3 sqrt(log N))
for N large. ∎

Remarks.
1. Exact structure. The nontrivial solutions of the full moment-curve system are rational functions
   F = P_+/P_- of degree 6 with F - 1 = O(X^{-5}). These are Belyi maps with ramification (3,2,1) over 0 and over
   ∞, and (5,1) over 1. Up to affine maps there are 7 of them over Q-bar (computed by the saturated Gröbner basis
   in moment_gb.py):
   - one rational, (0,9,4,10,1,6);
   - six conjugate ones, given by the roots of S.
   Proved: S is irreducible, disc S = 2^12·3^4·5^16 is a square (only 2, 3, 5 ramify), and Q(v_0) contains
   Q(10^{1/3}) for every root v_0 (by Lemma 4's certificate). Only observed numerically: the Galois group of S
   behaves like S_4 acting on the 2-subsets of a 4-set (Frobenius fixed-point statistics 14:9:1 out of 24).
   The proof of Lemma 3 shows that over F_p there are at most p(p-1)(1 + #{roots of S mod p}) nontrivial ordered
   solutions. Equality is verified by brute force for all 7 <= p < 140. Good primes have density 7/12 numerically;
   Lemma 4 certifies a subfamily of density 1/3.
2. Why 1/4 is the limit of this kind of construction (heuristic barrier, not a theorem about all sets). Take the
   image of an r-dimensional variety in an n-dimensional group. Every component of the collision variety in X^6 has
   dimension >= 6r - n. The swap family has dimension 2r. If n < 4r, the swap family lies in a larger component W
   that is not contained in Id. W cannot be removed by avoiding linear patterns t_c = (1-λ)t_a + λt_b with
   λ ∉ {0,1}, because on the swap family the six points take only two values. If W is geometrically irreducible
   over F_p, it has about p^{dim W} points. So going beyond 1/4 this way needs W to be Galois-invisible, i.e. an
   exceptional cover. The previous attempt's barrier (d) is the case n = 3r = 3; our case n = 4r = 4 is the first
   one where the swap family has the expected dimension.

3. Why a rational orbit, and hence the Behrend loss, appears when c = a+b. Look for solutions symmetric
   under a reflection, (x',y',z') = (κ-x, κ-y, κ-z). In centred coordinates (u,v,w) = (x,y,z) - κ/2 the even power
   sums cancel automatically. The odd ones give the line u+2v+3w = 0 and the cubic u^3+2v^3+3w^3 = 0. On the line
   the cubic is -6(v+w)^2(v+4w).
   - The double root (1,1,-1) is the swap. The line is tangent to the cubic there, because the gradient of the cubic
     at (1,1,-1) is 3·(1,2,3).
   - So the residual root (5,-4,1) is rational. It gives (0,9,4 | 10,1,6).
   For every weight triple (a, b, a+b) the line is tangent to the cubic at (1,1,-1): the gradient of
   au^3 + bv^3 + (a+b)w^3 there is 3(a, b, a+b). So the residual intersection point is always rational. I checked
   that it gives a genuine nontrivial configuration only for (1,2,3). For other weights the residual intersection
   need not be rational. Example: for x+2y+4z = x'+2y'+4z', other_weights.py finds no nontrivial collision at all on the full
   moment curve for p = 11, 17, 29, 47, so those curves are perfect sets of size p in F_p^4. This side observation is
   not pursued.

COMPUTATION (all scripts and outputs are in this folder; Python on Windows, all runs under 10 minutes):
- moment_count.py, moment_find.py, moment_rr.py: first brute-force counts and normalized solutions. They found
  exactly p(p-1) nontrivial ordered solutions for p = 7..23.
- moment_gb.py (Gröbner basis, normalization t_1 = 0, t_2 = 1): t_3 satisfies (9t_3 - 4)·(sextic) = 0.
  moment_rat.py recovers the rational configuration (0,9,4,10,1,6) and P_+ - P_- = 16(9X-5)/19683.
- resultant_R.py, check_R.py (output check_R_output.txt) and check_R_independent.py: the elimination in Lemma 3.
  They check identity (*) exactly, by expansion and again by exact evaluation. They also check that disc_X(K) has
  degree 4 in u, that S is irreducible over Q, and that disc S = 2^12·3^4·5^16.
- Saved outputs: construct_quarter_output.txt, sanity_quarter_output.txt, sanity_fp_output.txt,
  good_criterion_output.txt and moment_gb_output.txt.
- verify_moment_counts.py (output verify_moment_counts.txt): an independent numpy count over all p^3 ordered
  triples. #nontrivial = p(p-1)(1 + #roots of S mod p) for every prime 7 <= p < 140, good or bad.
- verify_relation.py (output verify_relation.txt): enumerates every nontrivial solution for p <= 53. For good p, all
  of them have six distinct points, satisfy 2t_3 + t_4 = 3t_6, and lie in the affine orbit of (0,9,4,10,1,6). For
  bad p (37, 41, 53) there are extra solutions.
- good_primes.py (output good_primes.txt) and good_criterion.py:
  - Root-count distribution of S over the primes 7..20000: 0 roots for 1325 primes, 2 roots for 851, 6 roots for
    83. This is consistent with S_4 on 6 points (14/24, 9/24, 1/24).
  - The largest ratio between consecutive good primes is 1.57.
  - The certificate for Lemma 4 checks out exactly, and the criterion holds for all 758 such primes below 20000,
    with no violation.
- construct_quarter.py and verify_quarter_large.py (output verify_quarter_large.txt): build A_{p,T} for many good
  primes. Here T is either greedy (2u+w=3v)-free in [0, (p+2)/3) or a Behrend sphere set. Each set is checked
  exhaustively over integers: #distinct values of x+2y+3z = |A|^3 - C(|A|,2), which is equivalent to having only
  trivial solutions. For |A| <= 45 the script also enumerates every pair of equal-sum triples and tests the literal
  per-value definition, finding no nontrivial solution. Coverage:
  - all good p <= 109;
  - p = 1009, 1013, 1019, 2999, 3001, 5273, 5281, 5297, with |A| up to 115 and N up to 1.02·10^18.
- sanity_quarter.py and sanity_fp.py: each ingredient is needed.
  - In F_p^4, T = [0, p/3) or T = F_p has nontrivial solutions (all of F_p has exactly p(p-1)), while a
    (2u+w=3v)-free T has none.
  - For p = 10009 (good), the integers a(0), a(9), a(4), a(10), a(1), a(6) form a nontrivial integer solution, so
    the restriction on T is needed in the lift too.
  - T alone, without the moment coordinates, has many solutions.
- cubic_moment.py and explore_dim3.py: dimension-3 analogues (t^a, t^b, t^c) all have Θ(p^3) collisions, for both
  residue classes of p mod 4. This is consistent with barrier (d).
- other_weights.py (output other_weights_output.txt): number of nontrivial collision orbits, i.e. count/(p(p-1)), on
  the quartic moment curve for the weights (1,2,3), (1,2,4), (1,2,5), (2,3,4), for 11 <= p <= 47. For (1,2,3) the
  count is always >= 1 (the forced rational orbit). For the other weights it is 0 for some primes.

STILL MISSING:
- Zhao's question itself (exponent 1/3 - o(1)) remains open. By Remark 2, going past 1/4 with algebraic images
  needs a collision component through the swap family that is not defined over F_p, i.e. an exceptional
  (Galois-twisted) cover in dimension < 4r. I did not find one: all dimension-3 curves tried have Θ(p^3) collisions.
- Removing the exp(-O(sqrt(log N))) loss. Inside F_p this is impossible for this construction: dense sets contain
  affine copies of (0,9,4,10,1,6), by Szemerédi. The integer lift kills many F_p-solutions (see sanity_quarter.py),
  so a denser T might work there, but I have no proof.
- No upper bound better than counting (|A| <= (6N)^{1/3}(1+o(1))) was obtained.
- Theorem B uses the Chebotarev density theorem (for the S_3-field Q(ζ_3, 10^{1/3})) only to place good primes in
  every interval (X/2, X]. Theorem A holds for every good prime without it.
