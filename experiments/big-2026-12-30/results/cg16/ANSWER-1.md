VERDICT: partial. The degree-3 moment-curve family is now fully determined and proved. No T of size p^{1-o(1)}, or even p^{0.79}, was found, and no proof was found that none exists. There is no new lower bound above 0.2627.

RESULT (current aim: the degree-3 moment curve A = {sum_{i=1..3} (t^i mod p)(6p)^{i-1} : t in T}):

(M1) [proved, and checked exhaustively] Let p > 3 be prime and w = (1,2,3,-1,-2,-3). The nontrivial solutions t = (x,y,z,x',y',z') in F_p^6 of sum_j w_j t_j^i = 0 (i = 1,2,3) are exactly the affine images lambda·s + mu (lambda != 0) of the shapes
  s(a:b:c) = (x, y, 0, a, b, c),
where:
- (a:b:c) runs over the F_p-points of the plane quintic
  E: Q5(a,b,c) = 12a^4b + 3a^4c - 36a^3b^2 - 60a^3bc - 14a^3c^2 + 36a^2b^3 + 180a^2b^2c + 132a^2bc^2 + 27a^2c^3 - 12ab^4 + 132ab^3c + 372ab^2c^2 + 108abc^3 - 12b^4c + 104b^3c^2 + 108b^2c^3 = 0,
  with c != 0 and (a:b:c) != (0:0:1);
- e_k = e_k(a,b,b,c,c,c) (elementary symmetric functions of that multiset);
- y = (e1e2 - 9e3)/(2(e1^2 - 3e2)), or y = e1/3 when e1^2 = 3e2;
- x = e1 - 2y.
E is geometrically irreducible of geometric genus 1, so the shapes form an elliptic curve. The number of ordered nontrivial solutions is exactly p(p-1)(#E(F_p) - 4), which is about p^3.

(M2) [proved] On the shape family, the only linear relation sum_j c_j t_j = 0 with sum_j c_j = 0 is c ∝ w. So no 3-, 4- or 5-point sub-configuration of a shape satisfies a fixed linear relation, and no affine ratio (t_i - t_k)/(t_j - t_k) is constant along the family.
Consequence: the mechanism of the 1/4 bound does not work here. That mechanism takes T free of a fixed relation such as 2u+w = 3v that sits inside every shape. A fixed 3-term relation holds on only finitely many shapes, while there are about p shape classes. Direct check: S = {0,2,5,8,9,10,13} ⊂ [0,41/3] has no 2u+w = 3v with u != w, yet it contains the mod-41 solution (9,0,10 | 13,10,2).

(M3) [computation] Over Z, the only nondegenerate integer shape class of the degree-1..3 system found in [0,90)^6 is (0,9,4 | 10,1,6), the point (6:-3:2) of E. So E(Q) appears finite, but this is not proved. The obstruction is purely the ~p shapes over F_p.

(M4) [computation] Exact maximum |T| ⊆ F_p with no mod-p pattern:
- p = 11, 13, 17, 19, 23, 29, 31: 5, 6, 9, 8, 9, 11, 10 (greedy: 11, 11, 13 for p = 37, 41, 47). This grows roughly like p^{0.6-0.7}.
- With the exact-residue condition that actually governs A: 9, 11, 13, 14, 17, 21, 21. That condition keeps a roughly constant fraction 0.012-0.017 of the mod-p solutions (p up to 151), so it changes only constants.
- Intervals are no help: for every p in 29..499, the longest pattern-free interval has length at most 10 (9 at p = 43). From p = 67 on, it is always blocked by the integer shape (0,9,4|10,1,6).

(Side result) Theorem A below gives g(N) >= N^{log2/log14}·exp(-C·sqrt(log N)). This is the same construction and exponent as the unreviewed claim in 1337isnot1337/solved-conjectures #1715, so it is NOT new. It is a complete, independent, computer-checked proof of that claim and can be used to referee it.

KEY IDEA (degree 3): Newton's identities (valid for p > 3) turn the system into equality of e1, e2, e3 for the multisets {x,y,y,z,z,z} and {x',y',y',z',z',z'}. Translate z to 0. The primed side then fixes the cubic H(X) = X^3 - e1X^2 + e2X - e3, and the unprimed side requires H = (X-x)(X-y)^2. So a solution exists iff H has a repeated root, i.e. disc H = -c·Q5(a,b,c) = 0. The factor c = 0 is the identity component. Q5 is a quintic with an A5 point (the swap solution) and two conjugate cusps, hence genus 6-3-1-1 = 1. An irreducible curve of shapes on which only the defining linear relation holds cannot be killed by Behrend-type (convexity) sets, which only see fixed linear relations. That is why the route to 1/3 needs a genuinely new idea.

PROOF.

M1, Step 1 (Newton). For a multiset M of size 6 let P_i(M) = sum_{m in M} m^i. Newton: k·e_k = sum_{i=1}^{k} (-1)^{i-1} e_{k-i} P_i. For k <= 3 < p, k is invertible, so (P1,P2,P3) and (e1,e2,e3) determine each other. With M = {x,y,y,z,z,z}, P_i(M) = x^i + 2y^i + 3z^i. So t is a solution iff e_k(M) = e_k(M') for k = 1,2,3.

Step 2 (affine invariance). Since sum_j w_j = 0, sum_j w_j (lambda t_j + mu)^i = sum_{k=1}^{i} C(i,k) lambda^k mu^{i-k} sum_j w_j t_j^k. So solutions, and also trivial solutions, are preserved by t -> lambda t + mu. Translate so that z = 0, and write (a,b,c) = (x'-z, y'-z, z'-z).

Step 3. With z = 0, e_k(M) for k <= 3 equals e_k({x,y,y}), i.e. the coefficients of (X-x)(X-y)^2. So t is a solution iff H(X) := X^3 - e1(M')X^2 + e2(M')X - e3(M') equals (X-x)(X-y)^2.
- Hence (x,y) exists iff H has a repeated root.
- A repeated root of a cubic over F_p lies in F_p (it is a root of gcd(H,H')), and it determines (x,y) uniquely: if H = (X-x)(X-y)^2 then e1e2 - 9e3 = 2y(x-y)^2 and e1^2 - 3e2 = (x-y)^2. This gives the formula in RESULT, with y = x = e1/3 in the triple-root case.
- disc_X(H) = -c·Q5(a,b,c), an identity in Z[a,b,c] (mc3_family.py).

Step 4.
- If c = 0, then e_k(M') = e_k({a,b,b}), so H = (X-a)(X-b)^2, (x,y) = (a,b), and the solution is the identity (trivial).
- If c != 0 and Q5 = 0, the solution has z != z', so it is not the identity. It is the swap (x = y = z', z = x' = y') iff a = b = 0, i.e. (a:b:c) = (0:0:1).
- Conversely, a nontrivial solution has c != 0 (otherwise it is the identity), so Q5(a,b,c) = 0.
- Affine maps act freely on solutions with z != z'.
So t ↦ (x'-z : y'-z : z'-z) is a bijection from nontrivial solutions modulo Aff(F_p) onto E°(F_p) = {Q5 = 0, c != 0} \ {(0:0:1)}. Since Q5(a,b,0) = 12ab(a-b)^3, E meets c = 0 in exactly (1:0:0), (0:1:0), (1:1:0) (using p > 3). Therefore #E°(F_p) = #E(F_p) - 4, and the ordered count is p(p-1)(#E(F_p) - 4). ∎

M1, genus.
(i) Q5 is irreducible over Q (sympy).
(ii) Its singular points, from solving Q5 = ∂Q5 = 0 in all three affine charts (mc3_curve.py), are (0:0:1) and a pair conjugate over Q(sqrt10): c = 1, a = 5/9 ∓ 4sqrt10/9, b = 14/9 ± 5sqrt10/9.
(iii) The point (0:0:1) is an A5 singularity, with delta = 3. In the chart c = 1, put a = -2b + 6b^2 + w. The part of lowest weight (weights w:3, b:1) is 27w^2 + 1188wb^3 + 13176b^6, whose discriminant is -11664 = -108^2 != 0 (mc3_genus.py). In (s,b) = (a+2b, b) the lowest-order homogeneous part is 27s^2, so the multiplicity is 2.
(iv) The conjugate points are ordinary cusps A2, with delta = 1 each: the tangent cone is a double line and the cubic term is nonzero on it (mc3_relations.py).
(v) Geometric irreducibility. If Q5 split over Q-bar, Galois would permute the components transitively, so they would all have the same degree, which must divide 5. That means five conjugate lines. Five lines either meet in a single point of multiplicity 5, or have at least 4 singular points. Q5 has 3 singular points, all of multiplicity 2. So Q5 is geometrically irreducible.
(vi) Hence g = (5-1)(5-2)/2 - 3 - 1 - 1 = 1.
(vii) Consistency check: over 74 primes 11 <= p <= 397, |#E(F_p) - (p+1)| <= 1.88 sqrt(p), within the Weil bound 2sqrt(p) + 1 for this model. Genus 0 would give deviations <= 1 at good primes, and we observe deviations up to 35. ∎

M2. Normalize z = 0, z' = 1 (chart c = 1). A relation c1x + c2y + c4a + c5b + c6 = 0 holding on E is equivalent, after clearing the denominator of y, to
  N(a,b) := (c2 - 2c1)(e1e2 - 9e3) + 2(e1^2 - 3e2)(c1e1 + c4a + c5b + c6) ≡ 0 on Q5(a,b,1) = 0.
deg N <= 3 < 5 and Q5 is irreducible, so this holds iff N = 0 identically. Solving the linear system on the coefficients (mc3_relations.py) gives the 1-dimensional solution space (c1,c2,c4,c5,c6) ∝ (-1,-2,1,2,3), i.e. c ∝ w. This argument works over any field of characteristic 0.
Over F_p, an independent exact check for p = 23, 29, 31, 37: the matrix of all nontrivial solution vectors together with the all-ones vector has rank 5 over F_p, and no 3-ratio is constant (mc3_linrel.py).
The consequence stated in RESULT follows: a fixed 3-term relation (t_i - t_k) = r(t_j - t_k) is a level set of a nonconstant rational function on E, so it holds on at most deg r_{ijk} shapes. ∎

Remark (why 3 coordinates always give a curve of shapes). Take any polynomial encoding f: A^1 -> A^3. Every component of {sum_j w_j f(t_j) = 0} ⊂ A^6 has dimension >= 3, and the algebraic symmetries of A^1 form at most Aff(1), which has dimension 2. So over the algebraic closure, either there are no nontrivial solutions at all (a "perfect" encoding), or there is at least a 1-parameter family of shapes. Finite shape families, the setting where Behrend works, need at least 4 coordinates, as in the 1/4 bound with N ~ p^4. Hence any 1/3 construction of this type must avoid a positive-dimensional family of shapes by a non-convexity mechanism.

Remark (accounting for combinations, heuristic). A random T always gives exponent 1/5 in any encoding: the expected number of solutions in T is |T|^6/N, and it must be below |T|. Beating 0.2627 with the degree-3 moment curve needs a T ⊆ [0,p) with |T| >= p^{3·0.2627} = p^{0.788} avoiding exact-residue E-patterns. The alternatives do not reach this:
- Weaker digit forcing (cost F^m for 2^m elements) plus quadratic and cubic checks costs (4F)^m, so it would need F < 3.5, even ignoring that F < 7 no longer forces sum_j w_j t_j = 0.
- Base-7 forcing on a fraction κ of the bits leaves the random-model exponent at (3 + 2.678κ)/(15 + 14.04κ) <= 1/5.
- Block forcing maps cheaper than "binary in base 7" do not exist for the small blocks searched exhaustively (see Theorem A remarks).

---------------------------------------------------------------
SIDE RESULT (Theorem A: an independent proof of the exponent log2/log14 = 0.262649, the same as the unreviewed claim #1715; not new).

Statement. Let k >= 1 and let P be a prime with 3(2^k - 1) < P <= 6·2^k. Let V ⊆ {0,...,2^k - 1} contain no solution of X + 2Y = 3Z other than X = Y = Z. For n = sum_i n_i 2^i (binary digits) put τ(n) = sum_i n_i 7^i and a(n) = 1 + τ(n) + 7^k·(n^2 mod P). Then A = {a(n) : n in V} ⊆ {1,...,6·14^k}, |A| = |V|, and A has no nontrivial solution of x+2y+3z = x'+2y'+3z' (per-value definition of trivial). Behrend-type sets give |V| >= 2^{k - O(sqrt k)}, hence g(N) >= N^{log2/log14}·exp(-C·sqrt(log N)).

PROOF (Theorem A).

Notation. w = (w_1,...,w_6) = (1,2,3,-1,-2,-3). A solution is a 6-tuple (a_1,...,a_6) in A^6 with sum_j w_j a_j = 0. It is trivial iff (a_1,a_2,a_3) = (a_4,a_5,a_6), or a_1 = a_2 = a_6 and a_3 = a_4 = a_5.

Lemma 1 (lowest nonzero digit). Let K >= 2 and let f_0,...,f_{m-1} be integers, not all 0, such that K does not divide f_i whenever f_i ≠ 0. Then sum_i f_i K^i ≠ 0.
Proof. Let i0 be the least index with f_{i0} ≠ 0. Then sum_i f_i K^i ≡ f_{i0} K^{i0} (mod K^{i0+1}), and this is not 0 mod K^{i0+1}. ∎

Lemma 2 (one binary digit). For b in {0,1}^6, sum_j w_j b_j = 0 iff (b_1,b_2,b_3) = (b_4,b_5,b_6), or b = (1,1,0,0,0,1), or b = (0,0,1,1,1,0).
Proof. On 000,100,010,110,001,101,011,111 the map (b_1,b_2,b_3) -> b_1+2b_2+3b_3 takes the values 0,1,2,3,3,4,5,6. The only coincidence is 110 / 001. ∎

Lemma 3 (Behrend-type set). Let D, d >= 1 and r >= 0. The set V(D,d,r) = { sum_{t<d} u_t (3D)^t : u in {0,...,D-1}^d, sum_t u_t^2 = r } lies in [0,(3D)^d) and has no solution of X + 2Y = 3Z except X = Y = Z. For some r, |V(D,d,r)| >= D^d/(d(D-1)^2+1).
Proof.
- Digits do not carry: every digit of X + 2Y is u_t + 2u'_t <= 3D - 3, and every digit of 3Z is 3u''_t <= 3D - 3, both below 3D. So u_t + 2u'_t = 3u''_t for every t.
- Strict convexity: ((a+2b)/3)^2 <= (a^2+2b^2)/3, with equality iff a = b. Summing over t gives r <= (r + 2r)/3 = r, so equality holds in every coordinate. Hence u = u' = u'', i.e. X = Y = Z.
- Size: pigeonhole over the d(D-1)^2 + 1 possible values of r. ∎

Theorem A proof.
Size and range. 0 <= τ(n) < 7^k, so a(n) - 1 ≡ τ(n) (mod 7^k) determines n. Also a(n) < 7^k P <= 6·14^k.

Step 1. Let n_1,...,n_6 in V with sum_j w_j a(n_j) = 0. Then 0 = X + 7^k R, where X = sum_j w_j τ(n_j) and R = sum_j w_j (n_j^2 mod P). |X| < 7^k, so X = 0 and R = 0. The base-7 digits of X are e_i = sum_j w_j c^j_i in [-6,6], none of them divisible by 7 unless 0, so Lemma 1 (K = 7) gives e_i = 0 for every i.

Step 2. By Lemma 2 each digit i is one of:
- swap (S): the column is (1,1,0,0,0,1) or (0,0,1,1,1,0);
- constant (B): all six bits equal;
- proper identity (I): (c^1_i,c^2_i,c^3_i) = (c^4_i,c^5_i,c^6_i), not all equal.

Step 3. If S = ∅, then (n_1,n_2,n_3) = (n_4,n_5,n_6). If I = ∅, then n_1 = n_2 = n_6 and n_3 = n_4 = n_5. Both are trivial.

Step 4 (S, I both nonempty). Define, over the digits of each type:
  σ = sum_S α_i 2^i (α_i = c^1_i),   σ' = sum_S (1-α_i) 2^i,   β = sum_B b_i 2^i,
  Π, Q, Σ = sum_I p_i 2^i, sum_I q_i 2^i, sum_I s_i 2^i, where (p_i,q_i,s_i) = (c^1_i,c^2_i,c^3_i).
Then n_1 = σ+β+Π, n_2 = σ+β+Q, n_3 = σ'+β+Σ, n_4 = σ'+β+Π, n_5 = σ'+β+Q, n_6 = σ+β+Σ, and
  sum_j w_j n_j^2 = 2δY, with δ = σ - σ' and Y = Π + 2Q - 3Σ = n_1 + 2n_2 - 3n_6.
- δ ≠ 0 by Lemma 1 (K = 2), and |δ| < P.
- |Y| <= 3(2^k - 1) < P.
- R = 0 gives P | 2δY, hence Y = 0.
So n_1 + 2n_2 = 3n_6, and by the hypothesis on V, n_1 = n_2 = n_6. Then (p_i,q_i,s_i) is constant on I, contradicting I ≠ ∅. ∎

Corollary. Take d = ceil(sqrt k) and D = floor(2^{k/d}/3) in Lemma 3. Then |V| >= 2^{k - c·sqrt k}, and g(6·14^k) >= 2^{k - c·sqrt k}. Monotonicity of g gives g(N) >= N^{log2/log14}·exp(-C·sqrt(log N)). ∎

Remarks on cheaper forcing (exhaustive searches).
- Framework: a block forcing datum (U, ξ, R) replaces "binary in base 7". It beats log2/log14 iff R < |U|^{log_2 7}.
- U = [0,n), searched mod R:
  - n = 3: minimum R = 37 > 21.8.
  - n = 4: minimum R = 49 = 4^{log_2 7}, a tie; this is the binary tensor.
  - n = 5: none with R <= 91.
- U = [0,n), integer version: n = 8 has no datum with M <= 56 (the binary tensor has M = 57).
- Subsets U ⊂ [0,W): none for m = 4 (W <= 12) or m = 5 (W <= 10).
- Files: blocksearch*.py, bs8_output.txt, subset_search2_output.txt.

COMPUTATION (all scripts and outputs in this folder; Python on Windows, fixed seeds):
- mc3_family.py -> mc3_family_output.txt: disc_X H = -c·Q5.
- mc3_special.py -> mc3_special_output.txt: for p = 11, 13, 17, 19, 23, 29, every nontrivial solution has c != 0 and Q5 ≡ 0 (0 violations), and #ordered solutions = p(p-1)(#E(F_p) - 4) exactly. The same identity also holds for p = 31, 37, 41, 47 (mc3_maxT_output.txt counts).
- mc3_curve.py, mc3_genus.py -> mc3_genus_output.txt, mc3_relations.py -> mc3_relations_output.txt, mc3_irred.py -> mc3_irred_output.txt: singular points, A5 and A2 types, the relation space ∝ w, and irreducibility over Q(sqrt d) for d = -3, 10, -1, 2, 5.
- mc3_points.py -> mc3_points_output.txt: #E(F_p) for 74 primes up to 397, with max deviation 1.88 sqrt(p).
- mc3_ratios.py -> mc3_ratios_output.txt: 160 complex points; no constant ratio; rank 5.
- mc3_linrel.py -> mc3_linrel_output.txt: exact rank over F_p, p = 23..37.
- mc3_maxT.py -> mc3_maxT_output.txt and mc3_maxT_exact.py -> mc3_maxT_exact_output.txt: exact branch and bound and greedy maxima (M4).
- mc3_exact_fraction.py -> mc3_exact_fraction_output.txt: exact-residue fraction 0.012-0.017 for p <= 151.
- mc3_interval.py -> mc3_interval_output.txt: intervals blocked at length 10.
- mc3_integer.py -> mc3_integer_output.txt: integer shapes in [0,90)^6.
- mc3_behrend_check.py -> mc3_behrend_check_output.txt: a 2u+w=3v-free set containing a mod-41 pattern.
- Theorem A: common14.py, verify14.py -> verify14_output.txt (k = 1..13; |A| up to 259; 0 nontrivial solutions; the full-cube negative control fails as it should), anatomy14.py -> anatomy14_output.txt (identity sum_j w_j n^2 = 2δY confirmed).

STILL MISSING:
- The main question for this route: is there T ⊆ F_p (or [0,p)) with |T| >= p^{0.788} (to beat 0.2627) or p^{1-o(1)} (for 1/3) that contains no affine copy of any shape s(e), e in E(F_p)? Equivalently, is there a set that is "Behrend-like for an elliptic curve of 6-point shapes"? Nothing better than random deletion (p^{3/5}) is known to me.
- The converse: every T with |T| >= p^{1-c} contains a shape. That would close the route, but Fourier positivity only gives |T|^6/p^3, below the |T|^3 trivial solutions, so a genuinely new counting argument (nonlinear, over E) would be needed. GAP: neither direction is proved.
- Whether E(Q) is finite (rank 0) is not proved; only the box search was done.
- Encodings other than the moment curve with 3 coordinates always carry a family of shapes of dimension >= 1 (Remark). A "perfect" encoding, with no nontrivial solutions, would give g(N) >> N^{1/3} directly, and none is known.
