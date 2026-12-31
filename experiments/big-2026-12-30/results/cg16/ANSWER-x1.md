VERDICT: unsure

RESULT: No exponent above the current bar (log 2/log 14 = 0.2627, from the base-14 two-digit scheme) and no improved
upper bound. What I proved is barriers, for my lens (other varieties and encodings) and for the base-14 scheme:

(B1) No birational encodings. Let G be a 3-dimensional commutative algebraic group over a field k of characteristic 0
     or p > 3, and γ: X -> G a nondegenerate curve encoding: γ(X) lies in no coset of a proper subgroup. Let
     Φ(x,y,z) = γ(x) + 2γ(y) + 3γ(z), assumed dominant. Then the swap pairs ((a,a,b),(b,b,a)) lie in an irreducible
     component W of the collision variety V = X^3 ×_G X^3 with dim W = 3 and W ≠ Id, and W dominates G. In
     particular deg Φ >= 2. So there is no "almost bijective" encoding, and W is a generic-fibre component (an orbital
     of the monodromy of Φ).

(B2) Two-branch lemma and twist criterion. Let ω = γ^*(invariant 1-forms), a vector of 3 functions of the local
     parameter t, and set
         α(a,b) = det(ω(a), ω(b), ω'(a)),   β(a,b) = det(ω(a), ω(b), ω'(b)).
     Near a generic swap point, V is exactly two smooth 3-dimensional branches crossing along the swap surface. In
     normal coordinates their slopes satisfy (δ_2/ε_5)^2 = β/α.
     Consequence (k = F_q, q = p^e, or a number field reduced mod p):
     - Suppose β/α is not of the form c·h(a,b)^2 with c ∈ k^* a NON-square and h ∈ k(a,b). Then every component
       through the swap surface is Frobenius-stable, hence defined over k and geometrically irreducible.
     - So the number of nontrivial collisions in G(F_q) is >= q^3 - O(q^{5/2}), with the O(·) depending only on the
       degrees.
     - Hence an encoding with N ~ q^3 can beat 1/4 only if it is "exceptional": β/α = c·h^2 with c a non-square, and
       the two branches lie in different, Frobenius-conjugate components.
     For the generalized Jacobians of P^1 of dimension 3 (modulus m of degree 4, any Galois structure;
     ω = (1,t,t^2)/m(t), where m(t) is the polynomial of the finite part of m, with ∞ placed in m when m has a
     rational point), one gets β/α = -m(a)/m(b). So the criterion PROVES ≫ q^3 collisions for the moduli
     3P+Q, 2P+Q+R and P+Q+R+S in every Galois form. These include the Bose–Chowla tori F_{q^3}^* and
     F_{q^4}^*/F_q^*, the split tori, and G_a×G_m-type groups. Only m = 4P or 2P+2Q (c = -1) could twist, and only
     for q ≡ 3 (mod 4). The computations show that these do not twist either: the count is ~q^3 also for
     q ≡ 3 (mod 4). For the moment curve m = 4∞ this is proved by the parallel attempt (the shape curve E is
     geometrically irreducible of genus 1; its A5 point is our two-branch point, with branches conjugate over Q(i)).

(B3) No Behrend-type killing for ANY 3-dimensional curve encoding. Let W be a component through the swap surface
     that satisfies one of the following:
     - it contains both swap branches (automatic when β/α is not a square in \bar k(a,b), and true for the moment
       curve);
     - it contains one branch, with slope κ not of the form C·r'(b)/r'(a) for a constant C.
     Let r be any fixed function with r' ≢ 0, for example r(t) = t. Then the space of relations sum_j c_j r(t_j) = 0 that hold identically on W is contained in
     span(L_1, L_2), where L_1 = r(t_1) + 2r(t_2) - 3r(t_6) and L_2 = 3r(t_3) - r(t_4) - 2r(t_5). It has dimension
     at most 1, and a nonzero relation has both coefficients nonzero.
     So no relation with 3, 4 or 5 terms holds on W. The only possible relation is a 6-term, 2-block one, which for
     r = t and a G_a-coordinate t is the defining equation itself. This extends the parallel attempt's M2 (moment
     curve, r = t) to all encodings and all reparametrizations r. The 1/4 mechanism (a Behrend set for a 3-term
     relation inside every residual solution) therefore never applies when N ~ p^3.

(B4) The check is the bottleneck of the base-14 scheme. Take any construction A = { 1 + τ(t) + 7^m f(t) : t ∈ T },
     with T ⊆ {0,1}^m, τ(t) = sum_i t_i 7^i (binary digits read in base 7), and f: T -> Z any "check" with values
     in an interval of length Q. If A has no nontrivial solution, then
         Q >= max_{J±} |S_{J±}| / 2 >= |T|(|T|-1) / (2·3^m),
     where S_{J±} is defined in the proof. Hence the exponent of any such construction is at most
     log 2 / log(28/3) ≈ 0.3101 < 1/3.
     If moreover some single bit j has |S_j| >= |T|/K (true for product-type Behrend sets, with K ≈ 2), then
     Q >= |T|/(2K), and the exponent is <= log 2/log 14 + O(log K / m).
     So base-7 binary forcing can never reach 1/3. To beat 0.2627 with it, T must have a nearly flat distribution
     of directed flip patterns. Linear codes and random subsets do not, by the computation in the proof.

How this goes beyond the listed material:
- Remark 2 of the brief and the parallel attempt's remark give only dimension counts and the moment-curve case.
- (B1)–(B3) are proofs that cover every curve encoding in every 3-dimensional commutative group. They also identify
  exactly which encodings could still work: exceptional ones with β/α = c·h^2, c a non-square.
- (B4) is a lower bound, valid for every check function, on the cost of the check in the base-14 architecture.

KEY IDEA: Around a swap point (a,a,b | b,b,a) the equation splits into a linear part, which fixes L_1 and L_2 to
second order, and one transversal quadratic equation α δ_2^2 = β ε_5^2. So the collision variety has two branches
whose slopes differ by the square root of β/α.
- If this square root is not a constant non-square times a rational function, then monodromy, or Frobenius, cannot
  separate the branches. The component through the swap is then unique and defined over the ground field, and
  Lang–Weil gives ~q^3 collisions.
- The second-order expansion along these branches also shows that a relation holding on W must be a combination of
  L_1 and L_2. Neither L_1 nor L_2 alone can hold unless the curve is planar.
- For the base-14 scheme, any two elements of T at the same directed flip pattern give a nontrivial solution unless
  the check separates them. Since there are only 3^m patterns, the check must take about |T|^2/3^m values.

PROOF.

Notation. w = (1,2,3,-1,-2,-3). V ⊆ X^6 is {sum_j w_j γ(t_j) = 0}. The swap surface Sw is the set of points
(a,a,b,b,b,a); Id is the set of points (u,u). G is a commutative algebraic group of dimension 3 over k, with
char k = 0 or > 3. γ: X -> G is a morphism from a smooth curve. "Nondegenerate" means that γ(X) - γ(X) generates G.
Then X^2 -> G, (a,b) -> γ(a) + γ(b), has 2-dimensional image (otherwise γ(X) would lie in a coset of a
1-dimensional subgroup).

(B1) Proof.
- V is cut out of the 6-dimensional X^6 locally by 3 equations, since G is smooth of dimension 3. So every
  component has dimension >= 3.
- Sw ⊆ V has dimension 2. So Sw lies in a component W with dim W >= 3, and W ≠ Id because Sw ⊄ Id.
- Let π: W -> G, (u,u') -> Φ(u), and Z = closure of π(W). Then Z contains π(Sw) = {3γ(a) + 3γ(b)}, which is
  2-dimensional. Suppose Z ≠ G. Then Z is the closure of π(Sw), irreducible of dimension 2.
- Since Φ is dominant, Φ^{-1}(Z) is a proper closed subset of X^3, so dim Φ^{-1}(Z) <= 2. Over a dense open
  Z_0 ⊆ Z, the fibres of Φ are therefore finite.
- The generic point of W maps to the generic point of Z, so it lies over Z_0. Hence dim W <= dim Z_0 + 0 = 2, a
  contradiction. So π is dominant, and dim W = 3 forces finite generic fibres.
- Over a generic s ∈ G, W therefore contains pairs (u,u') with u ≠ u' in Φ^{-1}(s). So deg Φ >= 2. ∎

(B2) Two-branch lemma.
- Setup. Work at a swap point with base (a,b), a ≠ b. Since G is commutative, the group difference
  γ(t) - γ(t_0) is given locally by an integral Ω(t) - Ω(t_0) with Ω' = ω (in char p, use the formal group
  logarithm to the needed order 3; p > 3 suffices).
- Coordinates. Move the base point to (t_6, t_3) =: (a', b'). Use the normal coordinates
  δ_1 = t_1 - a', δ_2 = t_2 - a', ε_4 = t_4 - b', ε_5 = t_5 - b'. Because w_1 + w_2 + w_6 = 0 = w_3 + w_4 + w_5,
  the equation becomes
      F := ω(a')λ + ω(b')μ + ½ω'(a')(6δ_2^2 - 4λδ_2 + λ^2) - ½ω'(b')(6ε_5^2 + 4με_5 + μ^2) + O(3) = 0,
  with λ = δ_1 + 2δ_2 = L_1 and μ = -ε_4 - 2ε_5.
- Generic nondegeneracy. Assume ω(a'), ω(b'), ω'(a') are independent and αβ ≠ 0.
- Elimination. The two components of F along the dual basis of ω(a'), ω(b') determine λ and μ as power series of
  order >= 2 in (δ_2, ε_5) (implicit function theorem / Hensel). Let ν = ω(a') × ω(b'). The remaining component
  is ν·F = 3(α δ_2^2 - β ε_5^2) + O(3).
- Conclusion. By the Morse lemma with parameters (or Hensel's lemma for a nondegenerate binary quadratic form,
  using char ≠ 2), the germ of V along Sw is exactly two smooth 3-dimensional branches
  δ_2 = ±κ ε_5 + O(ε_5^2), where κ^2 = β/α. ∎
- Numerical check (branch_check.py, branch_check_output.txt):
  - for the modulus 3∞+0 at (a,b) = (1,2), δ_2/ε_5 -> ±0.70711i = ±sqrt(-1/2) = ±sqrt(-a/b), with error O(ε);
  - for the moment curve, ±i.
  - The closed form β/α = -m(a)/m(b) for ω = (1,t,t^2)/m(t) is verified symbolically for six moduli. It also follows
    by hand: det(v(a), v(b), v'(a)) = -(a-b)^2 for v = (1,t,t^2), and the m' term of ω' is parallel to ω.

(B2) Consequence.
- Let η be the generic point of Sw. The completion of O_{V,η} has the tangent cone α δ^2 = β ε^2 over the residue
  field k(Sw) = k(a,b) (for X = A^1; in general the function field of X^2). If β/α is not a square in
  \bar k(a,b), the two geometric branches are conjugate over \bar k(a,b). Then the completion over \bar k(a,b) is
  a domain, so exactly one geometric component W of V passes through Sw.
- Frobenius (or Gal(\bar k/k)) fixes Sw and hence W. So W is defined over k and geometrically irreducible.
- If β/α = h^2 with h ∈ \bar k(a,b), then h^2 ∈ k(a,b) forces h = sqrt(c)·h_0 with c ∈ k^* and h_0 ∈ k(a,b).
  If c is a square, each branch is k-rational and its component is Frobenius-stable.
- In all these cases a geometrically irreducible k-component W ≠ Id of dimension 3 exists. Lang–Weil gives
  |W(F_q)| = q^3 + O(q^{5/2}). Since W ∩ (Id ∪ Sw) has dimension <= 2, this leaves q^3 - O(q^{5/2}) nontrivial
  collisions. The degrees are bounded (6 times the degree of the encoding), so the constants are uniform, also for
  families such as F_{q^3}^*. ∎
- Corollary (genus 0). The invariant differentials of J_m(P^1), deg m = 4, are (1,t,t^2)dt/m(t), so β/α =
  -m(a)/m(b). This is a square in \bar k(a,b) iff m = n^2, i.e. m = 4P or 2P+2Q, and then c = -1.

(B3) Proof.
- First order. Substitute t_1 = a' - 2κε + O(ε^2), t_2 = a' + κε + O(ε^2), t_6 = a', t_3 = b',
  t_4 = b' - 2ε + O(ε^2), t_5 = b' + ε + O(ε^2) into sum_j c_j r(t_j).
  - Order 0 gives r(a')(c_1+c_2+c_6) + r(b')(c_3+c_4+c_5) = 0 for all a', b', so both sums vanish.
  - Order ε gives κ r'(a')(c_2 - 2c_1) + r'(b')(c_5 - 2c_4) = 0.
  - If both branches (κ and -κ) are in W, then c_2 = 2c_1 and c_5 = 2c_4. With one branch, the same follows
    unless κ = C·r'(b')/r'(a').
  So the relation is c_1 L_1 + c_4 L_2.
- Second order, case c_4 = 0. Suppose L_1 ≡ 0 on W, i.e. r(t_1) + 2r(t_2) - 3r(t_6) = 0. Its expansion gives
  λ = -3ρ(a')δ_2^2 + O(3), where ρ = r''/r'. Put this into F and apply a covector ν' that kills ω(b') and ω'(b').
  This gives 3δ_2^2 ν'·(ω'(a') - ρ(a')ω(a')) = O(3). On W, δ_2 ≍ ε_5, so
  det(ω(b'), ω'(b'), ω'(a') - ρ(a')ω(a')) = 0 for all a', b'.
- Hence u(a') := ω'(a') - ρ(a')ω(a') lies in every osculating plane Π_b = span(ω(b), ω'(b)).
  - If all Π_b contain a common nonzero vector e, then projecting along e gives det(ω̄, ω̄') ≡ 0. So ω̄ has constant
    direction, and ω lies in a fixed plane.
  - Otherwise ∩_b Π_b = 0, so u ≡ 0, i.e. ω' = ρω, and again ω has constant direction.
  - Either way ω lies in a fixed 2-dimensional subspace of Lie G. So γ(X) lies in a coset of a 2-dimensional
    subgroup, contradicting nondegeneracy.
- The case c_1 = 0 is symmetric. So a nonzero relation has c_1c_4 ≠ 0, and the relation space has dimension <= 1
  (two independent relations would give L_1 ≡ 0). ∎
- The parallel attempt's exact computation for the moment curve (only c ∝ w holds) is the case r = t, consistent
  with (B3).

(B4) Proof.
- Step 1: the digit part forces swap mixtures. For n_1,...,n_6 ∈ T, write X = sum_j w_j τ(n_j) =
  sum_i e_i 7^i with e_i ∈ [-6,6]. Then |X| < 7^m. So sum_j w_j a(n_j) = 0 iff X = 0 and
  R := sum_j w_j f(n_j) = 0.
- By Lemma 2 of the parallel attempt (one binary digit), X = 0 iff every bit column is an identity column or a swap
  column (110|001) or (001|110).
- Conversely, take D = sum_{J+} 2^i - sum_{J-} 2^i for disjoint J+, J- not both empty. Let x', z ∈ T have 0 on
  J+ and 1 on J-, with x' + D, z + D ∈ T. Then (x'+D, x'+D, z | x', x', z+D) has X = 0. Its bit columns are
  identity columns off J+ ∪ J- and swap columns on J+ ∪ J-.
- Step 2: the check must separate. Let S_{J±} = { t ∈ T : t = 0 on J+, t = 1 on J-, t + D ∈ T } and
  g(t) = f(t+D) - f(t) ∈ (-Q, Q).
  - If g(x') = g(z) for some x' ≠ z in S_{J±}, then R = 3(g(x') - g(z)) = 0, so the 6-tuple above is a solution.
  - It is nontrivial: it is not the identity since D ≠ 0, and it is not the swap since z ≠ x'.
  - So g is injective on S_{J±}, and 2Q - 1 >= |S_{J±}|.
- Step 3: counting. Every ordered pair t ≠ t' in T determines exactly one pattern J± (J+ = {t_i = 0, t'_i = 1},
  J- = {t_i = 1, t'_i = 0}), with t ∈ S_{J±}. So sum_{J±} |S_{J±}| = |T|(|T|-1), over at most 3^m patterns.
  Hence max |S_{J±}| >= |T|(|T|-1)/3^m.
- Step 4: the exponent. Since f takes values in an interval of length Q, we get N >= max A - min A >= 7^m(Q-1).
  With |T| = 2^{Rm}, R <= 1, the exponent is at most
      R log 2 / (log(7/3) + 2R log 2) + o(1).
  This is increasing in R, so it is at most log 2/log(28/3) = 0.3101. The single-bit statement is Step 2 with
  J± = ({j}, ∅).
- Remark (why codes and random sets do not escape).
  - A random T of density 2^{-(1-R)m} has |S_{({j},∅)}| ≈ 2^{(2R-1)m}, giving exponent
    R log 2/(log 7 + (2R-1)log 2) <= log 2/log 14.
  - A linear code with relative distance δ has max |S| ≈ |T|2^{-δm}. That beats 0.2627 only if
    δ > 2.807(1-R), which is impossible by the Singleton bound δ <= 1 - R. ∎

COMPUTATION (all scripts and outputs in this folder; Python on Windows, each run under 10 minutes):
- m3_curve.py, m3_curve2.py: the shape curve of the degree-3 moment curve (normalized t_3 = 0, t_6 = 1) is the
  quintic found by the parallel attempt. It is irreducible over Q, Q(i), Q(sqrt 2), Q(sqrt 3), Q(sqrt 5),
  Q(sqrt -3), Q(sqrt -15), Q(sqrt 10) and Q(sqrt 15).
- dim3_types.py: exhaustive counts of nontrivial collisions for every genus-0 generalized Jacobian of dimension 3:
  - moduli 4∞, 3∞+0, 2∞+2·0, 2∞+0+1, ∞+0+1+λ (λ = 5, -1), 2∞+{θ,θ̄}, ∞+0+{θ,θ̄}, 2θ+2θ̄;
  - ∞+conjugate triple (Bose–Chowla in F_{p^3}), 4 conjugate points (F_{p^4}^*/F_p^*), and two conjugate pairs;
  - p up to 59 (23 for F_{p^4}). The count/p^3 tends to a constant, about 0.8–1.0, for every type. There is no
    dependence on p mod 4, including the square moduli 4∞, 2∞+2·0 and 2θ+2θ̄ at p ≡ 3 (mod 4). So no twisting.
- sweep.py (sweep_output.txt): projections (t,t^2,t^4), (t,t^3,t^4), (t^2,t^3,t^4), (t,t^3,t^5),
  (t^2, log t, log(t-1)), (t, t^2, log(t^2+1)), (log t, log(t^2+1), log(t^2+2)), the cross-ratio torus and the
  octahedral torus (t, (t-1)/(t+1), (t-i)/(t+i)) for both p mod 4. All are ~p^3 (relative to |T|^3).
- teich.py (teich_output.txt): encodings in the cyclic group Z/p^3, which give integer sets directly: the
  Teichmüller set μ_{p-1}, t + p t^2 + p^2 t^3, and a Witt-type map. All are random-like, ~p^3 collisions.
- branch_check.py (branch_check_output.txt): numerical verification of the two-branch lemma and of β/α = -m(a)/m(b).
- check_B4.py (check_B4_output.txt): brute-force test of (B4) on 300 random instances (m = 4, 5, random T,
  random checks f).
  - The identity sum_J |S_J| = |T|(|T|-1) and the bound max|S_J| >= |T|(|T|-1)/3^m hold in every instance.
  - In all 153 instances where some g_J was non-injective on S_J, A had a nontrivial solution, so there were 0
    violations.
- local_test.py (local_test_output.txt): the local twist criterion for polynomial encodings γ' = P, via
  β/α = -S(b,b,a)/S(a,a,b) with S = det(P(a),P(b),P(c))/Vandermonde.
  - Monomial encodings fail: S(a,a,b) is 2a+b, a(a+2b), a(a+b)^2, or a^2·b up to constants.
  - In 900 random integer encodings of degree 3 and 4, the only ones that pass are affine images of the moment
    curve. So exceptional polynomial encodings, if they exist, are rare.

STILL MISSING:
- An exceptional (Galois-twisted) 3-dimensional encoding. By (B2) it must have β/α = c·h^2 with c a non-square, and
  its two swap branches must lie in different, conjugate components. None exists among the genus-0 generalized
  Jacobians (proved for non-square moduli, computed for square ones). Higher-genus curves (genus 1 with deg m = 3,
  genus 2 with deg m = 2, genus 3 Jacobians) were not tested. Such an encoding with O(p^2) collisions would already
  give 4/15 ≈ 0.2667 > 0.2627 by random deletion, and 1/3 - o(1) if the residual families are linear 3-term.
- For the base-14 scheme: a T ⊆ {0,1}^m of size 2^{m(1-o(1))} whose directed flip patterns are nearly
  equidistributed, together with a check meeting the bound in (B4). That is the only way that architecture can pass
  0.2627; codes and random sets cannot.
- (B1)–(B3) are stated for curves (r = 1). The analogue for r-dimensional varieties with n < 4r, where the swap set
  has dimension 2r inside a component of dimension >= 6r - n, is expected but not proved.
- Zhao's question itself (1/3 - o(1)) and any upper bound below (12N)^{1/3}: open.
