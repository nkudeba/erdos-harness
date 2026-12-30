VERDICT: partial

## Lens: the three most natural approaches (probably all taken), and what I did instead
1. Make Yu's conditional disproof unconditional by sieve methods: replace the prime tuple with almost-primes (Chen, or Iwaniec P_2 values of quadratics), or with Baker–Harman primes whose p+1 or q^2+q+1 is smooth.
2. Erdős-style pigeonhole, as for multiplicities of Euler's phi: take many k with k and sigma(k) both smooth, then count the values.
3. Odd case: prove injectivity of k sigma(k) on odd squares with the top-prime/cyclotomic lemma plus computer certificates for more exponent classes (Osman-style).

What I did instead: I studied the algebraic geometry of the top node, namely the field of constants of the hypersurface {P = 0}. This asks which polynomials can be the top node of an exact collision family at all, and so which unconditional prime-value theorems could ever feed one. The result is target (d): a barrier that is strictly sharper than (B), (B') and T3 and covers a wider class of constructions. It also extends to exponential families such as the Mersenne star, which (B) and T3 do not cover.

## RESULT
I proved no settlement and no unconditional disproof. What I proved is the following, all unconditional. (Files: barrier.md, sanity.py, sanity2.py.)

Setting. A polynomial collision family has nodes g_1..g_m in Z[t_1..t_r], pairwise non-associate and irreducible, and exponent vectors a ≠ b. The identity (I) is prod g_i^{a_i} sigma_{a_i}(g_i) = prod g_i^{b_i} sigma_{b_i}(g_i) in Q[t], where sigma_e(X) = 1+X+...+X^e. Node P receives a nonlinear edge from node g if P | Phi_d(g) in Q[t] for some d ≥ 3. By T3, and by Lemma 0 below (a self-contained proof of the part of T3 used here), the top differing node receives a nonlinear edge. In the odd case, T3 says every differing node does.

**Theorem A (new; pure algebra).** Let P in Q[t] be irreducible, g in Q[t], d ≥ 3, and suppose P | Phi_d(g). Let pi be an absolutely irreducible factor of P and k its field of definition. Then:
- (A1) pi | g − zeta for a primitive d-th root of unity zeta, and Q(zeta) ⊆ k. Hence P = c·N_{k/Q}(pi), and P has [k:Q] ≥ phi(d) ≥ 2 absolutely irreducible factors. So P is never absolutely irreducible, and phi(d) | deg P.
- (A2) Anisotropy: P has no zero in F^r for any field F of characteristic 0 that contains no primitive d-th root of unity. In particular P has no rational or real zero. This generalises T3's "no real zero".
- (A3) The leading form of P is reducible over C, so its Birch rank is ≤ 2.
- (A4) If P is a product of degree-1 polynomials over Q̄, then P = p(L(t)), where L is a rational affine-linear form and p in Q[s] is irreducible of degree ≥ 2 with no real root. So P depends on only one rational linear form.

**Corollary A'.** The top node can never be any of the following. Statement (b) is new even against T3: x^2+y^2+1 has degree 2 and no real zero, but it is absolutely irreducible.
- (a) of degree not divisible by phi(d);
- (b) absolutely irreducible;
- (c) any polynomial with a rational or real zero: every homogeneous form, x^2+y^4, a^2+t^4, binary cubic forms, norm forms N_{K/Q}(linear form) without constant term, any polynomial that changes sign;
- (d) of Birch rank ≥ 3;
- (e) a norm N_{K/Q}(psi(z)) of a non-constant O_K-affine-linear form (K ≠ Q, z in O_K^r), or any product of non-parallel linear forms;
- (f) a quadratic other than c·N_{K/Q}(L(t) − theta) with K = Q(√−3) or Q(i). This sharpens the known odd-case fact (C), "quadratic factors are Q(√−3) norm forms": the form can only be N(L − theta) of one rational linear form, never N(L1 + omega L2) with L1, L2 independent.

These are exactly the shapes handled by the unconditional prime-value theorems I know of. To my knowledge (from memory, not checked against sources):
- Dirichlet / Green–Tao–Ziegler: linear forms;
- Kai's number-field version and Tao's Gaussian-prime constellations: norms of O_K-linear forms;
- Friedlander–Iwaniec: x^2+y^4;
- Heath-Brown–Li: a^2+p^4;
- Heath-Brown and Heath-Brown–Moroz: binary cubic forms;
- Maynard: incomplete norm forms;
- Fouvry–Iwaniec: x^2+p^2;
- Iwaniec: quadratics depending essentially on two variables;
- Destagnol–Sofos: polynomials of high Birch rank.

None of these can supply even the top node by itself, let alone the simultaneous system. This strictly extends barrier (B), which covered rational affine forms only.

**Theorem C (new; Bunyakovsky dichotomy).** Call a family productive if it has infinitely many points where all node values are distinct primes tending to infinity. In a productive family, at least one of the following holds:
- (C1) P = Phi_d(g)/c, which happens whenever g − zeta is absolutely irreducible;
- (C2) P = p(L(t));
- (C3) pi is a nonlinear absolutely irreducible proper factor of g − zeta. Then g − zeta is reducible over Q̄, which needs g composite or zeta a special value of g.

In cases (C1) and (C2), the family would give infinitely many prime values of a one-variable integer polynomial of degree ≥ 2. That is a case of Bunyakovsky's conjecture (for d = 4, essentially Landau's n^2+1 problem), and it is open for every such polynomial. Class (C3) is not empty: an explicit example is g = x − y·Phi_3(x) and P' = Phi_3(g)/Phi_3(x) = Phi_3(x)y^2 − (2x+1)y + 1.

**Theorem D/E (new; polynomial–exponential families).** Allow fixed primes q whose exponents are affine in parameters s, as in the Mersenne star. Then the top non-constant differing node either satisfies Theorems A and C in the variables (t, X), with X = q^s, or equals c·F(q^m) with F | q^c Y^gamma − 1. In the second case the family needs infinitely many primes in a fixed sequence F(q^m) (Mersenne: F = 2Y − 1). So every productive exact construction, polynomial or polynomial–exponential, needs one of three things:
- (alpha) infinitely many primes p(n) for a one-variable p of degree ≥ 2;
- (beta) infinitely many primes F(q^m);
- (gamma) a node in the exceptional class (C3).

## KEY IDEA
If P | Phi_d(g) = prod_zeta (g − zeta), then each absolutely irreducible factor pi of P divides one g − zeta. So the rational polynomial g is constantly equal to a primitive d-th root of unity on {pi = 0}. A Galois element that fixes pi but moves zeta would make pi divide the nonzero constant zeta − zeta^s. Hence Q(zeta) lies inside the field of definition of pi (A1). At any zero tau of P over a field F, g(tau) lies in F and equals a primitive d-th root of unity, which gives A2. For linear factors, hyperplanes on which g takes different roots of unity cannot meet, so they are parallel. Transitivity then makes all of them parallel, and a Galois-stable direction is rational (A4). If g − zeta is itself absolutely irreducible, pi must equal it, so P = Phi_d(g)/c: a one-variable cyclotomic prime problem (C1).

## PROOF

**Lemma 0** (the T3 conclusion used; known, included only for self-containment). Suppose that at t0 the node values are distinct primes > 2, and each node takes two distinct prime values, so nodes are primitive. Let P be the differing node with the largest value at t0. Then P | Phi_d(g) for some differing g and some d ≥ 3.

Proof. Compare the multiplicity of the prime element P of Q[t] on both sides of (I).
- Node P contributes a_P and b_P, because sigma_e(P) ≡ 1 mod P.
- Non-differing nodes contribute equally to both sides.
- Hence a_P − b_P = sum over differing j ≠ P of [v_P(sigma_{b_j}(g_j)) − v_P(sigma_{a_j}(g_j))], and this is nonzero.
- So P | sigma_e(g_j) = prod_{d | e+1, d>1} Phi_d(g_j) for some differing j, so P | Phi_d(g_j) for some d ≥ 2.
- Suppose d = 2. By Gauss's lemma (P primitive), P(t0) | g_j(t0) + 1. Since P(t0) > g_j(t0), this forces P(t0) = g_j(t0) + 1, two odd primes that differ by 1, which is impossible. ∎

**Theorem A.**

(A1) Over Q̄, Phi_d(g) = prod_zeta (g − zeta). Since pi is prime in Q̄[t], pi | g − zeta for some zeta; write g − zeta = pi·h. Normalise pi so that one coefficient is 1. Let H = {s in Gal(Q̄/Q) : pi^s = pi}; its fixed field is k = Q(coefficients of pi). For s in H, applying s gives pi | g − zeta^s. So pi divides zeta − zeta^s, which is a constant; since pi is non-constant, zeta^s = zeta. So Q(zeta) ⊆ k. The distinct conjugates of pi are the pi^s for s in Gal/H, and there are [k:Q] of them. P is irreducible over Q, hence squarefree over Q̄ with all factors conjugate, so P = c·prod pi^s = c·N_{k/Q}(pi). Then phi(d) = [Q(zeta):Q] divides [k:Q], and deg P = [k:Q]·deg pi.

(A2) Let tau in F^r with P(tau) = 0, with Q̄ embedded in an algebraic closure of F. Then pi^s(tau) = 0 for some s. From g − zeta^s = pi^s·h^s we get g(tau) = zeta^s. But g(tau) lies in F, so F contains the primitive d-th root of unity zeta^s, a contradiction. For F = R: P has no real zero, so P has constant sign on the connected space R^r.

(A3) The leading form of P is the product of the [k:Q] ≥ 2 leading forms of the conjugates of pi. For a product F1·F2 of non-constant forms, the gradient F2∇F1 + F1∇F2 vanishes on V(F1) ∩ V(F2), which is non-empty because it contains 0 and has dimension ≥ r − 2. So the Birch rank is ≤ 2.

(A4) Here every conjugate of pi has degree 1. Let H_s = V(pi^s); by the computation in (A2), g = zeta^s on H_s.
- If zeta^s ≠ zeta^u, then H_s and H_u are disjoint, hence parallel.
- If zeta^s = zeta^u, pick w with zeta^w ≠ zeta^s. Then H_s ∥ H_w ∥ H_u.
- So all H_s are parallel, and the linear part v of pi satisfies v^s = lambda_s·v for every s.
- Pick i with v_i ≠ 0 and set w = v/v_i. Then w^s = w for all s, so w is in Q^r.
- Hence P = c·prod_s (w·t − theta_s) = p(L(t)) with L = w·t. Restricting to the rational line t = s·e_i/w_i shows p is in Q[s]. p is irreducible because P is.
- deg p = [k:Q] ≥ 2, and a real root of p would give a real zero of P, contradicting (A2). ∎

**Corollary A'.**
- (a)–(d) follow from A1–A3. A homogeneous form vanishes at 0, and a polynomial that changes sign has a real zero.
- (e) Use an integral basis w_1 = 1, w_2, ... of O_K and write z_i = sum_j x_ij w_j. If psi^s and psi had proportional linear parts, then a_i^s w_j^s = lambda·a_i·w_j for all i, j. Taking j = 1 gives lambda = a_i^s/a_i, and then w_j^s = w_j for all j, so s is trivial on K. Hence the conjugates of psi are pairwise non-parallel, which A4 forbids.
- (f) [k:Q]·deg pi = 2 with [k:Q] ≥ 2 forces deg pi = 1 and k = Q(zeta_d) with phi(d) = 2. Then apply A4. ∎

**Theorem C.** By pigeonhole, fix P, g and d that work at infinitely many points of a productive family.
- (C1) Both pi and g − zeta are absolutely irreducible, so pi = c0·(g − zeta). Then k = Q(zeta) and P = c'·Phi_d(g). By Gauss's lemma, P = Phi_d(g)/c with c in Z. So Phi_d(m)/c is prime for infinitely many m = g(t0) → ∞. Fix a residue class m0 mod c that contains infinitely many of these m. Then Phi_d(m0 + c·v)/c is an integer polynomial in v of degree phi(d) ≥ 2 with infinitely many prime values.
- (C2) By A4, P(t0) = p(L(t0)) → ∞ with L(t0) in (1/D)Z; reparametrise in the same way.
- (C3) This is the remaining case.
- Example check: sympy confirms Phi_3(x − y·Phi_3(x)) = Phi_3(x)·P', and that P' splits over Q(√−3). P' − c has y-discriminant 4c(x^2+x+1) − 3, which is a square only for c in {0, 1}, so P' is not of the form p(G). ∎

**Theorem D.** In Q[t, X], with X_{q,i} standing for q^{s_i}, compare the multiplicity of P as in Lemma 0. P is not an associate of any X, so it divides no monomial.
- Either P | Phi_d(g) for a non-constant differing g (d = 2 is excluded by size, as in Lemma 0),
- or P | q^{beta+1}·M_q(X) − 1, in which case P has degree 0 in t.

In the second case write M_q = N^gamma with N a primitive monomial. Then q^{beta+1}N^gamma − 1 = prod F_j(N), and each F_j(N) is irreducible: a unimodular monomial substitution makes N a Laurent variable, and F_j(0) ≠ 0. So P = c·F_j(N), and its value at the point is c·F_j(q^m). Productivity gives m → ∞. sympy check: 16Y^8 − 1 has the Aurifeuillian factors 2Y^2 ± 2Y + 1, and F(N) stays irreducible for N = X1^2·X2^3. Theorem E combines C and D. ∎

No step above is marked GAP. The Bertini–Krull/Stein remark in (C3) is commentary only and is not used. Which named literature theorems fall under (a)–(f) is from memory. The mathematical exclusions themselves, by property (homogeneous, real zero, absolutely irreducible, decomposable non-univariate, Birch rank ≥ 3), are proved.

## STILL MISSING
- An unconditional disproof, unboundedness of f, or f(n) ≤ 1 for odd n. None was achieved.
- The barrier covers only exact polynomial and polynomial–exponential identities. It says nothing about sieve, pigeonhole or almost-prime constructions that are not given by such identities.
- To finish the barrier picture, one would have to show that class (C3), components of reducible fibres g = zeta_d, also forces a one-variable prime problem, or else find an unconditional prime-value theorem for such norms. I could do neither. The example P' is as thin as n^2+1: about N^{1/2} values up to N.
