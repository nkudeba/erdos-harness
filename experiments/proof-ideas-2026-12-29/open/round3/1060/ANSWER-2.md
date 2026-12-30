VERDICT: partial

RESULT:
The problem is not settled. I prove a sharper barrier (target (d)) for polynomial collision families, the class that contains Brian Yu's conditional construction and that T3/(B)/(B') address. I also prove new obstructions in the odd case.

Setting (PCF). A *polynomial collision family* is: distinct nonconstant g_1..g_s in Q[t], t=(t_1..t_M); exponents a,b in Z_{>=0}^s; positive integers A,B. The set Omega of t in Z^M is Zariski-dense, where Omega means: the g_i(t) are distinct primes not dividing AB, and h(A prod g_i(t)^{a_i}) = h(B prod g_i(t)^{b_i}), with h(k)=k sigma(k). D={i: a_i != b_i} is assumed nonempty. The family is *odd* if A,B are odd squares and all a_i,b_i are even (this is the case n odd). A family built from a Bateman–Horn/Schinzel-type input is a PCF, because such inputs give Zariski-dense prime points. As the brief describes it, Yu's construction assumes Bateman–Horn for a tuple of integer polynomials in one variable, which is of this type. T3 (KNOWN) gives the following. The top differing node P (largest value at a point of Omega with all values > C) divides Phi_d(g) in Q[t] for some differing node g and some d>=3, so P has degree >=2 and no real zero. In the odd case every differing node has such a producer, with d odd.

New results (the proofs below are complete unless marked otherwise). Let P be irreducible in Q[t], g in Q[t], d>=3, with P | Phi_d(g). This is the situation of the T3 top node, and of every differing node in the odd case.

* Thm 1 (structure).
  * (a) Geometric reducibility. Over Q-bar, P = c*pi_1*...*pi_m with pairwise non-associate absolutely irreducible pi_k, permuted transitively by Gal(Q-bar/Q). Each pi_k lies in exactly one fibre {g = zeta_k}, with zeta_k a primitive d-th root of 1. The map k -> zeta_k is Galois-equivariant and onto. Hence phi(d) | m, so m>=2 is even and **deg P is even**. In particular **P is never absolutely irreducible**.
  * (b) Disjointness. If zeta_k != zeta_l, then V(pi_k) and V(pi_l) are disjoint in C^M, i.e. (pi_k,pi_l)=(1).
  * (c) Field test. If P has a zero in L^M, where L is any field of characteristic 0, then L contains a primitive d-th root of unity. So P has no zero over R (this is T3's clause), over any number field without zeta_d (all odd-degree fields, Q(sqrt m) unless Q(sqrt m)=Q(zeta_d)), or over Q_p for any p with p ≢ 1 (mod d). Consequently, for such p, P mod p has no nonsingular F_p-point, and v_p(P(t)) is bounded on Z^M.
  * (d) The leading form of P is a product of m>=2 nonconstant forms over Q-bar. So its Birch singular locus has codimension <=2, and its Schmidt rank (h-invariant) is 1.
  * (e) Bunyakovsky reduction. Suppose some component has the form pi_k = c(u - beta) with u in Q[t] and beta in Q-bar. Then P = c'*H(u), where H is the minimal polynomial of beta, Q(beta) contains Q(zeta_d), and deg H = m >= phi(d) >= 2. This happens:
    * (f) whenever all components are linear (then u = lambda is a rational linear form); in particular **whenever deg P = 2**, and whenever deg P < 2*phi(d);
    * (g) whenever g - zeta_1 is irreducible over Q-bar (then P = c*Phi_d(g));
    * always when M = 1.
  * Corollary (barrier). In cases (e)–(g), a PCF whose top node is P implies the following: some F in Q[n] of degree >= 2 takes prime values at infinitely many integers n. That is a case of Bunyakovsky's conjecture, and no case of it is known.

  So the top node of any PCF cannot be any of the following:
  * absolutely irreducible (this excludes Linnik/Iwaniec-type polynomials such as x^2+y^2+1, and anything reached by Birch/Destagnol–Sofos-type circle-method prime theorems, whose leading forms have large rank);
  * a norm form of an O_K-linear form (the Green–Tao–Ziegler/Kai setting);
  * a (weighted-)homogeneous form, even after a complex translation (Friedlander–Iwaniec, Heath-Brown, Heath-Brown–Moroz, Maynard);
  * a non-univariate quadratic.

  In particular every quadratic top node is H(lambda(t)) with H an irreducible quadratic with no real root, so such a family would solve a Landau-type problem.

  Previously known: T3 gave only "deg >= 2, no real zero". Of the classes above, T3 already excluded norm forms and homogeneous forms. Absolute irreducibility, the field/p-adic test, the evenness of degree, the disjointness, the rank-1 leading form and the Bunyakovsky reduction are new.

* Thm 2 (no Phi_3 two-cycles, any number of variables). Let g_1, g_2 in Q[t] be coprime and nonconstant, with g_1 | Phi_3(g_2) and g_2 | Phi_3(g_1). Then (g_1,g_2) = (-Phi_6(s)/2, -Phi_3(s)/2) up to order, for some s in Q[t]. Hence g_1+g_2 <= -1 on R^M, so g_1 and g_2 are never both positive.

* Thm 3 (odd case). In an odd PCF every differing node is geometrically reducible, has even degree, and has no zero over R or over Q_p for p ≢ 1 (mod d). Choose a producer p(i) for each differing node i (Lemma 1). Then every cycle of the map p contains a node of degree >= 4. Every 2-cycle uses an edge with d >= 5. In particular **no odd PCF has all its differing nodes quadratic**, and every odd PCF has a differing node of degree >= 4. (T3 only gave degree >= 2.)

* Remark (sharpness). The exceptional case of Thm 1(e) does occur. Take g = x^2y^2 - x^3y - xy^3 + x^2 - y^2 - 1 (non-composite). Then g - omega = (1+xy+omega x^2)((-1+xy-y^2)+omega(-1+xy)), and Phi_3(g) = P_1*P_2 with P_1 = y^4 - xy^3 + x^2y^2 + y^2 - 2xy + 1 and P_2 = x^4 - x^3y + x^2y^2 - x^2 + 2xy + 1. check_ex.py verifies these factorisations. Neither P_1 nor P_2 is a polynomial of degree >= 2 in a single polynomial. If P = H(u) with deg H = k >= 2, then P_top = lc(H)*u_top^k. But P_1top = y^2(x^2-xy+y^2) and P_2top = x^2(x^2-xy+y^2) are not perfect powers. The same test shows g is non-composite: g_top = -xy(x^2-xy+y^2). So the Bunyakovsky reduction cannot be proved for every top node by looking at P and its producer alone. In the general (even) case, two-cycles do exist: s^2+s+1 | Phi_6(s^2+1) and s^2+1 | Phi_4(s^2+s+1). So Thm 2 and Thm 3 depend on oddness.

KEY IDEA:
The imported tools are Galois descent with the Nullstellensatz, from algebraic geometry, and Vieta jumping in a polynomial ring combined with the fact that the units of C[t] are constants. Write Phi_d(g) = prod over zeta of (g - zeta), taken over Q(zeta_d). A Q-irreducible divisor P of Phi_d(g) therefore has every geometric component inside a level set {g = zeta}, where zeta is a non-rational root of unity. Galois conjugation moves the components among the different level sets, and level sets for different values of zeta cannot meet. This single fact gives everything in Thm 1:
* P cannot be absolutely irreducible (it would lie in two level sets at once);
* P cannot vanish at a point whose field lacks zeta_d (g is rational there);
* linear components must be parallel (disjoint hyperplanes), which forces a univariate H(lambda).
For the odd case, mutual Phi_3-divisibility turns into a Markov-type conic equation X^2+Y^2+X+Y+1 = kXY over Q[t]. Vieta descent forces k to be constant. The only conic admitting a nonconstant polynomial parametrisation is the parabola k=2, and its real points have X+Y <= -1. For quadratic cycles the invariant W = (Im root)^2 must strictly increase along every Phi_3-edge, which is impossible around a cycle.

PROOF:

Notation. Phi_d is the d-th cyclotomic polynomial and sigma_e(X) = 1+X+...+X^e = prod over d | e+1, d>1 of Phi_d(X). mu_d^* is the set of primitive d-th roots of unity. Phi_d(0)=1 for d>=2.

**Lemma 0 (nodes are irreducible and pairwise non-associate; the identity holds).**
* Irreducibility. Suppose g_i = u*v in Q[t] with u, v nonconstant. Rescale, using Gauss's lemma, to E*g_i = c'*U*V with U, V in Z[t] and E, c' in Z. For t in Omega, c'U(t)V(t) = E*p with p prime. So U(t) or V(t) divides E*c' up to a factor p, and therefore one of U(t), V(t) lies in the finite set of divisors of E*c'. Then Omega lies in a finite union of proper hypersurfaces {U = e} and {V = e}, contradicting density.
* Non-association. If g_i = c*g_j with i != j, then p_i = c*p_j for distinct primes, so p_j divides the denominator of c. That bounds g_j on Omega, while g_j(Omega) is infinite because g_j is nonconstant and Omega is dense. Contradiction.
* Identity. Both sides of (I) below agree on Omega, since g_i(t) prime and coprime to AB gives sigma(g_i(t)^e) = sigma_e(g_i(t)). Hence
  (I) h(A) prod_i g_i^{a_i} sigma_{a_i}(g_i) = h(B) prod_i g_i^{b_i} sigma_{b_i}(g_i)  in Q[t].
* Points with large values. Points of Omega with some g_i(t) <= C lie in a finite union of the proper sets {g_i = p}, p <= C. So points of Omega with all values > C remain Zariski-dense.

**Lemma 1 (T3; KNOWN, recalled for completeness).** Fix i in D. The g_i-adic valuation of (I) gives
  sum over l != i and d >= 2 of ([d | a_l+1] - [d | b_l+1]) * v_{g_i}(Phi_d(g_l)) = b_i - a_i != 0.
Here v_{g_i}(g_l) = 0 for l != i by Lemma 0, and v_{g_i}(Phi_d(g_i)) = 0 because Phi_d(0) = 1. So some pair (l,d) has [d | a_l+1] != [d | b_l+1] (which forces l in D) and g_i | Phi_d(g_l). Call it a producer of i.
* Odd case: all exponents are even, so every such d is odd and >= 3.
* General case: take t* in Omega with all values > C, where C exceeds every denominator that occurs, and let i maximise g_i(t*) over D. If every producer of i had d = 2, then g_i | g_l + 1 would give p_i | p_l + 1. Since p_l is a prime different from p_i, and p_i - 1 is even and > 2, this forces p_l > p_i, contradicting maximality. So the top node has a producer with d >= 3.

**Thm 1.** Let P in Q[t] be irreducible, g in Q[t], d >= 3, and P | Phi_d(g).

(a) Since P is irreducible in characteristic 0, gcd(P, dP/dt_r) = 1 for some r. Gcds do not change under field extension, so P is squarefree in Q-bar[t]. Write P = c*prod pi_k with distinct primes pi_k of the UFD Q-bar[t]. G = Gal(Q-bar/Q) acts on coefficients, fixes P, and permutes the pi_k up to scalars. Normalise the product over one orbit so that it is G-fixed. It then lies in Q[t] (because Q-bar^G = Q) and divides P, so the orbit is everything: G acts transitively.

Over Q(zeta_d), Phi_d(g) = prod over zeta in mu_d^* of (g - zeta), so each prime pi_k divides some g - zeta_k. This zeta_k is unique: otherwise pi_k would divide the difference of two distinct roots, which is a unit. For sigma in G, sigma(pi_k) divides g - sigma(zeta_k), so the map is equivariant. Its image is a G-orbit in mu_d^*, which is all of mu_d^* because Phi_d is irreducible over Q. Transitivity makes all fibres the same size, so m = phi(d)*(fibre size). Since phi(d) is even for d >= 3, m >= 2 and m is even. All pi_k are conjugate, so they have equal degree, and deg P = m*deg pi_1 is even. If P were absolutely irreducible, then m = 1, contradicting m >= 2.

(b) At a common zero z of pi_k and pi_l, g(z) = zeta_k = zeta_l. By the Nullstellensatz, disjointness is equivalent to 1 being in (pi_k, pi_l).

(c) Embed Q-bar into an algebraic closure of L. If P(z) = 0 with z in L^M, then some pi_k(z) = 0, so g(z) = zeta_k. But g(z) is in L.
* For p odd, mu(Q_p) = mu_{p-1}; also mu(Q_2) = {+1, -1}. So Q_p contains zeta_d only when d | p-1.
* No zero in Z_p^M means, by compactness, that v_p(P(t)) is bounded.
* A nonsingular zero of P mod p would lift to Z_p by Hensel's lemma, so there is none.

(d) Leading forms multiply: P_top = c*prod (pi_k)_top. With P_top = c*A*B, A = (pi_1)_top and B the rest, the gradient of P_top vanishes on V(A, B). That set is a cone of dimension >= M-2.

(e) Write pi_1 = c_1(u - beta). Then sigma(pi_1) is associate to u - sigma(beta). Distinct conjugates give non-associate factors, because their difference is a nonzero constant. By transitivity, P = c'*prod over conjugates beta' of (u - beta') = c'*H(u). If sigma fixes beta, it fixes pi_1 up to scalar, so it fixes zeta_1. Hence Q(zeta_1) is contained in Q(beta), and deg H >= phi(d) >= 2.

(f) Let the pi_k be affine forms with linear parts w_k. If zeta_k != zeta_l, then by (b) the hyperplanes are disjoint, hence parallel, so w_k and w_l are proportional. If zeta_k = zeta_{k'}, pick l with zeta_l != zeta_k: then w_k is proportional to w_l, which is proportional to w_{k'}. So all the w_k are proportional to one vector w, and P_top = c''(w.t)^m. Comparing coefficients of t_r^m and t_r^{m-1} t_s in this rational form gives w_s/w_r in Q. So lambda := w.t can be taken rational, and (e) applies with u = lambda.
* If deg P = 2, then m = 2 and both components are linear.
* If deg P < 2*phi(d), then phi(d) | m forces m = phi(d) and deg pi_1 = 1.

(g) If g - zeta_1 is irreducible, then pi_1 is associate to g - zeta_1, and (e) applies with u = g, beta = zeta_1, H = Phi_d. If M = 1, all components are linear, so (f) applies.

Corollary. u(Omega) is infinite: otherwise Omega would lie in finitely many proper level sets of u. Let D_u be a common denominator of u. For t in Omega, set n = D_u*u(t), an integer. Then F(n) := c'*H(n/D_u) = P(t) is prime, and deg F = deg H >= 2.

Exclusions listed in RESULT:
* Absolutely irreducible P: excluded by (a).
* Circle-method inputs: these need a high-rank leading form, which (d) rules out.
* Norm forms of nondegenerate O_K-linear forms: they vanish at the K-points x with psi(x) = 0, which are rational points. So they are excluded by (c), and already by T3.
* Weighted-homogeneous P(t - t0): every component passes through t0, contradicting (b).
* Quadratic P: handled by (f).

**Thm 2.** Coprimality gives g_1*g_2 | Phi_3(g_1) + Phi_3(g_2) - 1. (Modulo g_1, Phi_3(g_1) is congruent to Phi_3(0) = 1, and similarly modulo g_2.) So there is k in Q[t] with
  E_k: X^2 + Y^2 + X + Y + 1 = kXY,   (X,Y) = (g_1,g_2).

Step 1 (descent). Let (P_1,P_2) be any nonconstant solution with deg k > 0, and say deg P_1 >= deg P_2.
* If the degrees are equal, the left side has degree 2n, since the sum of squares of two nonzero rational forms is nonzero, while the right side has degree > 2n. So deg P_1 > deg P_2.
* E_k modulo P_1 gives P_1 | Phi_3(P_2). Put P_1' = Phi_3(P_2)/P_1 = kP_2 - 1 - P_1. This is the other root of the quadratic in X, so it lies in Q[t] and solves E_k, and its degree 2 deg P_2 - deg P_1 is less than deg P_2.
* If P_1' is a constant c in Q, then E_k modulo P_2 gives P_2 | Phi_3(c). This is a nonzero rational, so P_2 would be constant: a contradiction.
* Otherwise (P_2, P_1') is a nonconstant solution of smaller total degree. Induction gives a contradiction.

So k is a rational constant.

Step 2. E_k is a conic whose matrix has determinant -(k+2)(k-1)/4.
* k = 1: two conjugate non-real lines. The image of t -> (g_1, g_2) lies on one of them, X - zeta*Y = const with zeta non-real. Conjugating forces g_2 to be constant.
* k = -2: the lines X + Y = omega or omega-bar. Then g_1 + g_2 would be a non-rational constant.
* k not in {1, -2, 2}: a smooth conic with two points at infinity, so its affine part is isomorphic to C^*. A polynomial map C^M -> C^* is constant, since C[t] has only constant units.
* k = 2: (X-Y)^2 + X + Y + 1 = 0. Then g_1 - g_2 = s, and g_1 + g_2 = -1 - s^2 <= -1 on R^M.

**Thm 3.**
* Parity and the field statements: Lemma 1 (odd case) together with Thm 1(a),(c).
* Two-cycles: if both edges have d = 3, Thm 2 applies to two nodes that are both positive at t*.
* Quadratic cycles. Suppose a cycle i_1 -> ... -> i_r -> i_1, with i_{k+1} = p(i_k), consists of quadratic nodes. A quadratic node has m = 2, so phi(d) | 2 and, d being odd, d = 3. Its components are linear, so by Thm 1(f) g_i = H_i(lambda_i). On a component Pi = {lambda_i = alpha} of g_i, the producer H_j(lambda_j) is constant, so lambda_j takes finitely many values on the irreducible set Pi. Hence lambda_j is constant on Pi, which means lambda_j = kappa*lambda_i + nu with kappa, nu rational. Thus every node on the cycle is a quadratic in the single variable s = lambda_{i_1}:
  g_i = c_i((s-u_i)^2 + W_i).
  Here W_i > 0, because there is no real zero (Thm 1(c)), and c_i > 0, because g_i(t*) > 0. The root alpha_i = u_i + i*sqrt(W_i) satisfies g_{p(i)}(alpha_i) in {omega, omega-bar}. Taking real parts, with delta = u_i - u_{p(i)}:
  c_{p(i)}*(delta^2 - W_i + W_{p(i)}) = -1/2.
  So W_i > W_{p(i)} + delta^2 >= W_{p(i)}. Going round the cycle gives W_{i_1} > W_{i_1}, a contradiction.

Since every differing node has a producer, the map p has a cycle. That cycle contains a node of degree >= 4, and by parity this node has degree >= 4.

Checks (scripts in this folder):
* check_ex.py verifies the Remark's factorisations, g - omega = pi_1*pi_2, the (6,4) two-cycle, and Phi_3(2t^2-t+1) = (t^2-t+1)(4t^2+3). The last one illustrates W: 7/16 rises to 3/4.
* bfs.py searched univariate production graphs (d in {3,5,7,9}, degree <= 8, 172 nodes) and found no cycles.
* cyc53.py shows that no (5,3) two-cycle with degrees (4,2) exists over Q: the required discriminant sextic has no rational root.
* near.py found exactly one primitive 7-smooth-ratio near-gadget up to 2*10^6: 13^2*61*97 vs 13*31*61^2.

STILL MISSING:
* This is a barrier, not a resolution. Targets (a), (b) and (c) remain open.
* Thm 1(e) fails in the "spectral" case: g - zeta_d is reducible over Q-bar but has no component of the form u - beta, as in the Remark. A full "every PCF implies a Bunyakovsky case" statement would have to use the rest of identity (I), for example the balancing of the cofactor Phi_d(g)/P. I could not prove it, and it may be false.
* For the odd case, the natural next step is "there is no odd PCF in one variable", or equivalently, by Thm 1(f), none whose differing nodes are all split. My W-invariant only controls quadratic producers. For quartic producers the minimal imaginary part can decrease: 2t^4+t^2+1 produces 4t^4+3 under Phi_3. The full odd conjecture f(n) <= 1 needs ideas beyond polynomial families.
* The p-adic and rank statements in Thm 1(c),(d) show that no currently known prime-value theorem covers the top node. That is a meta-statement about existing methods, not a proof that no method can work.
* Cited and not re-proved here: only the classical facts used above (the Nullstellensatz, Gauss's lemma, Hensel's lemma, that the units of C[t] are constants, and the structure of conics). Stein's theorem (Stein 1989; Lorenzini 1993; Najib 2005) is mentioned only to note that the case-(g) failures are finite in number for non-composite g. It is not used in any proof.
