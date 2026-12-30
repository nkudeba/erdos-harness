VERDICT: partial

RESULT:
No unconditional disproof, and no proof of (c). What is proved is a set of sharper barriers (target (d)).
Notation: h(k)=k*sigma(k), sigma_a(X)=1+X+...+X^a = prod_{e|a+1, e>1} Phi_e(X).

A *polynomial family* is:
- distinct, primitive, irreducible, nonconstant g_1..g_m in Z[t_1..t_r] (the "nodes");
- exponents a_i, b_i >= 0;
- constants C_x, C_y in Z_{>0};
- a ratio r in Q_{>0}.
These satisfy the formal identity
  (I)  C_x sigma(C_x) prod g_i^{a_i} sigma_{a_i}(g_i) = r * C_y sigma(C_y) prod g_i^{b_i} sigma_{b_i}(g_i)   in Q[t],
together with one *witness point* t* in Z^r at which all g_i(t*) are distinct odd primes > M. Here M depends only on the family (M >= 3 and M exceeds every prime factor of C_x C_y num(r) den(r)).
We also require at least one differing node (defined below); otherwise x/y is constant.
With r=1 this is a collision family h(x)=h(y), x = C_x prod g_i^{a_i}, y = C_y prod g_i^{b_i}. With r in <S> it is a family of near-gadgets as in route (D). These are the same hypotheses as T3. A node is *differing* if a_i != b_i.

THEOREM A (no differing node has a real zero). In every polynomial family, every differing node is strictly positive on all of R^r.
Consequences:
- Every differing node has even total degree >= 2.
- Every node that has a real zero is non-differing, so it cancels from (I) and can be deleted. This covers:
  - every affine-linear form, so Dirichlet / GTZ / Maynard–Tao primes play no role at all;
  - every homogeneous or weighted-homogeneous form under a full-rank affine substitution, such as binary forms, norm forms, x^2+y^4 and x^2+y^2.
- Every polynomial construction therefore needs simultaneous prime values of at least 2 positive-definite polynomials of even degree >= 2.
- Check against Yu's 60 polynomials: degrees 2, 4, 8 — all even, none linear, as Theorem A forces.

Comparison with what was known:
- (B) only ruled out families built *entirely* from linear forms.
- T3 gave "degree >= 2, no real zero" only for the TOP differing node, and for every differing node only in the odd case.
- Theorem A gives it for every differing node in every case, under the same hypotheses as T3.

THEOREM B (structure of Phi_{>=3}-children, which include the top node). Suppose P, g are in Q[t], P is irreducible and P | Phi_d(g) with d >= 3. Then:
- (a) Z(P) in C^r is a disjoint union of phi(d) >= 2 nonempty Galois-conjugate closed pieces Z(P) ∩ {g = zeta_d^k}.
- (b) Hence P is reducible over Q(zeta_d), P = c*prod R_k with the R_k pairwise comaximal.
- (c) P has no zero over any field that lacks primitive d-th roots of unity, for example R, Q, or Q_p with d not dividing p-1.
- (d) If r >= 2, the Birch singular locus of the top form P_top has codimension <= 2.
- (e) If P is a product of linear factors over Q-bar, then P = F(a.t) for one rational linear form a.t. In particular, a quadratic node of this kind, or a norm of affine-linear forms, depends on a single variable.

Corollary B1 (Landau-type barrier). The top node P satisfies P | Phi_d(g) for a differing node g with d >= 3.
- If Phi_d∘g is irreducible, then P = Phi_d(g)/c. A family with infinitely many witness points then gives infinitely many integers u (namely u = g(t)) with Phi_d(u)/c prime. That is Bunyakovsky's conjecture for Phi_d(X)/c, which is open for every d >= 3; for d=4 it is a variant of Landau's n^2+1 problem.
- Otherwise P is a proper factor of Phi_d∘g, and its prime values are again of a type no known theorem reaches. The reason: no known theorem gives infinitely many primes from a polynomial that is (i) positive definite, (ii) geometrically reducible into disjoint conjugate pieces, (iii) of Birch rank <= 2, and (iv) not effectively one-variable. Point (iv) excludes Iwaniec's two-variable quadratics such as x^2+y^2+1 (by B(e)) and the Birch / Destagnol–Sofos many-variable results (by B(d)). Forms are already excluded by A.

THEOREM C (barrier for route (D) with coprime near-gadgets, any construction, not only polynomial). Call (x,y) an S-near-gadget if x and y are coprime to S, x != y, and h(x)/h(y) is in <S>. If moreover gcd(x,y)=1, then:
- y | sigma(x) and x | sigma(y);
- N = xy is multiply perfect, with sigma(N)/N = AB, where A = sigma(x)/y, B = sigma(y)/x, A/B = h(x)/h(y), and AB >= 2.
The converse also holds.
Hence a (D)-construction from pairwise coprime near-gadgets, infinitely many of them internally coprime, exists if and only if there are infinitely many pairwise coprime multiperfect numbers with such a splitting. All but at most one of these would be odd. So the route needs infinitely many ODD multiperfect numbers, and the classical conjecture says there are none.

THEOREM D (polynomial gadgets are never coprime, unconditionally). In every polynomial family, some node occurs in both x and y with distinct positive exponents. So even under Bateman–Horn, (D) cannot be fed by internally coprime polynomial near-gadgets.

KEY IDEA:
The identity (I) gives every differing node g_i a differing *parent* g_j with g_i | Phi_e(g_j), e >= 2. Look at the real zeros of these parent edges:
- an edge with e >= 3 forces the child to have no real zero, because Phi_e has no real roots;
- an edge with e = 2 (g_i | g_j + 1) passes "no real zero" from parent to child, because a parent with no real zero is positive on the connected space R^r (it is a positive prime at t*), so g_j + 1 > 0 and so is each of its divisors.
So a differing node with a real zero can only have e=2 parents that also have real zeros. At the prime point t*, e=2 edges strictly decrease values (g_j(t*)+1 is even and divisible by the odd prime g_i(t*), so it is >= 2g_i(t*)), so such edges contain no cycle. Hence no differing node has a real zero.
Theorem B: g is single-valued, so it splits Z(P) into level sets {g = zeta^k}.
Theorem C: comparing p-adic valuations at the primes of x gives x | sigma(y) and y | sigma(x), so sigma(xy)/xy = AB is an integer. Among pairwise coprime gadgets at most one is even.
Theorem D: with no shared node, the same divisibilities hold for the polynomials, and comparing degrees gives sigma(X) sigma(Y) = XY. That is impossible at t*.

PROOF:

0. Reduction and the parent lemma. Delete the non-differing nodes: a node with a_i = b_i contributes the same factor g_i^{a_i} sigma_{a_i}(g_i) to both sides of (I). Let D be the set of differing nodes, delta_i = a_i - b_i, and eps_{i,e} = [e | a_i+1] - [e | b_i+1] for e >= 2. Then (I) is equivalent to
  (*)  prod_{i in D} g_i^{delta_i} prod_{i in D, e>=2} Phi_e(g_i)^{eps_{i,e}} = kappa in Q^*.
Distinct primitive nodes that are positive at t* are non-associate.
For e >= 2, Phi_e(g_i) ≡ Phi_e(0) = 1 mod g_i, so g_i does not divide Phi_e(g_i).
Taking g_i-adic valuations in the UFD Q[t] gives delta_i + sum_{j in D, j != i, e} eps_{j,e} v_{g_i}(Phi_e(g_j)) = 0. Since delta_i != 0:
PARENT LEMMA: every i in D has some j in D \ {i} and some e >= 2 with eps_{j,e} != 0 and g_i | Phi_e(g_j). We write this as an edge j -> i labelled e.

1. Lemma B (no cycle of e=2 edges). Let j -> i be labelled 2, so g_j + 1 = g_i m. By Gauss's lemma (g_i is primitive), m is in Z[t], so g_i(t*) | g_j(t*) + 1. Here g_j(t*) + 1 is even and g_i(t*) is an odd prime. Equality g_j(t*)+1 = g_i(t*) is impossible, since two primes > 3 cannot differ by 1. Hence g_i(t*) <= (g_j(t*)+1)/2 < g_j(t*). Values at t* strictly decrease along e=2 edges, so a cycle of such edges is impossible.

2. Proof of Theorem A.
(F1) If j -> i has label e >= 3 and g_i(z) = 0 with z in R^r, then Phi_e(g_j(z)) = 0 with g_j(z) real. That is impossible, since Phi_e has no real root for e >= 3.
(F2) Suppose j -> i has label 2 and g_j has no real zero. R^r is connected and g_j(t*) > 0, so g_j > 0 on R^r. Then g_i m = g_j + 1 > 0 on R^r, so g_i has no real zero.
Let I be the set of i in D such that g_i has a real zero. By (F1) and (F2), every edge into a node of I has label 2 and starts in I. By the parent lemma, each node of I has at least one such edge. Following parent edges inside the finite set I must therefore produce a cycle of label-2 edges, which Lemma B forbids. Hence I is empty.
Each g_i (i in D) has no real zero, so it has constant sign on R^r, and the sign is + because g_i(t*) > 0.
Even degree: restrict g_i to the line t* + s v, where v is chosen with (g_i)_top(v) != 0. The result is a one-variable polynomial of degree deg g_i with no real root, so the degree is even, and it is >= 2 because g_i is nonconstant.
Deletion statement: by Step 0, a node with a real zero must be non-differing.
At least 2 differing nodes: a single differing node g_i would need a parent j != i in D. ∎

3. Proof of Theorem B.
(a) If P(z) = 0, then Phi_d(g(z)) = 0, so g(z) is a primitive d-th root of unity. Because g is single-valued, the sets Z_k = Z(P) ∩ {g = zeta^k} are disjoint, closed, and cover Z(P).
Nonempty and conjugate: take a Q-bar point z of Z(P), which exists by the Nullstellensatz, with g(z) = zeta^{k0}. For any k, choose tau in Gal(Q-bar/Q) with tau(zeta^{k0}) = zeta^k. Then tau(z) is in Z_k.
(b) An irreducible variety is connected, and Z(P) has >= 2 disjoint nonempty closed pieces, so P is reducible over C. Group its Q-bar-irreducible factors by the piece that contains their zero set: P = c prod_k R_k. For j != k, Z(R_j) ∩ Z(R_k) is empty, so (R_j, R_k) = 1 by the Nullstellensatz.
Each R_k is fixed by Gal(Q-bar/Q(zeta)), so R_k is in Q(zeta)[t].
A direct argument for reducibility over Q(zeta): suppose P is irreducible over Q(zeta). Then P | g - zeta^k for some k. Applying tau with tau(zeta^k) = zeta^{k'} != zeta^k gives P | g - zeta^{k'}. Then P divides the constant zeta^{k'} - zeta^k, which is a contradiction.
(c) If z is in F^r and P(z) = 0, then g(z) is in F and is a primitive d-th root of unity.
(d) P_top = c prod (R_k)_top, with all deg R_k >= 1. They are conjugate and nonempty. Pick j != k and write P_top = A B C with A = (R_j)_top and B = (R_k)_top. By the product rule, grad(P_top) vanishes on Z(A) ∩ Z(B). This is a cone in C^r through 0, and each of its components has codimension <= 2 by Krull.
(e) Each component is now an affine hyperplane. Hyperplanes in different pieces are disjoint, hence parallel. There are >= 2 pieces and parallelism is transitive, so all components are parallel, with common direction [alpha] in P^{r-1}(Q-bar). Galois permutes the components, so [alpha] is a rational point; take alpha = a in Q^r. Then P = c prod (a.t - beta_i) = F(a.t).
Corollary B1:
- The top node P (largest value at t*) has a parent edge. A label-2 parent g would satisfy P(t*) < g(t*) by Lemma B, which is impossible for the top. So the edge has label d >= 3, with P | Phi_d(g).
- If Phi_d∘g is irreducible, then P = Phi_d(g)/c, with c > 0 because P(t*) and Phi_d(g(t*)) are both positive.
- Along infinitely many witness points the values P(t) tend to infinity, giving infinitely many primes of the form Phi_d(u)/c with u = g(t).
- If g is affine-linear, Phi_d∘g is irreducible automatically; by Theorem A, g is in fact never affine-linear. ∎

4. Proof of Theorem C. Let p be a prime with p | x. Then p is not in S and p does not divide y. Since h(x)/h(y) is in <S>:
v_p(x) + v_p(sigma(x)) = v_p(y) + v_p(sigma(y)) = v_p(sigma(y)).
So x | sigma(y), and symmetrically y | sigma(x). Then sigma(xy) = sigma(x) sigma(y) = (Ay)(Bx) = AB*xy, and A/B = x sigma(x)/(y sigma(y)). Also xy > 1, so AB > 1.
Converse: if sigma(x) = Ay and sigma(y) = Bx, then h(x)/h(y) = A/B.
In (D) the gadgets x_i y_i are S-free and pairwise coprime, so at most one of them is even (none if 2 is in S). ∎

5. Proof of Theorem D. Delete the non-differing nodes and suppose no node occurs on both sides. Write X = prod g_i^{a_i} and Y = prod g_i^{b_i}; they are coprime polynomials.
For g_i | X, matching g_i-adic valuations in (I) gives X | sigma(Y), and likewise Y | sigma(X). Every node has value > M at t*, so no node divides C_x C_y r.
Now deg sigma(X) = deg X, and the two sides of (I) have equal degree. Hence sigma(X) = alpha Y and sigma(Y) = beta X with constants alpha and beta.
The leading forms of sigma_a(g) and g^a agree, so alpha beta = 1, which gives sigma(X) sigma(Y) = XY in Q[t]. At t* the left side is sigma(X(t*)) sigma(Y(t*)) > X(t*) Y(t*) unless X = Y = 1. So X = Y = 1. ∎

Computational checks (scripts in work/):
- Among all collisions h(x)=h(y) with x,y <= 2e6, the only coprime core is (160,189). Their product is 30240 = 2^5 3^3 5 7, which is 4-perfect, as Theorem C predicts.
- The only core with x,y odd up to 3e6 is 315/351, which is not coprime.

STILL MISSING:
- An unconditional disproof, or unconditional sup f = infinity. Every polynomial route now needs simultaneous primes of >= 2 positive-definite nonlinear polynomials, including a top node of the type in B1. Route (D) with coprime gadgets needs odd multiperfect numbers.
- Untouched: non-polynomial constructions whose near-gadgets have internal shared primes, with sigma-values that are not smooth.
- (c), f(n) <= 1 for odd n, is not proved. A full proof would include the statement that there are no odd multiperfect squares N = X^2 Y^2 with sigma(X^2) = tY^2 and sigma(Y^2) = tX^2.
- Open: whether every polynomial family needs >= 3 differing nodes, or a node of degree >= 4 when Phi_d∘g is Capelli-reducible.
