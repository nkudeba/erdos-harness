# Barrier via the field of constants of the top node

Notation. t=(t_1..t_r). sigma_e(X)=1+X+...+X^e = prod_{d|e+1, d>1} Phi_d(X).
A polynomial collision family: nodes g_1..g_m in Z[t], pairwise non-associate, irreducible over Q,
exponent vectors a != b in Z_{>=0}^m, and the identity in Q[t]

  (I)   prod_i g_i^{a_i} sigma_{a_i}(g_i) = prod_i g_i^{b_i} sigma_{b_i}(g_i).

At any t0 where the g_i(t0) are distinct primes, x=prod g_i(t0)^{a_i} != y=prod g_i(t0)^{b_i}
and h(x)=h(y), h(k)=k sigma(k). Node i is differing if a_i != b_i.

Edge: node P receives an edge from node g if P | Phi_d(g) in Q[t] for some d>=2 with d | e+1,
e in {a_g, b_g}. Linear edge: d=2. Nonlinear edge: d>=3.

## Lemma 0 (self-contained version of the T3 conclusion we use)
Suppose at t0 the node values are distinct primes > 2, and let P be the differing node with the
largest value at t0. Then P | Phi_d(g_j) in Q[t] for some differing node g_j and some d>=3.

Proof. Q[t] is a UFD and P is a prime element. Compare v_P (multiplicity of P as a factor) on both
sides of (I). Node P contributes a_P resp. b_P (P does not divide sigma_e(P), since sigma_e(P)=1 mod P).
Nodes j with a_j=b_j contribute equally to both sides. Other nodes g_j (j != P) are coprime to P.
So a_P - b_P = sum_{j differing, j!=P} [v_P(sigma_{b_j}(g_j)) - v_P(sigma_{a_j}(g_j))] != 0.
Hence P | sigma_e(g_j) for some differing j != P and e in {a_j,b_j}, so P | Phi_d(g_j), d | e+1, d>=2.
If d=2: Phi_2(g_j)=g_j+1=P*H in Q[t]. P is primitive in Z[t] (its content divides the prime P(t0),
and if the content were P(t0) then P/P(t0) would be an integer polynomial with value 1 at t0; to
avoid this degenerate case assume, as any construction needs, that P takes two distinct prime
values; then its content divides two distinct primes, so it is 1). By Gauss's lemma H in Z[t], so
P(t0) | g_j(t0)+1. As P(t0) > g_j(t0) this forces P(t0) = g_j(t0)+1, two odd primes differing by 1:
impossible. So d>=3. QED
(This is the known T3/C1 statement; included only so the barrier below is self-contained.)

## Theorem A (pure algebra)
Let P in Q[t] be non-constant and irreducible over Q, g in Q[t], d>=3, and P | Phi_d(g) in Q[t].
Fix an absolutely irreducible factor pi of P in Qbar[t], normalised so one coefficient is 1, and let
k = Q(coefficients of pi) (the field of definition of pi). Then:
 (A1) pi | g - zeta in Qbar[t] for a primitive d-th root of unity zeta, and Q(zeta) is contained in k.
      Hence P = c * N_{k/Q}(pi) (product over the embeddings of k), P has exactly [k:Q] absolutely
      irreducible factors, [k:Q] >= phi(d) >= 2, and phi(d) | [k:Q]. In particular P is NOT
      absolutely irreducible, and deg P = [k:Q] deg pi is divisible by phi(d) (so it is even).
 (A2) (anisotropy) For every field F of characteristic 0 that contains no primitive d-th root of
      unity, P has no zero in F^r. In particular P has no rational zero and no real zero (so P has
      constant sign on R^r), and for d in {3,6} no zero over Q(i), Q(sqrt 2), any real field, etc.
 (A3) the leading form P_top = c * prod_sigma (pi^sigma)_top is a product of [k:Q] >= 2 non-constant
      forms, so it is reducible over C and its Birch rank (r minus dim of the locus grad P_top = 0) is <= 2.
 (A4) (decomposable case) If P is a product of polynomials of degree 1 over Qbar, then
      P = p(L(t)) with L in Q[t] of degree 1 and p in Q[s] irreducible, deg p >= phi(d) >= 2,
      with no real root. So P depends on one rational linear form only.

Proof.
(A1) Over Qbar, Phi_d(g) = prod_{zeta} (g - zeta), zeta over the primitive d-th roots of unity.
pi is a prime element of Qbar[t] dividing this product, so pi | g - zeta for some zeta. Write
g - zeta = pi*h, h in Qbar[t]. Let H = {s in Gal(Qbar/Q): pi^s = pi} (pi normalised, so this is the
stabiliser of pi up to scalars), whose fixed field is k. For s in H apply s: pi | g - zeta^s.
Then pi | (g - zeta) - (g - zeta^s) = zeta^s - zeta, a constant; pi is non-constant, so zeta^s = zeta.
So H fixes zeta, i.e. zeta in k. Galois theory: the distinct conjugates of pi are pi^s for s in
Gal/H, there are [k:Q] of them, and since P is irreducible over Q and pi | P, P = c prod pi^s
= c N_{k/Q}(pi) (each conjugate appears with the same multiplicity; P squarefree since irreducible
in char 0, so multiplicity 1). Q(zeta) subset k gives phi(d) = [Q(zeta):Q] divides [k:Q].
deg P = [k:Q] deg pi. phi(d) is even for d>=3.
(A2) Let F be a field of char 0, Omega an algebraic closure of F, fix Qbar inside Omega, and let
tau in F^r with P(tau)=0. Then pi^s(tau)=0 for some s. Apply s to g - zeta = pi h:
g - zeta^s = pi^s h^s, so g(tau) = zeta^s. But g has rational coefficients, so g(tau) in F.
Thus F contains the primitive d-th root of unity zeta^s. Contradiction. F=R: no real zero; R^r is
connected and P is continuous, so P has constant sign.
(A3) The top form of a product is the product of the top forms, each non-constant. For F=F1*F2
(F1,F2 non-constant forms) grad F = F2 grad F1 + F1 grad F2 vanishes on V(F1) cap V(F2), which
has dimension >= r-2 in C^r (it contains 0, so it is non-empty, and is cut by 2 equations).
(A4) Now pi has degree 1 (all absolutely irreducible factors are conjugate, so all have degree 1).
Let H_s = V(pi^s), an affine hyperplane in C^r. From g - zeta^s = pi^s h^s, g = zeta^s on H_s.
If zeta^s != zeta^u then H_s and H_u are disjoint (g cannot take two values at one point), and two
disjoint affine hyperplanes of C^r are parallel (their linear parts are proportional).
For arbitrary s,u: if zeta^s = zeta^u pick w with zeta^w != zeta^s (exists since zeta is not
rational); then H_s || H_w || H_u. Parallelism is transitive, so all H_s are parallel: the linear
part v of pi satisfies v^s = lambda_s v for every s. Pick a coordinate i with v_i != 0 and put
w = v / v_i; then w^s = w for all s, so w in Q^r. Thus pi = lambda(w.t - theta) and
P = c prod_s (w.t - theta_s) = p(L(t)), L = w.t, p(s) = c prod (s - theta_s). Restricting to the
rational line t = s e_i / w_i shows p in Q[s]; a factorisation of p over Q would factor P, so p is
irreducible. deg p = [k:Q] >= phi(d) >= 2. A real root theta of p would give a real zero of P
(take any real t with w.t = theta), contradicting (A2). QED

## Corollary A' (shapes that can never receive a nonlinear edge)
A node receiving a nonlinear edge (in particular the top differing node, by Lemma 0/T3; in the odd
case every differing node, by T3) cannot be:
 (a) of degree 1, or of any degree not divisible by phi(d) (so never of odd degree; degree 3 never);
 (b) absolutely irreducible (e.g. x^2+y^2+1, which T3's "degree>=2, no real zero" does NOT exclude);
 (c) a polynomial with a zero over Q, over R, or over any field without zeta_d: e.g. every
     homogeneous form (zero at 0), x^2+y^4, a^2+t^4, binary cubic forms, every norm form
     N_{K/Q}(linear form without constant term), every polynomial that changes sign on R^r;
 (d) a polynomial whose leading form has Birch rank >= 3 (A3);
 (e) a product of affine-linear forms over Qbar that is not p(L(t)) for one rational linear form L.
     In particular never N_{K/Q}(psi(z)) with K != Q a number field, z in O_K^r and psi a
     non-constant O_K-affine-linear form. [Proof: write z_i = sum_j x_ij w_j, w_1=1 an integral
     basis. The coefficient of x_ij in psi^s is a_i^s w_j^s. If psi^s and psi had proportional linear
     parts, a_i^s w_j^s = lambda a_i w_j for all i,j; j=1 gives lambda = a_i^s/a_i, hence w_j^s = w_j
     for all j, i.e. s is trivial on K. So the [K:Q] conjugates are pairwise non-parallel.]
 (f) quadratic, unless P = c*N_{K/Q}(L(t)-theta) with K = Q(sqrt-3) (d=3,6) or Q(i) (d=4), L a
     rational affine-linear form: a ONE-variable quadratic in disguise. (A1: [k:Q] deg pi = 2 and
     [k:Q] >= phi(d) >= 2 force deg pi = 1, k = Q(zeta_d), phi(d)=2; then A4.)
     This sharpens the known odd-case statement "(C) any quadratic factor is a Q(sqrt-3) norm form":
     it is a norm form N(L - theta) of a single rational linear form, never N(L1 + omega L2) with
     L1, L2 independent.

## Theorem C (Bunyakovsky dichotomy)
Call a family productive if it has infinitely many points t0 at which all node values are distinct
primes and min_i g_i(t0) -> infinity. In a productive family fix (by pigeonhole over the finitely
many choices) a differing node P, a differing node g and d>=3 such that at infinitely many of these
points P is the top differing node and P | Phi_d(g) in Q[t] (Lemma 0). Let zeta, pi be as in A1. Then:
 (C1) If g - zeta is irreducible in Qbar[t], then P = Phi_d(g)/c with c in Z\{0}. Hence there are
      infinitely many integers m (namely m = g(t0)) with Phi_d(m)/c prime; restricting to one residue
      class mod c that contains infinitely many of them, an integer-valued polynomial in one variable
      of degree phi(d) >= 2 takes infinitely many prime values (a case of Bunyakovsky's conjecture;
      for d=4 this is Landau's n^2+1 problem up to a linear change of variable).
 (C2) If P is a product of degree-1 polynomials over Qbar, then P = p(L(t)) (A4) and p(L(t0)) is
      prime with L(t0) unbounded: again a one-variable polynomial of degree >= 2 takes infinitely
      many prime values.
 (C3) Otherwise pi is a non-linear absolutely irreducible PROPER factor of g - zeta. So g - zeta is
      reducible over Qbar: by the Bertini-Krull / Stein theorem (classical; used only for this
      comment) this needs g composite (g = F(G), deg F >= 2) or zeta among the finitely many
      (fewer than deg g) special values of g.
Proof. (C1) pi | g - zeta and both are irreducible in Qbar[t], so pi = c0 (g - zeta). The conjugates
of pi are then c0^s (g - zeta^s); they are distinct for distinct zeta^s, so k = Q(zeta) and
P = c' prod_{zeta'} (g - zeta') = c' Phi_d(g), c' in Q^x. Since P and Phi_d(g) lie in Z[t] and P is
primitive, Gauss's lemma gives P = Phi_d(g)/c with c = +-content(Phi_d(g)) in Z. At the points t0,
m = g(t0) -> infinity and P(t0) = Phi_d(m)/c is prime. Finitely many classes mod c, so one class
m = m0 + c v contains infinitely many; Phi_d(m0 + c v)/c is an integer polynomial in v (integer
valued and of degree phi(d)). (C2) A4, and P(t0) = p(L(t0)) -> infinity forces L(t0) unbounded;
L(t0) lies in (1/D)Z for a fixed D; reparametrise as in (C1). (C3) is the negation. QED

Example showing class (C3) is not empty (as a single node):
g = x - y Phi_3(x). Then g - omega = (x - omega)(1 - y(x - omega^2)), the second factor is
absolutely irreducible of degree 2, and
P' = N(1 - y(x - omega^2)) = Phi_3(x) y^2 - (2x+1) y + 1 = Phi_3(g)/Phi_3(x)   (checked in sanity.py).
P' is irreducible over Q, splits over Q(sqrt-3), never vanishes over R (discriminant in y is -3),
and is not of the form p(G(x,y)) (P'-c is irreducible over Qbar for c not in {0,1}).

## Theorem D (polynomial-exponential families; covers Mersenne-star-type constructions)
Setting. Parameters t in Z^r and s in N^u. Finitely many FIXED primes q, each with exponent
alpha_q(s) = beta_q + sum_i alpha_{q,i} s_i (affine, non-negative) on the x side and alpha'_q(s) on the
y side. Non-constant nodes g_j in Z[t, X] with FIXED exponents a_j, b_j, where X = (X_{q,i}) are new
variables standing for q^{s_i}. Then q^{alpha_q(s)} = q^{beta_q} M_q(X) with a monomial M_q, and
sigma(q^{alpha_q(s)}) = (q^{beta_q+1} M_q(X) - 1)/(q-1) is a polynomial in X. The family is the identity
(I') prod_q q^{beta_q} M_q sigma-part * prod_j g_j^{a_j} sigma_{a_j}(g_j) = (same with primes ')
in Q[t, X]. (If an identity holds at infinitely many s, with all t, it holds as a polynomial identity:
the numbers q^{s_i} for distinct primes q are multiplicatively independent, so an exponential
polynomial vanishing along an infinite family of s with distinct bases has zero coefficients; we
simply take (I') as the definition.) Nodes are not associates of the variables X.
Example: Mersenne star, q = 2, X = 2^{p-1}, sigma(2^{p-1}) = 2X - 1.

Claim. Let t0, X0 = (q^{s_i}) be a point where the non-constant node values are distinct primes > 2,
and let P be the non-constant differing node with the largest value there. Then either
 (D1) P | Phi_d(g) in Q[t,X] for some non-constant differing node g and d >= 3 (so Theorem A and
      Theorem C apply verbatim with variables (t, X)); or
 (D2) P = c F(N) where N = prod_i X_{q,i}^{alpha_{q,i}/gamma} (gamma = gcd_i alpha_{q,i}) for ONE fixed
      prime q, and F in Z[Y] is an irreducible factor of q^{beta+1} Y^gamma - 1. At the point,
      N(X0) = q^m, so P(t0,X0) = c F(q^m): a prime in the fixed polynomial-exponential sequence
      F(q^m), m = 1,2,... (Mersenne: F = 2Y-1.)
Proof. As in Lemma 0, compare the multiplicity of the prime element P of Q[t,X] on both sides of (I').
P does not divide any monomial (not an associate of an X) nor sigma_e(P). Non-differing nodes and
fixed primes with equal exponent functions cancel. Hence P | sigma_e(g) for a non-constant differing g
(then d=2 is excluded by size exactly as in Lemma 0, using Gauss's lemma in Z[t,X] and evaluation at
the integer point), or P | q^{beta+1} M_q(X) - 1 for a fixed prime q whose exponent functions differ.
In the second case P has degree 0 in t. Write M_q = N^gamma with N a monomial whose exponent vector
is primitive. q^{beta+1} Y^gamma - 1 = prod F_j(Y) over Q, so q^{beta+1} N^gamma - 1 = prod F_j(N).
Each F_j(N) is irreducible in Q[X]: a unimodular monomial change of variables turns N into one
variable Z_1 of the Laurent ring Q[Z^{+-1}], where F_j(Z_1) is irreducible (F_j irreducible, F_j(0)
!= 0); a factorisation in Q[X] would give one in the Laurent ring with a monomial factor, but F_j(N)
is not divisible by any X since F_j(0) != 0. So P = c F_j(N). QED

Consequence (Theorem E, unified barrier). Every productive polynomial-exponential collision family
yields at least one of:
 (alpha) infinitely many prime values of a one-variable polynomial of degree >= 2 (C1, C2);
 (beta)  infinitely many primes in a sequence F(q^m) with q a fixed prime and F | q^c Y^gamma - 1
         (Mersenne-type);
 (gamma) a top node of the exceptional class (C3): P = c N_{k/Q}(pi), pi a non-linear absolutely
         irreducible proper factor of g - zeta_d, with A1-A3 (anisotropic, geometrically reducible,
         reducible leading form, phi(d) | deg P).
