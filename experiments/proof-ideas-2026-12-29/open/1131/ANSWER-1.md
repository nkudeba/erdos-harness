VERDICT: true

RESULT:
Theorem. There is an absolute constant C such that for every n >= 1 and all distinct x_1,...,x_n in [-1,1]

    I(x_1,...,x_n) = \int_{-1}^1 \sum_k l_k(x)^2 dx  >=  2 - C/n .

With the known upper bound (Lobatto nodes give exactly 2 - 2/(2n-1)) this gives
2 - C/n <= min I <= 2 - 2/(2n-1), so min I = 2 - Theta(1/n). This removes the (log n)^2 from the
Erdos-Szabados-Varma-Vertesi bound 2 - O((log n)^2/n), which is the open statement.

Stronger form proved: let lambda_n(y) = 1/K_n(y,y) be the Christoffel function for the Legendre weight on
polynomials of degree <= n-1. Then for every node system, with t = sum_k lambda_n(x_k),

    I(x) >= max( t , 4/(t + B/n) ) >= 2 - B/(2n),

where B = sup_n sup_{y in [-1,1]} n^2 ( ||V_n K_y||^2 - lambda_n(y) ) is finite. Here V_n is an explicit operator
built from the Lobatto nodes (Section 3). The proof gives an explicit but very crude B (about 10^8). Numerically,
sup_y n^2(||V_n K_y||^2 - lambda_n(y)) = 7.00, 5.10, 4.91, 4.75, 4.72 for n = 3, 10, 20, 100, 400. So for those n
the method gives about I >= 2 - 3.5/n; the true value is about 2 - 1.094/n.

NOT proved: that c = lim n(2 - min I) exists, or what it is. We only get 1 <= liminf <= limsup <= C.

KEY IDEA:
Write I(x) = tr(Q_x^{-1}), where Q_x = sum_k K_{x_k} (x) K_{x_k} is the frame operator of the reproducing kernels on
P_{n-1} with the L^2[-1,1] inner product. There are two cheap lower bounds:
(i) I >= sum_k lambda_n(x_k).
(ii) For any self-adjoint V with tr V = 2, Hilbert-Schmidt Cauchy-Schwarz gives I >= 4 / sum_k ||V K_{x_k}||^2.
Take V = (2/I(z)) Q_z^{-1}, built from the Gauss-Lobatto nodes z. The heart of the proof is a pointwise
estimate that does not depend on the configuration:
    ||V K_y||^2 <= lambda_n(y) + B/n^2   for all y in [-1,1].
Then sum_k ||V K_{x_k}||^2 <= t + B/n, and max(t, 4/(t+B/n)) >= 2 - B/(2n) whatever t is.
The pointwise estimate follows from exact Lobatto identities: the Gram matrix of the Lobatto Lagrange basis is
diag(w) minus a rank-one matrix, the Hermite-Fejer identity gives sum l_k^2 <= 1, and
sum_k l_k(y)^2/w_k = n(n-1)F(y)/2 with the Sonin function F. These reduce it to an "AM-HM gap" estimate for the
Lobatto weights, which follows from classical Sonin/Sturm bounds. No potential-theoretic discretisation is used,
which is where the logarithms came from.

PROOF:

0. Notation and classical facts.
Let n >= 3 and m = n-1. P_j is the Legendre polynomial (P_j(1)=1) and k_j its leading coefficient.
H is the space of real polynomials of degree <= n-1, with <f,g> = int_{-1}^1 fg and ||f||^2 = <f,f>.
K(x,y) = sum_{j=0}^{m} (j+1/2) P_j(x)P_j(y), and K_y = K(.,y), so f(y) = <f,K_y> for f in H.
lambda(y) = 1/K(y,y) = min{ ||p||^2 : p in H, p(y)=1 }.
For f,g in H, f(x)g denotes the operator h -> <h,g> f.
For a node system x, l_k^x is the Lagrange basis and I(x) = sum_k ||l_k^x||^2 (= the integral in the problem).
Classical facts used (textbook: Szego, "Orthogonal Polynomials"; Davis-Rabinowitz; Abramowitz-Stegun):
(S1) The Legendre ODE ((1-x^2)P_m')' + m(m+1)P_m = 0. In theta (x = cos theta, P_theta = dP/dtheta) it reads
     P_thth + cot(th) P_th + m(m+1)P = 0. Also (1-x^2)P_j' = j(P_{j-1} - xP_j) = (j+1)(xP_j - P_{j+1}).
     On [-1,1]: |P_j| <= 1 and |P_j'| <= j(j+1)/2.
     Christoffel-Darboux: sum_{j<n}(2j+1)P_j(x)P_j(y) = n(P_n(x)P_{n-1}(y) - P_{n-1}(x)P_n(y))/(x-y).
(S2) Normal forms, with nu = m + 1/2 = n - 1/2. u(th) = sin^{1/2}(th) P_m(cos th) satisfies
     u'' + (nu^2 + 1/(4 sin^2 th)) u = 0. v(th) = sin^{3/2}(th) P_m'(cos th) satisfies
     v'' + (nu^2 - 3/(4 sin^2 th)) v = 0. (Szego (4.24.2), Jacobi alpha=beta=0 and alpha=beta=1.)
(S3) Sturm comparison for v'' + Qv = 0. If Q <= k^2, consecutive zeros are >= pi/k apart. If Q >= k^2, every
     closed subinterval of length pi/k contains a zero.
(S4) Gauss-Lobatto quadrature: nodes +-1 and the zeros of P_m', weights w_k = 2/(n(n-1)P_m(z_k)^2) > 0, exact
     for degree <= 2n-3.
(S5) Markov: ||p'||_inf <= d^2 ||p||_inf on [-1,1] when deg p <= d.
     Wallis: 1/sqrt(pi(j+1/2)) <= binom(2j,j) 4^{-j} <= 1/sqrt(pi j).
(S6) Hermite-Fejer: for distinct nodes, sum_k (1 - 2 l_k'(x_k)(y - x_k)) l_k(y)^2 = 1 identically. This is the
     Hermite interpolant of the data f = 1, f' = 0, which is unique in degree <= 2n-1.

1. Two lower bounds.
Lemma 1. Let x be any node system.
(a) I(x) >= t(x) := sum_k lambda(x_k).
(b) If V is self-adjoint on H with tr V = 2, then I(x) >= 4 / sum_k ||V K_{x_k}||^2.
Proof.
(a) holds because l_k(x_k) = 1.
(b) Let Q = sum_k K_{x_k} (x) K_{x_k} and T = sum_k l_k (x) l_k. For h, g in H,
    <QTh, g> = sum_j (Th)(x_j) g(x_j) = sum_j <h,l_j> g(x_j) = <h, sum_j g(x_j) l_j> = <h,g>.
So T = Q^{-1}, Q > 0 and tr Q^{-1} = I(x). By Cauchy-Schwarz for the Hilbert-Schmidt inner product,
    4 = (tr V)^2 = |tr(Q^{-1/2} . Q^{1/2} V)|^2 <= tr(Q^{-1}) tr(V Q V),
and tr(VQV) = sum_k tr((V K_{x_k}) (x) (V K_{x_k})) = sum_k ||V K_{x_k}||^2. []

Corollary 2. Suppose V is self-adjoint, tr V = 2 and ||V K_y||^2 <= lambda(y) + B/n^2 for all y in [-1,1].
Then I(x) >= 2 - B/(2n) for every node system x in [-1,1]^n.
Proof. sum_k ||V K_{x_k}||^2 <= t + B/n. Put b = B/n and tau = (sqrt(b^2+16) - b)/2, so tau(tau+b) = 4 and
tau >= 2 - b/2. If t >= tau, then I >= t >= tau by Lemma 1(a). Otherwise Lemma 1(b) gives
I >= 4/(t+b) > 4/(tau+b) = tau. []

2. The Lobatto system.
Let z_1 = -1 < z_2 < ... < z_{n-1} < z_n = 1, where z_2,...,z_{n-1} are the zeros of P_m'.
Put omega(x) = (x^2-1) P_m'(x). Its zeros are exactly the z_k, all simple, and l_k := l_k^z = omega/((x-z_k)omega'(z_k)).
Let w_k be the Lobatto weights (S4), so sum_k w_k = 2.
(L1) omega' = n(n-1) P_m. This is (S1), using m(m+1) = n(n-1). Hence omega'' = n(n-1)P_m' vanishes at the interior
     nodes, and 1/omega'(z_k)^2 = w_k/(2n(n-1)).
(L2) S(y) := sum_k l_k(y)^2 <= 1 for y in [-1,1].
     Proof: l_k'(z_k) = omega''(z_k)/(2 omega'(z_k)) = 0 for interior k. Next,
     l_n'(1) = sum_{j<n} 1/(1-z_j) > 0 and l_1'(-1) = sum_{j>1} 1/(-1-z_j) < 0. So in (S6) every factor
     1 - 2l_k'(z_k)(y - z_k) is >= 1 on [-1,1], and therefore S(y) <= 1.
(L3) Write [f,g]_w = sum_k w_k f(z_k) g(z_k), and E(h) = sum_k w_k h(z_k) - int h, which vanishes on degree <= 2n-3.
     For f,g in H we have [f,g]_w = <f,g> + mu lc(f) lc(g). Here lc is the coefficient of x^{n-1} and
     mu := E(x^{2n-2}) = E(P_m^2)/k_m^2. Since w_k P_m(z_k)^2 = 2/(n(n-1)) for every k,
     E(P_m^2) = 2/(n-1) - 2/(2n-1) = 2n/((n-1)(2n-1)) > 0.
     Hence the Gram matrix G_{jk} = <l_j,l_k> = w_j delta_{jk} - mu lc(l_j) lc(l_k) satisfies G <= diag(w)
     as quadratic forms.
(L4) For y in R:
       sum_k l_k(y)^2 / w_k = (n(n-1)/2) F(y),  where F := P_m^2 + (1-y^2) P_m'^2/(n(n-1)),
       K(y,y) = (n(n-1)/2) F(y) + (n/2) P_m(y)^2.
     Proof.
     First, K(y,y) = (n^2/2)P_m^2 + (1-y^2)P_m'^2/2. From (S1), K(y,y) = (n/2)(P_n'P_m - P_m'P_n). Multiply by
     (1-y^2) and use (1-y^2)P_n' = n(P_m - yP_n) and (1-y^2)P_m' = n(yP_m - P_n). This gives
     (1-y^2)K = (n^2/2)[(P_n - yP_m)^2 + (1-y^2)P_m^2], and P_n - yP_m = -(1-y^2)P_m'/n. Extend by continuity.
     Second, in the orthonormal basis p_j = sqrt(j+1/2)P_j the form [.,.]_w is diagonal: the entries are 1 for
     j < m, and 1 + mu(m+1/2)k_m^2 = (2n-1)/(n-1) for j = m. So its reproducing kernel on H is
     M(x,y) = K(x,y) - (n/(2n-1)) p_m(x)p_m(y) = K(x,y) - (n/2)P_m(x)P_m(y).
     Since {l_k/sqrt(w_k)} is [.,.]_w-orthonormal, also M(y,y) = sum_k l_k(y)^2/w_k. Combine the two. []
     Consequences:
     - F(z_k) = P_m(z_k)^2, so w_k = w(z_k), where w(y) := 2/(n(n-1)F(y)).
     - lambda(z_k) = 2/(n^2 P_m(z_k)^2) = ((n-1)/n) w_k. Hence I(z) >= sum_k lambda(z_k) = 2(n-1)/n, and
       I(z) = tr G <= sum_k w_k = 2.
     - So c := 2/I(z) satisfies 1 <= c <= n/(n-1). (In fact I(z) = 2 - 2/(2n-1).)

3. The test operator and the reduction.
Let V := c sum_k l_k (x) l_k = c Q_z^{-1}. It is self-adjoint, tr V = c I(z) = 2, and
V K_y = c sum_k l_k(y) l_k. With ell_k = l_k(y), (L3) gives
    ||V K_y||^2 = c^2 ell^T G ell <= c^2 a(y),   where a(y) := sum_k w_k l_k(y)^2.
Define, for y in [-1,1] not a node,
    R(y) := omega(y)^2 sum_k (w_k - w(y))^2 / (y - z_k)^2 .

Lemma 3. For y in [-1,1] not a node, a(y) <= w(y) + R(y)/(2n(n-1)).
Proof. Let A_j = sum_k w_k^j/(y-z_k)^2 and kappa = omega(y)^2/(2n(n-1)). By (L1),
l_k(y)^2 = omega(y)^2/((y-z_k)^2 omega'(z_k)^2) = kappa w_k/(y-z_k)^2. So a = kappa A_2, S = kappa A_1, and
b := sum_k l_k^2/w_k = kappa A_0. By (L4), b = 1/w(y). Then
    a - S^2/b = kappa (A_2 - A_1^2/A_0) = kappa min_{c'} sum_k (w_k - c')^2/(y-z_k)^2 <= R(y)/(2n(n-1)).
Finally S <= 1 by (L2), so S^2/b <= 1/b = w(y). []

Lemma 4 (core). There is an absolute C_0 with R(y) <= C_0 for all n >= 3 and all y in [-1,1] not a node.
(Proved in Sections 4-5.)

Conclusion from Lemma 4. Let y in [-1,1] not be a node, and put beta = (n/2)P_m(y)^2.
By (L4), lambda(y) = 1/(1/w + beta) = w/(1 + beta w), and beta w = P_m^2/((n-1)F) <= 1/(n-1).
So lambda >= w - w/(n-1). Also F >= F(0) >= 2/(pi n) (see (E1)), so w <= pi/(n-1). Using Lemma 3 and
1 <= c <= n/(n-1):
    ||V K_y||^2 - lambda(y) <= (c^2 - 1) w + w/(n-1) + c^2 C_0/(2n(n-1))
                            <= (pi/(n-1)) ( (2n-1)/(n-1)^2 + 1/(n-1) ) + n C_0/(2(n-1)^3) <= B/n^2
with an absolute B, for n >= 3. Both sides are continuous in y, so this also holds at the nodes.
Corollary 2 then gives I(x) >= 2 - B/(2n) for n >= 3. For n <= 2 the bound is trivial once C >= 4.
So C = max(4, B/2) works. []

4. Classical estimates (x = cos theta, theta in [0,pi]).
(E1) Bounds on F.
     F is even. F' = 2x P_m'^2/(n(n-1)), so F increases in |x|.
     F(0) >= 2/(pi n). For n >= 3, F(0) <= 4/(pi m).
     F <= 1 on [-1,1].
     1/(4 pi) <= (1 + n sin th) F(cos th) <= 84/pi.
   Proof.
   - F' follows from the ODE: (1-x^2)P'' = 2xP' - n(n-1)P.
   - F(0): if m is even, F(0) = P_m(0)^2 = (binom(m,m/2)2^{-m})^2. If m is odd, F(0) = P_m'(0)^2/(n(n-1)) and
     P_m'(0) = m P_{m-1}(0) by (S1). Wallis (S5) gives both bounds.
   - F <= F(1) = 1 by monotonicity.
   - By symmetry let 0 < th <= pi/2. In theta, F = P^2 + P_th^2/(n(n-1)). With u as in (S2),
     sin(th) F = u^2 + (u' - (1/2)cot(th) u)^2/(n(n-1)). Let q = nu^2 + 1/(4 sin^2 th); it decreases on (0,pi/2].
   - Upper bound. S_u := u^2 + u'^2/q has S_u' = -q' u'^2/q^2 >= 0. So S_u(th) <= S_u(pi/2) <= F(0) <= 4/(pi m),
     because u(pi/2) = P_m(0), u'(pi/2) = -P_m'(0) and q(pi/2) = m^2 + m + 1/2 >= n(n-1).
     Then u^2 <= S_u and |u' - cot(th) u/2| <= sqrt(S_u)(nu + 1/sin th).
     If n sin th >= 1, then nu + 1/sin th <= 2n, so sin(th) F <= 7 S_u <= 42/(pi n), and
     (1 + n sin th) F <= 2n sin(th) F <= 84/pi. If n sin th < 1, then (1 + n sin th) F <= 2F <= 2.
   - Lower bound. T := q u^2 + u'^2 has T' = q' u^2 <= 0. So T(th) >= T(pi/2) >= n(n-1)F(0) >= 2(n-1)/pi.
     Suppose n sin th >= 1. Then cot^2 th <= n^2, and (a-b)^2 >= a^2/2 - b^2 gives
     sin(th) F >= u^2/2 + u'^2/(2n(n-1)) >= T/(2 max(q, n(n-1))) >= T/(4n^2) >= 1/(4 pi n), using q <= 2n^2.
     So (1 + n sin th) F >= 1/(4 pi).
     If n sin th < 1, then F(th) >= F(th*) >= 1/(4 pi), where sin th* = 1/n, because F decreases in theta on [0,pi/2]. []
(E2) Lipschitz bound. For al, be in [0,pi]: |w(cos al) - w(cos be)| <= C_2 (|al - be|/n + 1/n^2), with C_2 absolute.
   Proof. By (E1), w(cos th) <= 8 pi (1 + n sin th)/(n(n-1)). By (S1), F_th = -2cot(th) P_th^2/(n(n-1)), so
   |dw/dth| = w |F_th|/F <= 2|cot th| w.
   On [1/n, pi/2] we have 1/sin th <= pi n/2, so |dw/dth| <= 16 pi (pi/2 + 1)/(n-1).
   On [0, 1/n] we have 0 < w <= 16 pi/(n(n-1)).
   So for al, be in [0,pi/2] (with n >= 3, so 1/(n-1) <= 3/(2n) and 1/(n(n-1)) <= 3/(2n^2)):
   - both in [1/n, pi/2]: the difference is <= 24 pi (pi/2+1)|al-be|/n;
   - both in [0,1/n]: it is <= 24 pi/n^2;
   - al < 1/n <= be: go through 1/n and combine the two cases.
   This gives C_2 = 24 pi (pi/2+1) + 24 pi.
   General al, be: w(cos(pi-th)) = w(cos th), and if al <= pi/2 <= be then |al - (pi-be)| <= be - al.
   So the bound reduces to the case [0,pi/2]. []
(E3) omega(cos th)^2 = sin^2 th (1-x^2)P_m'^2 <= sin^2 th . n(n-1)F <= (84/pi)(n-1) sin th.
(E4) Node gaps. Let phi_k = arccos z_k, so pi = phi_1 > ... > phi_n = 0. Every gap between consecutive phi's
     lies in [sqrt2/n, 4 pi/n].
   Proof.
   - The interior phi's are the zeros of v from (S2), whose coefficient is <= nu^2. By (S3), interior gaps are
     >= pi/nu >= pi/n.
   - The largest zero xi of P_m' satisfies 1 - xi >= 1/(m-1)^2 (for n = 3, xi = 0). Indeed, by (S1) and (S5),
     |P_m''| <= (m-1)^2 P_m'(1), so P_m'(x) >= P_m'(1)(1 - (1-x)(m-1)^2) > 0 for 1 - x < (m-1)^{-2}.
     Hence phi_{n-1} >= sqrt(2(1-xi)) >= sqrt2/n. The same holds at pi by symmetry.
   - The zeros vt_1 < ... < vt_m of P_m(cos th) are zeros of u, whose coefficient is >= nu^2. By (S3),
     vt_1 <= pi/nu, vt_{i+1} - vt_i <= pi/nu and pi - vt_m <= pi/nu.
   - By Rolle, the interior phi's strictly interlace with the vt's. So every gap is < 2 pi/nu <= 4 pi/n. []
(D) For al, be in [0,pi]: |cos al - cos be| = 2|sin((al-be)/2)| sin((al+be)/2).
    This is >= (2/pi^2)|al - be| max(al~, be~), where al~ = min(al, pi - al).
    If al <= pi/2 <= be, then (al+be)/2 is in [pi/4, 3pi/4], so it is >= sqrt2 |al - be|/pi.

5. Proof of Lemma 4.
R(-y) = R(y), because the nodes are symmetric and w and omega^2 are even. So take y = cos th with
0 < th <= pi/2, and use sin th <= th. Note w_k = w(cos phi_k).
(i) Adjacent nodes: the nearest node angle on each side of th, at most 2 nodes.
    Here |phi_k - th| <= 4 pi/n. By the mean value theorem, omega(y)/(y - z_k) = omega'(xi) with |omega'(xi)| <= n^2
    by (L1) and |P_m| <= 1. By (E2), |w_k - w(y)| <= C_2(4 pi + 1)/n^2. So each term is <= C_2^2 (4 pi + 1)^2.
(ii) Non-adjacent nodes. Here |phi_k - th| >= sqrt2/n by (E4), so by (E2)
     |w_k - w(y)| <= C_2(1 + 1/sqrt2)|phi_k - th|/n.
   - If phi_k > pi/2: by (D) and (E3) the term is <= C' omega(y)^2/n^2 <= C'' sin(th)/n. There are at most n such
     terms, so they total <= C''.
   - If phi_k <= pi/2: by (D) and (E3) the term is <= C_6 th/(n max(th, phi_k)^2).
     Nodes with phi_k < th: there are at most n th/sqrt2 of them, because the nodes are sqrt2/n-separated and
     the one closest to th is adjacent. Each term is <= C_6/(n th), so they total <= C_6/sqrt2.
     Nodes with th < phi_k <= pi/2: the i-th of them (i >= 2, the first is adjacent) has phi_(i) >= th + (i-1)sqrt2/n.
     So they total <= C_6 (th/n) sum_{i>=1} (th + i sqrt2/n)^{-2} <= C_6 (th/n) . n/(sqrt2 th) = C_6/sqrt2.
Adding up, R(y) <= 2C_2^2(4 pi + 1)^2 + C'' + 2C_6/sqrt2 =: C_0. []
This completes the proof of the Theorem. There are no GAPs: every step is either proved above or is one of the
classical facts (S1)-(S6).

Numerical audit (scripts lag.py, verify.py, core.py, t7.py, t11.py in this folder).
- The identities (L3) and (L4), S <= 1, I(z) = 2 - 2/(2n-1), and the inequalities ||VK_y||^2 <= c^2 a and
  a - S^2/b <= R/(2n(n-1)) were checked to machine precision for 3 <= n <= 400.
- sup R = 8.2, 9.5, 9.7, 9.85 for n = 10, 50, 100, 1600.
- (1 + n sin th)F lies in [0.637, 1.72], n F(0) >= 2/pi, n * (min gap) >= 3.14 and n * (max gap) <= 4.72,
  all for n <= 1000.
- Over 200+ random, perturbed and optimised configurations (n = 8, 15, 30), Lemma 1 held every time.

STILL MISSING:
- Whether lim n(2 - min I) exists, and its value (about 1.094 numerically). The method gives
  limsup n(2 - min I) <= B/2. Numerically B/2 is about 2.4 with the Lobatto test operator. Proving a good
  explicit constant would need uniform asymptotics, in Bessel scaling near +-1, of sup_y n^2(||V_n K_y||^2 - lambda_n(y)).
- A better test operator, for example Q^{-1} for an asymptotically optimal configuration, should lower the
  constant. Getting the exact constant would need a matching analysis of the endpoint (Bessel-kernel) extremal problem.
