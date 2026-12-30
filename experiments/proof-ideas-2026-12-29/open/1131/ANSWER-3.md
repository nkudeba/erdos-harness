VERDICT: partial

RESULT:
Notation. n >= 2, P_m = Legendre polynomials, p_m = sqrt((2m+1)/2) P_m (orthonormal on [-1,1]),
K_n(x,y) = sum_{m<n} p_m(x) p_m(y), lambda_n(x) = 1/K_n(x,x) (Christoffel function).
Write p_{n-1}(x) + i p_n(x) = rho(x) e^{i phi(x)}, rho > 0, phi continuous (the Christoffel-Darboux phase).
phi is strictly increasing on R, with limits L_- < L_+ at -inf/+inf and L_+ - L_- = n*pi.
Put Psi(t) = (phi(t) - L_-)/pi, which increases from 0 to n. For nodes x_1 < ... < x_n in [-1,1] put
Psi_k = Psi(x_k) and define the total phase compression
      T_c(x) = sum_{k=1}^{n-1} max(0, 1 - (Psi_{k+1} - Psi_k)).
T_c = 0 exactly when every gap [x_k, x_{k+1}] contains a zero of every quasi-orthogonal polynomial
p_n cos(a) - p_{n-1} sin(a) ("pi-separated" node systems).

THEOREM (proved). For every n >= 2 and every system of n distinct nodes in [-1,1]:
   I(x) >= sum_k lambda_n(x_k) = 2 - Int_R lambda_n'(t) (N_x(t) - Psi(t)) dt
        >= 2 - (4/n) * osc_R(N_x - Psi)
        >= 2 - 8 (1 - beta_n/pi + T_c(x)) / n ,
where N_x(t) = #{k : x_k <= t} and beta_n = arctan sqrt((2n-1)/(2n+1)), which lies in [pi/6, pi/4).
In particular I(x) >= 2 - 8(1+T_c(x))/n always, and for every pi-separated system
   I(x) >= 2 - 8(1 - beta_n/pi)/n >= 2 - 20/(3n)   (and the constant 8(1 - beta_n/pi) tends to 6).
The theorem rests on three exact identities about Legendre polynomials. These are proved below; they may be classical,
but no source was available:
   (A) K_n(x,x) = (1/2) [ n^2 P_{n-1}(x)^2 + (1-x^2) P_{n-1}'(x)^2 ],
   (B) d/dx K_n(x,x) = P_{n-1}'(x) P_n'(x),
   (C) the total variation of lambda_n over R is exactly 8/n.
Also: sum_k lambda_n(x_k) = 2 - 2/n exactly at the n Gauss-Lobatto nodes.

Comparison with what is known. ESVV (1994) prove 2 - O((log n)^2/n) <= min I for all systems. Our bound has the conjectured
order 2 - C/n with explicit C (C = 8, or about 6), but it is proved only for systems with bounded phase compression T_c.
That class contains the Lobatto/Fekete system. It also contains every numerical minimizer we computed: n = 3..20, with
multiple random starts at n = 5, 8, 12, 16 all converging to the same configuration, plus locally optimized systems at
n = 30, 40, 50, 60. All of these have T_c = 0. The general bound I >= 2 - 8(1+T_c)/n is unconditional, but it is useful only
while T_c = O(1). We did NOT prove the open statement (min I >= 2 - C/n for all systems). What is missing is a proof that
minimizers, or any system with I < 2 - C/n, have T_c = O(1).

KEY IDEA:
Each Lagrange function l_k competes in the extremal problem that defines the Christoffel function, so I >= sum_k lambda_n(x_k),
with equality for every quasi-orthogonal node system (zeros of p_n cos a - p_{n-1} sin a), where the sum is exactly 2.
Averaging this "sum = 2" identity over the angle a turns 2 into the integral of lambda_n against the CD phase measure dphi/pi.
Then 2 - sum_k lambda_n(x_k) becomes the integral of lambda_n' against the discrepancy between the node counting function and
phi/pi, which is at most (1/2) TV(lambda_n) * osc(discrepancy). The new closed form (A), with K_n' = P_{n-1}'P_n', places all
extrema of lambda_n at the zeros of P_{n-1}' and P_n'. The extreme values are Gauss-Lobatto weights, which add up exactly,
so TV(lambda_n) = 8/n. The discrepancy is bounded by 2 + 2T_c, which gives the O(1/n) bound whenever the phase compression is bounded.

PROOF.
Throughout, n >= 2, and k_m > 0 denotes the leading coefficient of p_m. Set a_n = k_{n-1}/k_n > 0.

Step 0 (I as a trace). Let V_{km} = p_m(x_k) (k = 1..n, m = 0..n-1). Then l_k = sum_m (V^{-1})_{mk} p_m, so
Int l_j l_k = (V^{-T} V^{-1})_{jk} = ((V V^T)^{-1})_{jk}. Hence the Gram matrix of the l_k is K^{-1} with K_{jk} = K_n(x_j,x_k),
and I = tr K^{-1} = sum_k ||l_k||^2.

Step 1 (I >= sum lambda_n). The Christoffel function satisfies lambda_n(y) = min{ ||q||^2 : q in P_{n-1}, q(y) = 1 },
attained by q = K_n(.,y)/K_n(y,y). (This follows from Cauchy-Schwarz with the reproducing property q(y) = <q, K_n(.,y)>.)
Since l_k is in P_{n-1} and l_k(x_k) = 1, we get ||l_k||^2 >= lambda_n(x_k). Summing gives I >= sum_k lambda_n(x_k).

Step 2 (phase). By Christoffel-Darboux, K_n(x,y) = a_n (p_n(x)p_{n-1}(y) - p_{n-1}(x)p_n(y))/(x-y) and
K_n(x,x) = a_n (p_n' p_{n-1} - p_{n-1}' p_n)(x) > 0. Since p_{n-1} and p_n have no common zero, rho > 0 and phi is smooth with
phi' = (p_{n-1} p_n' - p_n p_{n-1}')/rho^2 = K_n(x,x)/(a_n rho^2) > 0. As x -> +-inf, p_n/p_{n-1} -> +-inf, so phi has limits
L_+- that are congruent to pi/2 mod pi. phi is strictly monotone and crosses the levels j*pi (zeros of p_n) exactly n times,
so L_+ - L_- = n*pi. Also p_n(x)p_{n-1}(y) - p_{n-1}(x)p_n(y) = rho_x rho_y sin(phi_x - phi_y), so
K_n(x,y) = a_n rho_x rho_y sin(phi(x) - phi(y))/(x-y).
Quasi-orthogonal polynomials: Q_a = p_n cos a - p_{n-1} sin a = rho sin(phi - a). Its real zeros are exactly the points with
phi = a (mod pi). If a is not congruent to pi/2 (mod pi), there are n of them, since phi sweeps an open interval of length
n*pi whose endpoints are congruent to pi/2.

Step 3 (sum of lambda_n over a quasi-orthogonal node set equals 2). Let a not be congruent to pi/2 and let z_1..z_n be the
zeros of Q_a. For i != j, sin(phi(z_i) - phi(z_j)) = 0, so K_n(z_i,z_j) = 0. Hence the Lagrange functions are
l_i = K_n(., z_i)/K_n(z_i,z_i). Since sum_i l_i = 1 and Int K_n(t, z_i) dt = 1 (reproducing the constant 1, which lies in P_{n-1}):
   2 = Int_{-1}^{1} sum_i l_i = sum_i lambda_n(z_i).
(The same computation gives I(z) = sum_i lambda_n(z_i)^2 K_n(z_i,z_i) = 2 whenever all z_i lie in [-1,1]. The algebraic
identity sum_i lambda_n(z_i) = 2 needs no such condition.)

Step 4 (averaging). Substitute u = phi(t), split (L_-, L_+) into n intervals of length pi, and write u = L_- + v + j*pi:
   Int_R lambda_n(t) phi'(t) dt = Int_0^pi sum_{j=0}^{n-1} lambda_n(phi^{-1}(L_- + v + j*pi)) dv.
For each v in (0, pi), the n points phi^{-1}(L_- + v + j*pi) are exactly the zeros of Q_a with a = L_- + v, and this a is not
congruent to pi/2. By Step 3 the inner sum is 2. Hence Int_R lambda_n dPsi = 2, where Psi = (phi - L_-)/pi.

Step 5 (discrepancy identity). Let F = N_x - Psi. F is bounded, of bounded variation, and F(+-inf) = 0. Then
sum_k lambda_n(x_k) - 2 = Int_R lambda_n dN_x - Int_R lambda_n dPsi = Int_R lambda_n dF.
Integrate by parts on [-R, R] and let R -> inf. The boundary terms vanish, because lambda_n(t) -> 0 (K_n(t,t) is a polynomial
of degree 2n-2 >= 2 with positive leading coefficient) and F is bounded. lambda_n' is integrable (Step 7). So
   sum_k lambda_n(x_k) = 2 - Int_R lambda_n'(t) F(t) dt.
Since Int_R lambda_n' = 0, we may replace F by F - c with c = (sup F + inf F)/2, which gives
   |sum_k lambda_n(x_k) - 2| <= (1/2) osc_R(F) * TV_R(lambda_n).

Step 6 (closed form (A) and derivative (B)). Let E_n = (1/2)[n^2 P_{n-1}^2 + (1-x^2) P_{n-1}'^2]. Then E_1 = 1/2 = K_1(x,x).
Use the classical identities (1-x^2)P_n' = n(P_{n-1} - x P_n) and (1-x^2)P_{n-1}' = n(x P_{n-1} - P_n). With them,
(1-x^2)(P_n'^2 - P_{n-1}'^2) = n^2[(P_{n-1} - xP_n)^2 - (xP_{n-1} - P_n)^2]/(1-x^2) = n^2(P_{n-1}^2 - P_n^2). Hence
2(E_{n+1} - E_n) = (n+1)^2 P_n^2 - n^2 P_{n-1}^2 + n^2(P_{n-1}^2 - P_n^2) = (2n+1) P_n^2 = 2 p_n^2.
So E_n = sum_{m<n} p_m^2 = K_n(x,x) by induction. This is a polynomial identity, so it holds for all x.
Differentiate, and use the Legendre equation (1-x^2)P_{n-1}'' = 2x P_{n-1}' - n(n-1) P_{n-1} together with
P_n' = x P_{n-1}' + n P_{n-1}:
   E_n' = n^2 P_{n-1}P_{n-1}' - x P_{n-1}'^2 + P_{n-1}'(2x P_{n-1}' - n(n-1)P_{n-1}) = P_{n-1}'(n P_{n-1} + x P_{n-1}') = P_{n-1}' P_n'.
(Both identities were also checked symbolically in sympy for n <= 12; see verify1.py.)

Step 7 (TV(lambda_n) = 8/n). The derivatives P_n' and P_{n-1}' are consecutive orthogonal polynomials (Jacobi (1,1)). So
their zeros y_1 < ... < y_{n-1} (of P_n') and z_1 < ... < z_{n-2} (of P_{n-1}') are simple, lie in (-1,1) and strictly
interlace: y_1 < z_1 < y_2 < ... < z_{n-2} < y_{n-1}. By (B), K = K_n(x,x) has exactly these 2n-3 simple critical points.
K' has odd degree and positive leading coefficient, so K decreases on (-inf, y_1). Hence the y_i are the local minima of K
and the z_j are its local maxima. lambda_n = 1/K therefore rises from 0 (at -inf) to local maxima at the y_i, with local
minima at the z_j, and returns to 0 at +inf, so TV_R(lambda_n) = 2 sum_i lambda_n(y_i) - 2 sum_j lambda_n(z_j).
Values: at z_j, P_{n-1}' = 0, so lambda_n(z_j) = 2/(n^2 P_{n-1}(z_j)^2). At y_i, the two identities of Step 6 give
P_{n-1}(y_i) = y_i P_n(y_i) and P_{n-1}'(y_i) = -n P_n(y_i), so 2K(y_i) = n^2 P_n(y_i)^2 (y_i^2 + 1 - y_i^2) and
lambda_n(y_i) = 2/(n^2 P_n(y_i)^2).
Gauss-Lobatto with N nodes has interior nodes at the zeros of P_{N-1}', with weights 2/(N(N-1)P_{N-1}^2), and endpoint
weights 2/(N(N-1)). The weights sum to 2.
- N = n+1: sum_i 2/(n(n+1)P_n(y_i)^2) = 2 - 4/(n(n+1)), so sum_i lambda_n(y_i) = 2(n+1)/n - 4/n^2.
- N = n:   sum_j 2/(n(n-1)P_{n-1}(z_j)^2) = 2 - 4/(n(n-1)), so sum_j lambda_n(z_j) = 2(n-1)/n - 4/n^2.
Hence TV_R(lambda_n) = 2[2(n+1)/n - 2(n-1)/n] = 8/n exactly. (Numerically n * TV = 8.00000 for n = 3..160.)
By-product: K(+-1) = n^2/2 by (A), so at the n Lobatto nodes sum_k lambda_n(x_k) = 2(n-1)/n - 4/n^2 + 4/n^2 = 2 - 2/n.

Step 8 (bounding the discrepancy). Let Psi_k = Psi(x_k) and alpha_k = k - Psi_k. Psi is increasing and continuous, so:
- on [x_k, x_{k+1}), F = k - Psi(t) decreases from alpha_k to alpha_{k+1} - 1;
- on (-inf, x_1), F lies in (-Psi_1, 0);
- on [x_n, inf), F lies in (0, alpha_n].
Hence sup F = max(0, max_k alpha_k) and inf F = min(0, min_k alpha_k - 1).
The values at +-1: phi has no zero of p_n or p_{n-1} on (-inf, -1]. Also tan phi(-1) = p_n(-1)/p_{n-1}(-1) = -s_n/s_{n-1}
with s_m = sqrt((2m+1)/2). Since tan(L_- + d) = -cot d, we get Psi(-1) = beta_n/pi. By the symmetry
p_m(-x) = (-1)^m p_m(x), phi(-x) = C - phi(x), so n - Psi(1) = beta_n/pi.
Since all nodes lie in [-1,1], alpha_1 = 1 - Psi_1 <= 1 - beta_n/pi and alpha_n = n - Psi_n >= beta_n/pi.
Also alpha_{k+1} - alpha_k = 1 - (Psi_{k+1} - Psi_k), so for j < k, alpha_k - alpha_j <= sum_i max(0, alpha_{i+1} - alpha_i) <= T_c.
Therefore max_k alpha_k <= alpha_1 + T_c <= 1 - beta_n/pi + T_c, and min_k alpha_k >= alpha_n - T_c >= beta_n/pi - T_c. So
   osc_R F <= 2(1 - beta_n/pi + T_c) <= 2 + 2T_c.

Step 9 (conclusion). Steps 1, 5, 7 and 8 give
   I(x) >= sum_k lambda_n(x_k) >= 2 - (1/2)(8/n) osc F >= 2 - 8(1 - beta_n/pi + T_c)/n.
For pi-separated systems T_c = 0. Since beta_n >= arctan(1/sqrt 3) = pi/6, we have 8(1 - beta_n/pi) <= 20/3.
Equivalence of T_c = 0 with pi-separation: phi increases by at least pi on [x_k, x_{k+1}] exactly when its image contains a
point congruent to a (mod pi) for every a, i.e. exactly when every Q_a has a zero there (Step 2). QED for the Theorem.
(verify2.py tested every inequality in the chain on 1200 random and perturbed systems, n = 6..40: no violations.
verify3.py independently computed the phase on R (up to |x| = 6), for n = 6, 9, 14, 20, and confirmed:
(L_+ - L_-)/pi = n; Psi(-1) = n - Psi(1) = beta_n/pi; Int lambda_n dPsi = 2.000000; the identity of Step 5 to about 1e-5;
and osc F <= 2(1 - beta_n/pi + T_c) on random systems.)

GAP (the open problem itself): we could not show that every system with I(x) < 2 - C/n has T_c(x) = O(1).
Without that, the Theorem does not give min I >= 2 - C/n unconditionally.

STILL MISSING:
1. A compression penalty. Note I - sum_k lambda_n(x_k) = sum_k lambda_n(x_k)((C^{-1})_{kk} - 1) >= 0, where C is the
   normalized kernel matrix C_{jk} = K_n(x_j,x_k)/sqrt(K_n(x_j,x_j)K_n(x_k,x_k)). By Step 2 its off-diagonal entries are
   driven by sin(phi_j - phi_k), so compressed phase gaps create correlations. To finish, one needs this correlation excess
   to beat the possible gain -Int lambda_n' F. The cleanest sufficient statement would be
   I(x) >= 2 - C/n for every x with T_c(x) >= T_0 (a fixed constant), proved directly.
   Alternatively, one could prove a localized version of Step 5: bound Int lambda_n' F by the local variation of lambda_n
   times the local discrepancy, then show that accumulated local discrepancy is penalized by the correlation term.
   Heuristically, a single small compression d of one gap gains only O(d/n^2) but costs about d^2/n. The difficulty is
   coherent large-scale density deformations. Crude Landau/Markov-type estimates for those appear to lose log factors,
   which is presumably the source of the log^2 in ESVV.
2. Sharper constants. The TV bound is not tight: for Lobatto, osc F is about 1.5, so the bound gives 2 - 6/n, while the true
   value of sum lambda_n is 2 - 2/n and I = 2 - 2/(2n-1). Getting the limit constant c (about 1.094) would need the
   second-order (correlation) term, not just sum lambda_n.
Numerical evidence for the missing step: every computed minimizer has x_1 = -1, x_n = 1 and T_c = 0. The minimum phase gap
is 1 + O(1/n) in units of pi: 1.0888 (n=5), 1.0403 (8), 1.0229 (12), 1.0159 (16), 1.0056 (40), 1.0044 (50), 1.0036 (60).
The values n(2 - I) are 1.1370 (5), 1.1142 (8), 1.1051 (12), 1.1014 (16), 1.0995 (20), 1.0964 (40), 1.0959 (50) and
1.0956 (60), consistent with c of about 1.094. The n = 40..60 runs started from Lobatto and stopped after 3000 iterations,
so they are upper bounds for min I.
So the conjecture "minimizers are pi-separated" is numerically solid, and the Theorem would turn it into
min I >= 2 - 8(1 - beta_n/pi)/n >= 2 - 20/(3n).
