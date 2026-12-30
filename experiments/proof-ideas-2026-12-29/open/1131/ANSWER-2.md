VERDICT: partial

RESULT:
Notation: nodes -1 <= x_1 < ... < x_n <= 1, l_k the Lagrange basis, I(x) = ∫_{-1}^{1} Σ_k l_k^2.
K_n(s,t) = Σ_{m<n} p_m(s)p_m(t) (p_m = orthonormal Legendre), λ_n(t) = 1/K_n(t,t) (Christoffel function).
s_1 < ... < s_{n-1} are the zeros of P_{n-1}, w_i their Gauss weights (Σ w_i = 2).

PROVED (rigorous, every step below):

(A) Lower bound in terms of a matching defect ("Theorem B").
Let D(x) = max_{T>=0} ( #{i : |s_i| <= T} - #{k : |x_k| <= T} )^+ (the Hall deficiency of the bipartite
graph s_i ~ x_k iff |x_k| <= |s_i|). Order the s_i by |s_i| and let σ_ℓ be the zero at which the running
deficiency first reaches ℓ (ℓ = 1..D). Then for every n >= 3 and every configuration x
    I(x) >= Σ_k λ_n(x_k) >= (1 - 1/n) (2 - Σ_{ℓ=1}^{D} w(σ_ℓ)) + 2(D+1)/n^2
         >= (1 - 1/n) (2 - D·π(n-1)/(n-2)^2) + 2(D+1)/n^2  =  2 - (2 + πD)/n + O((1+D)/n^2).
In particular, if D(x) <= 1, which holds for every configuration interlacing with the zeros of P_{n-1}
(x_i <= s_i <= x_{i+1}), then
    I(x) >= 2 - (2+π)/n - O(1/n^2).
So the conjectured order 2 - C/n holds, with explicit C = 2 + πD + o(1), on the class of configurations
with bounded deficiency D. That is the sharp order, and better than the ESVV lower bound
2 - O((log n)^2/n) whenever D = o((log n)^2). It does NOT prove min I >= 2 - C/n, because I could not
show that a minimizer has bounded D (see GAP).

(B) Structure of minimizers. A minimizer exists, and every minimizer has x_1 = -1 and x_n = 1. At a
minimizer, ∂I/∂x_j = 0 for 1 < j < n and ∂I/∂x_n = -(2 - I)/2 (exact first-order relation; by symmetry
also ∂I/∂x_1 = (2 - I)/2).

(C) Exact identities. (i) If ω (monic, degree n) is orthogonal to P_{n-3}, then
I = 2 + (∫ x^{n-2} ω) Σ_k 1/ω'(x_k)^2. (ii) Hence every "order-1 quasi-orthogonal" node set
(zeros of P_n + a P_{n-1}, including Gauss and both Radau sets) has I = 2 exactly.
(iii) Christoffel and Sonin identities: K_n(x,x) = ½[n^2 P_{n-1}^2 + (1-x^2) P_{n-1}'^2], and
λ_n(x) >= (1 - 1/n) λ_n(y) whenever |x| <= |y| <= 1 (almost-monotonicity), and λ_m(0) <= π/(m-1).

NUMERICAL (not proved; numpy only, double precision, Newton's method with exact gradient and
finite-difference Hessian):
 - c_n := n(2 - min I_n): n=3: 1.2, 10: 1.1084096, 20: 1.0995305, 50: 1.0959065, 100: 1.0949884,
   200: 1.0945851, 300: 1.0944591. Fits c + a/n + b/n^2 + ... give c = 1.0942198 ± 2e-6
   (a ≈ 0.069, b ≈ 0.77). Adding a (log n)/n term gives coefficient ≈ -0.0005, so there is no sign of
   a log term. This supports the limit c = lim n(2 - min I) existing, with c ≈ 1.09422.
 - Global optimality checks: unconstrained multistart (30 random starts, no symmetry imposed,
   endpoints free) for n = 5, 7, 9, 12 finds the same symmetric optimum containing ±1. With endpoints
   fixed, the Hessian in the interior variables is positive definite at the optimum (n = 10, 20, 50; min
   eigenvalue ≈ 4.6-4.9). The relation ∂I/∂x_n = (I-2)/2 from (B) holds to all digits.
 - Every computed minimizer (all n <= 300) interlaces with the zeros of P_{n-1}, so D = 1 and (A)
   applies to it. For the minimizer, (A) gives n(2 - bound) ≈ 5.1, against the true 1.094.
 - NEW candidate for the extremal constant: the explicit nodes {±1} ∪ {zeros of P^{(α,α)}_{n-2}}
   (Gegenbauer/Jacobi) give n(2 - I) -> c_J(α), with
     c_J(1) = 1 exactly (Lobatto), c_J(5/4) = 1.094219807 (fit over n up to 900),
     c_J(3/2) = 1.0000000, c_J(2) = 0.0000000, c_J(3/4) = c_J(7/4) = 0.685424,
     c_J(1.2) = c_J(1.3) = 1.0905382, c_J(1.1) = c_J(1.4) = 1.0608301, c_J(0.9) = c_J(1.6) = 0.904952.
   So c_J is (numerically) symmetric under α ↔ 5/2 - α and maximal at α = 5/4. Its maximum equals the
   optimal constant: n^2 (I_Jacobi(5/4) - min I) ≈ 0.0048, 0.0044, 0.0043 at n = 100, 200, 300, so the two
   agree to O(1/n^2). Conjecture: c = c_J(5/4) = 1.0942198..., attained to first order by
   ±1 ∪ zeros of P^{(5/4,5/4)}_{n-2}. I did not find a closed form for c_J(α). The fits
   tried (polynomials in (α-½)(2-α) plus sin 2πα) leave residuals around 1e-5.
   The true optimum is close to this family but not exactly in it: N·θ_k ≈ 0, 4.144, 7.360, 10.532, ...
   versus Bessel zeros j_{5/4,k} = 4.165, 7.373, 10.541, ...
 - Deficiency experiments, minimizing I under constraints that force D >= 2:
   - One node pinned at the largest zero of P_{n-1}, so one extra node is pushed into the last cell:
     the best I is 2 - 0.61/n (n=40) and 2 - 0.85/n (n=80). So "D >= 2 ⇒ I >= 2" is false, but these are
     worse than the optimum.
   - Two extra nodes beyond the largest zero (D = 3): I ≈ 20 (n=40) and I ≈ 6.7 (n=80).
   - Deeper crowding (three nodes beyond the largest zero): I - 2 ~ 1e5 where the optimizer stopped (not fully converged).
   This is consistent with the minimizer having D = 1, but it is not a proof.

KEY IDEA:
Each ||l_k||^2 is at least the Christoffel number λ_n(x_k), because l_k(x_k) = 1. So I >= Σ λ_n(x_k), and
the problem becomes comparing Σ λ_n(x_k) with the Gauss sum Σ w_i = 2 of order n-1, where w_i = λ_n(s_i)
at the zeros s_i of P_{n-1}. Sonin's function shows λ_n is, up to a factor 1 - 1/n, non-increasing in |x|.
Hence any matching of zeros s_i to nodes x_k with |x_k| <= |s_i| loses only a factor (1 - 1/n) on the
matched weights, and a maximum matching (Hall/König) leaves D unmatched zeros, each of weight
<= π/n. This gives 2 - (2 + πD)/n. What remains is to show that configurations with large D,
meaning nodes crowded toward the edges with holes in the bulk, pay for it in the off-diagonal part of
the Gram matrix.

PROOF:

0. Matrix form. Let V = [p_m(x_k)]_{k,m=0..n-1} (invertible because the nodes are distinct) and
W = V^{-1}. Then l_k = Σ_m W_{mk} p_m, since Σ_m V_{jm} W_{mk} = δ_{jk}. By orthonormality,
||l_k||^2 = Σ_m W_{mk}^2, so I = ||W||_F^2 = tr((V V^T)^{-1}) = tr(K^{-1}) with K = [K_n(x_j,x_k)].

1. Christoffel bound. For t in [-1,1], λ_n(t) := min{ ∫ q^2 : q ∈ P_{n-1}, q(t) = 1 } = 1/K_n(t,t).
Proof: write q = Σ c_m p_m. Then q(t) = Σ c_m p_m(t) = 1, and Cauchy-Schwarz gives
1 <= (Σ c_m^2)(Σ p_m(t)^2) = ||q||^2 K_n(t,t), with equality for q = K_n(·,t)/K_n(t,t).
Since l_k ∈ P_{n-1} and l_k(x_k) = 1, ||l_k||^2 >= λ_n(x_k). Summing: I >= Σ_k λ_n(x_k).   (1)

2. Formula for K_n(x,x). With p_m = sqrt((2m+1)/2) P_m and recurrence coefficient
a_n = n/sqrt(4n^2-1), the confluent Christoffel-Darboux formula gives
K_n(x,x) = a_n (p_n' p_{n-1} - p_{n-1}' p_n) = (n/2)(P_n' P_{n-1} - P_{n-1}' P_n).
Two standard Legendre identities: P_n' = x P_{n-1}' + n P_{n-1}, and (1-x^2) P_{n-1}' = n(x P_{n-1} - P_n),
i.e. P_n = x P_{n-1} - (1-x^2) P_{n-1}'/n. Substituting:
P_n' P_{n-1} - P_{n-1}' P_n = n P_{n-1}^2 + (1-x^2) P_{n-1}'^2/n. Hence
   K_n(x,x) = ½ [ n^2 P_{n-1}(x)^2 + (1-x^2) P_{n-1}'(x)^2 ].                       (2)
(Checked numerically to 1e-13.) Also K_n(x,x) <= K_n(1,1) = Σ_{m<n}(2m+1)/2 = n^2/2, because |P_m| <= 1.
So λ_n(x) >= 2/n^2 on [-1,1].                                                         (3)

3. Sonin. Let m = n-1 >= 1 and S(x) = P_m^2 + (1-x^2) P_m'^2/(m(m+1)). Using the Legendre equation
(1-x^2)P_m'' = 2x P_m' - m(m+1) P_m:
S' = 2 P_m P_m' + [ -2x P_m'^2 + 2 P_m'(2x P_m' - m(m+1) P_m) ]/(m(m+1)) = 2x P_m'^2/(m(m+1)).
So S is even and non-decreasing in |x|. From (2), K_n = ½[(m+1)^2 P_m^2 + (1-x^2) P_m'^2], hence
   (m(m+1)/2) S <= K_n <= ((m+1)^2/2) S.
For |x| <= |y|: K_n(x,x) <= ((m+1)^2/2) S(x) <= ((m+1)^2/2) S(y) <= ((m+1)/m) K_n(y,y), i.e.
   λ_n(x) >= (1 - 1/n) λ_n(y)   whenever |x| <= |y| <= 1.                           (4)

4. Gauss weights. At a zero s_i of P_{n-1}, p_{n-1}(s_i) = 0, so K_n(s_i,s_i) = K_{n-1}(s_i,s_i), and
λ_n(s_i) = λ_{n-1}(s_i) = w_i, the (n-1)-point Gauss-Legendre weight. Σ w_i = 2.        (5)
Bound on max w_i: let c_k = binom(2k,k)/4^k = |P_{2k}(0)|. Since c_{k+1}/c_k = (2k+1)/(2k+2), the sequence
a_k = (2k+1) c_k^2 satisfies a_{k+1}/a_k = (2k+1)(2k+3)/(2k+2)^2 < 1, and a_k -> 2/π (Wallis).
So c_k^2 >= 2/(π(2k+1)). Apply (2) at x = 0 with n replaced by m:
 - m odd (m-1 = 2k): K_m(0,0) >= ½ m^2 c_k^2 >= m^2/(π m) = m/π.
 - m even (m-1 = 2k+1): P_{m-1}(0) = 0, P_{m-1}'(0) = (2k+1) P_{2k}(0), so
   K_m(0,0) = ½ (m-1)^2 c_k^2 >= (m-1)/π.
In both cases λ_m(0) <= π/(m-1). By (4) (with n replaced by m, x = 0),
λ_m(y) <= (m/(m-1)) λ_m(0) <= π m/(m-1)^2 for all y. With m = n-1 and (5):
   max_i w_i <= Λ := π(n-1)/(n-2)^2   (n >= 3).                                       (6)
(Numerically λ_m(0)(m-1)/π and max w·(m-1)^2/(πm) are < 1 for every m tested, approaching 1.)

5. Matching. Build the bipartite graph G with s_i ~ x_k iff |x_k| <= |s_i|. Neighbourhoods are nested:
N({s_i : i ∈ S}) = {k : |x_k| <= max_{i∈S}|s_i|}. So Hall's deficiency is
D = max_T (#{i : |s_i| <= T} - #{k : |x_k| <= T})^+, and by König/Hall a maximum matching has
n-1-D edges.
Explicit matching: list the s_i by increasing |s_i| (ties in any order) and greedily match each s to an
unused node with |x| <= |s|, if one exists. Let δ_j = j - cnt_j, with cnt_j = #{k : |x_k| <= |s_(j)|},
and let u_j be the number of unmatched among the first j. The j-th zero is unmatched iff
cnt_j - (j-1-u_{j-1}) <= 0, i.e. iff δ_j >= u_{j-1} + 1. Since δ_j - δ_{j-1} <= 1, induction gives
u_j = max(0, max_{i<=j} δ_i). So the unmatched zeros are exactly σ_1, ..., σ_D, the first indices
where the running maximum of δ reaches 1, ..., D. In particular the matching has the maximum size n-1-D.
For each matched pair (s_i, x_k), (4) and (5) give λ_n(x_k) >= (1-1/n) w_i. The n - (n-1-D) = D+1
unmatched nodes each have λ_n >= 2/n^2 by (3). Summing and using (1):
   I >= Σ_k λ_n(x_k) >= (1 - 1/n)(2 - Σ_{ℓ<=D} w(σ_ℓ)) + 2(D+1)/n^2,
and by (6), Σ_{ℓ<=D} w(σ_ℓ) <= DΛ. This proves (A).
Interlacing ⇒ D <= 1: if r zeros lie in [-T,T], they are consecutive, s_a < ... < s_{a+r-1}, and
x_{a+1}, ..., x_{a+r-1} lie in [s_a, s_{a+r-1}] ⊂ [-T,T]. So #{|x| <= T} >= r-1.
With D = 1: (1-1/n)(2 - π(n-1)/(n-2)^2) + 4/n^2 = 2 - (2+π)/n - O(1/n^2).
(Sanity check: 2398 random/adversarial configurations plus 900 random interlacing ones,
n up to 300; no violation of I >= Σλ >= bound.)

6. Existence of a minimizer, and ±1 are nodes. If x_j - x_k -> 0 (j ≠ k), then since l_k(x_k) = 1 and
l_k(x_j) = 0, the mean value theorem gives ||l_k'||_∞ >= 1/|x_j - x_k|. Markov's inequality gives
||l_k'||_∞ <= (n-1)^2 ||l_k||_∞, and ||q||_∞ <= sqrt(K_n(1,1)) ||q||_2 = (n/√2)||q||_2 on P_{n-1}
(Cauchy-Schwarz as in step 1). Hence ||l_k||_2^2 -> ∞. So {I <= 2} is a compact set of configurations
with distinct nodes. It is non-empty: Gauss nodes give I = 2 by (C)(ii). I is continuous there, so a
minimizer exists, and min I <= 2.
Suppose a minimizer has x_n < 1. For 1 <= s <= 2/(1+x_n), put x(s) = -1 + s(x+1). Its Lagrange basis is
l_k(-1 + (t+1)/s), so with L = Σ l_k^2,
I(s) = s ∫_{-1}^{-1+2/s} L(u) du, and I'(1) = I - 2L(1).
For t > x_n, l_n(t) = Π_{j<n} (t-x_j)/(x_n-x_j) > 1, so L(1) > 1. Since I <= 2, I'(1) < 0, which
contradicts minimality. Hence x_n = 1, and by reflection x_1 = -1.
First-order relation: the same computation gives, for any configuration,
Σ_j (x_j + 1) ∂_j I = I - 2L(1). At a minimizer, ∂_j I = 0 for interior j (x_j is an interior point of the
feasible set), x_1 + 1 = 0, x_n + 1 = 2, and L(1) = 1 because x_n = 1 is a node (l_k(1) = δ_{kn}).
So 2 ∂_n I = I - 2, i.e. ∂_n I = -(2 - I)/2. This proves (B).

7. Quasi-orthogonal formula, proving (C)(i),(ii). Let ω = Π(x - x_k) with ω ⊥ P_{n-3}. Let w_k be the
interpolatory weights, exact on P_{n-1}, so Σ w_k = 2. For j, k, write l_j l_k = qω + r with
deg r <= n-1 and deg q <= n-2. The leading coefficient of q equals that of l_j l_k, which is
1/(ω'(x_j)ω'(x_k)). By orthogonality ∫ qω = (lead q) ∫ x^{n-2} ω =: μ/(ω'(x_j)ω'(x_k)), and
∫ r = Σ_i w_i r(x_i) = Σ_i w_i l_j(x_i) l_k(x_i) = w_j δ_{jk}.
So ⟨l_j, l_k⟩ = w_j δ_{jk} + μ/(ω'(x_j)ω'(x_k)), and I = 2 + μ Σ_k ω'(x_k)^{-2}.
If ω ⊥ P_{n-2} (order-1 quasi-orthogonal: Gauss, Radau, any P_n + aP_{n-1} with real zeros in [-1,1]),
then μ = 0 and I = 2.
(Lobatto nodes give I = 2 - 2/(2n-1), the known ESVV upper bound; I checked this numerically and did
not re-derive it.)

GAP 1 (the main one): bounded deficiency of (near-)minimizers. To conclude min I >= 2 - C/n from (A),
one needs either
  (a) some minimizer has D(x) <= D_0 for an absolute constant D_0, or more generally the refined loss
      Σ_ℓ w(σ_ℓ) <= C'/n; or
  (b) a "crowding lemma": if Σ_ℓ w(σ_ℓ) > C'/n, then I(x) >= 2 - C/n through the off-diagonal Gram terms,
      which the Christoffel bound (1) discards.
Neither is proved. Numerically (a) holds with D = 1 for every minimizer computed (n <= 300), and the
constrained experiments support (b). But "D >= 2 ⇒ I >= 2" is FALSE (one extra node in the last cell
costs only ~0.6/n-0.85/n of the deficit), so (b) must be quantitative. A natural route: the exact
per-node identity ||l_k||^2 = λ_n(x_k)/(1 - R_k^2), where R_k is the multiple correlation of K(·,x_k)
with the other kernels in the K-inner product, together with potential-theoretic control of R_k for
nodes in over-crowded regions.
GAP 2: interlacing of minimizers with the zeros of P_{n-1}. Observed for all n <= 300, unproved.
It would imply (a) with D_0 = 1, and hence min I_n >= 2 - (2+π)/n - O(1/n^2).
GAP 3: existence of lim n(2 - min I) and its value. This is supported only by numerics
(c ≈ 1.0942198, conjecturally c_J(5/4)).

STILL MISSING:
1. A proof that some minimizer, or any configuration with I <= 2 - C/n for a large C, has bounded
   Hall deficiency D(x) relative to the zeros of P_{n-1}, or interlaces with them. Equivalently, a
   crowding lemma showing that holes in the bulk force excess in the off-diagonal part of the Gram matrix
   G = K^{-1}. With that, Theorem B gives min I >= 2 - (2+πD_0+o(1))/n, which settles the open
   statement.
2. To get the exact constant: an asymptotic analysis of I for nodes ±1 ∪ zeros of P^{(α,α)}_{n-2}
   (Jacobi/Bessel asymptotics), giving a closed form for c_J(α) (numerically symmetric in α ↔ 5/2 - α,
   maximal at α = 5/4 with value 1.0942198), plus a proof that the optimum is asymptotically in this
   family. Also a closed form for c ≈ 1.0942198.
3. Theorem B loses a constant factor: n(2 - bound) ≈ 5.1 at the optimum, versus the true 1.094. A sharp
   constant would need the off-diagonal Gram contribution, not only the diagonal Christoffel bound.

Files (all in this folder): core.py (I, gradient, Gauss/Lobatto nodes), opt.py (Newton optimizer,
opt_nodes_*.npy), thmb.py (Theorem B bound and checks), jac2.py/jac3.py/jac4.py/cfit.py (Jacobi family),
t12.py-t15.py (Hessian, multistart, constrained deficiency, bound sanity checks).
