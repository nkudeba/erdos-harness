VERDICT: partial

RESULT: (B) New main bound (Theorem C, this follow-up): for every Boolean f of degree ≤ d,
  Σ_i f̂(i) ≤ ((√17−1)/4)·d + 0.63 + 2.5/d,   with (√17−1)/4 = 0.780776….
Numerically the exact certificate value U(d) is ≤ ((√17−1)/4)·d + 0.22 for every d ≤ 2000, and ≤ ((√17−1)/4)·d + 1.1·10^{-6} for 5 ≤ d ≤ 2000. This supersedes the earlier Theorem B: G(d) ≤ B(d) ≤ tanh(π/2)·d + 47 ≈ 0.917d, which stays proved and audited. The brief says nothing better than the trivial G(d) ≤ d was known. The bound is NOT o(d).
The constant is exactly optimal for univariate methods. Let V(d) be the largest P'(0) over degree-d polynomials P satisfying the first- and second-order Boolean bias inequalities H1, H2. Then lim V(d)/d = (√17−1)/4: upper bound by the certificate, lower bound by P = a_d·T_d with a_d → (√17−1)/4. The same limit holds with H_1,…,H_K added for any fixed K (proved), and with all orders k ≤ d at once (numerical, d ≤ 121). So no inequality of the H_k family can give o(d).
The ingredients are proved for all d:
- (H1) (1−t²)|P'(t)| ≤ d(1−P²);
- (H2) (1−t²)²|P''(t)| ≤ 2d(d−1)(1−P²);
- (H_k) (1−t²)^k|P^{(k)}(t)| ≤ 2^{k−1}·d!/(d−k)!·(1−P²);
- here P(t) = E_{μ_t}f = Σ_S f̂(S)t^{|S|}; H1 also has a multivariate ℓ^∞ form.
Barriers: bounded non-Boolean functions reach d (proved); H1 alone cannot go below (√3/2)d (proved); H1+H2, and H_1..H_K for any fixed K, cannot go below ((√17−1)/4 − o(1))·d (proved); all orders k ≤ d together cannot either (numerical, d ≤ 121). For monotone f the same univariate data cannot beat the known FHKL value (numerical).
(A) is NOT settled. I give a composition-stable strengthening A* that implies (A) with C = 1, a proved criterion that would refute (A), and an exact check of A* on all 7,828,354 monotone functions of ≤ 6 variables.

KEY IDEA: For Boolean f, D_S f takes values in 2^{1−|S|}ℤ, so |D_S f| ≤ 2^{|S|−1}(D_S f)². The k-th derivative of the bias curve P(t) = E_{μ_t}f is therefore bounded by a p-biased Fourier sum, which is ≤ C(d,k)·Var_t f = C(d,k)(1−P²) (inequalities H1, H2, H_k); bounded functions satisfy no such constraint. In the scaled picture P(s/d) = h(s), h has exponential type 1 and satisfies |h''| ≤ 2(1−h²). For type-1 functions there is an exact sampling identity h'(0) = Σ_k (−1)^k b_k[A·h(ψ_k) − h''(ψ_k)/2] at the points ψ_k = (k−1/2)π, with b_k > 0 equal to the sine coefficients of λ/(A+λ²/2); it is a 'Riesz interpolation formula divided by the symbol A + λ²/2'. Each term is maximized under |h''| ≤ 2(1−h²) at A/2, so h'(0) ≤ (1+A²/4)/(A+1/2), minimized at A = (√17−1)/2 with value (√17−1)/4. This matches the extremal h = ((√17−1)/4)·sin s, where H2 binds at the peaks. The finite-d version is the same identity for trigonometric polynomials P(cos θ); the curvature of the substitution costs only O(1).

PROOF:

Notation. μ_t is the product measure on {−1,1}^n with E x_i = t; σ² = 1 − t². P(t) = E_{μ_t}f = Σ_S f̂(S)t^{|S|} is a polynomial of degree ≤ deg f. D_i f(x) = (f(x^{i→1}) − f(x^{i→−1}))/2. Σ_i f̂(i) = P'(0). Flipping the signs of variables preserves degree and Booleanness, so G(d) is also the supremum of Σ_i |f̂(i)|.

Theorem H. Let f: {−1,1}^n → {−1,1} have degree ≤ d and t ∈ (−1,1). Then (1−t²)|P'(t)| ≤ (1−t²)Σ_i E_t|D_i f| ≤ d(1−P(t)²).
Proof.
1. ∂/∂t_i of E f under the product measure with means (t_1,…,t_n) is E[D_i f]. So P'(t) = Σ_i E_t[D_i f] and |P'(t)| ≤ Σ_i E_t|D_i f|.
2. D_i f ∈ {−1,0,1}, so |D_i f| = (D_i f)².
3. Write x_i = t + σφ_i, where the φ_S = Π_{i∈S}φ_i form an orthonormal basis for μ_t (p-biased Fourier basis), and f = Σ_S f̃(S)φ_S. This change of variables preserves degree, so f̃(S) = 0 for |S| > d. Then D_i f = ∂f/∂x_i = σ^{-1}Σ_{S∋i} f̃(S)φ_{S∖i}, so E_t[(D_i f)²] = σ^{-2}Σ_{S∋i} f̃(S)².
4. Summing over i: Σ_i E_t[(D_i f)²] = σ^{-2}Σ_S |S| f̃(S)² ≤ dσ^{-2}Σ_{S≠∅} f̃(S)² = dσ^{-2}Var_t(f) = dσ^{-2}(1 − P(t)²), using f² = 1. ∎
- Multivariate form: with means t_i ∈ (−1,1) and p(t) = E f, the same computation gives Σ_i (1−t_i²)|∂_i p(t)| ≤ d(1 − p(t)²). So W(u) = artanh p(tanh u_1,…,tanh u_n) is d-Lipschitz for the ℓ^∞ norm.
- Order k: D_S f takes values in 2^{1−k}ℤ, so |D_S f| ≤ 2^{k−1}(D_S f)². The same computation then gives (1−t²)^k|P^{(k)}(t)| ≤ 2^{k−1}·d!/(d−k)!·(1 − P(t)²).
- Checked by computer (checkH.py) for H1 and H2 on all 65,536 Boolean functions of 4 variables, on a grid of 2001 values of t: largest violation 3·10^{-16}, rounding only. H1 is attained (ratio 1.0003 on the grid, rounding).

Theorem H2 (second order, full proof). Let f: {−1,1}^n → {−1,1} have degree ≤ d and t ∈ (−1,1). Then
  (1−t²)²|P''(t)| ≤ (1−t²)²·2Σ_{i<j}E_t|D_iD_j f| ≤ 2d(d−1)(1 − P(t)²).
Proof.
1. Give coordinate i the mean t_i, and let p(t_1,…,t_n) = E f. By step 1 of Theorem H applied twice, ∂²p/∂t_i∂t_j = E[D_iD_j f] for i ≠ j, since D_i f does not depend on x_i. Also ∂²p/∂t_i² = 0, since p is affine in each t_i. With all t_i = t, the chain rule gives P''(t) = Σ_{i≠j}E_t[D_iD_j f] = 2Σ_{i<j}E_t[D_{ij} f], where D_{ij} = D_iD_j.
2. D_{ij}f(x) = [f(x^{i→1,j→1}) − f(x^{i→1,j→−1}) − f(x^{i→−1,j→1}) + f(x^{i→−1,j→−1})]/4. This is a signed sum of four values ±1 divided by 4, so it lies in {−1, −1/2, 0, 1/2, 1}. Every such v satisfies |v| ≤ 2v²: |±1/2| = 1/2 = 2·(1/4), and |±1| = 1 ≤ 2.
3. In the p-biased basis (x_i = t + σφ_i), D_{ij}f = ∂²f/∂x_i∂x_j = σ^{-2}Σ_{S⊇{i,j}} f̃(S)φ_{S∖{i,j}}. Hence E_t[(D_{ij}f)²] = σ^{-4}Σ_{S⊇{i,j}} f̃(S)².
4. Summing over pairs: Σ_{i<j}E_t[(D_{ij}f)²] = σ^{-4}Σ_S C(|S|,2) f̃(S)² ≤ σ^{-4}C(d,2)Σ_{S≠∅} f̃(S)² = σ^{-4}C(d,2)(1 − P(t)²), using f̃(S) = 0 for |S| > d and E_t f² = 1.
5. Therefore |P''(t)| ≤ 2Σ_{i<j}E_t|D_{ij}f| ≤ 4Σ_{i<j}E_t[(D_{ij}f)²] ≤ 4C(d,2)(1−P²)/σ⁴ = 2d(d−1)(1−P²)/(1−t²)². ∎
General k (same proof).
- D_S f = 2^{−k}Σ_{y∈{±1}^S}(Π_{i∈S} y_i)·f(x_S = y) is an even integer divided by 2^k, so it lies in 2^{1−k}ℤ ∩ [−1,1] and |D_S f| ≤ 2^{k−1}(D_S f)².
- P^{(k)}(t) = k!·Σ_{|S|=k}E_t[D_S f], and Σ_{|S|=k}E_t[(D_S f)²] = σ^{−2k}Σ_T C(|T|,k) f̃(T)² ≤ σ^{−2k}C(d,k)(1−P²).
- Hence (H_k): (1−t²)^k|P^{(k)}(t)| ≤ 2^{k−1}·d!/(d−k)!·(1−P(t)²).
(checkH.py: H1 and H2 hold on all 65,536 Boolean functions of 4 variables; the proof above covers all n and d.)

Corollary H'. If f is not constant, then |P(t)| < 1 on (−1,1), because every point has positive μ_t-mass. Since (1−t²)P'/(1−P²) = d(artanh P)/d(artanh t), for −1 < s < t < 1:
  |artanh P(t) − artanh P(s)| ≤ d·(artanh t − artanh s).

Lemma 1 (Lobatto differentiation weights). Let d be odd, η_k = cos(kπ/d) for k = 0..d, and σ_d = (−1)^{(d−1)/2}. Set w_0 = w_d = 1/(2d) and w_k = 1/(dη_k²) for 1 ≤ k ≤ d−1. Then every polynomial P of degree ≤ d satisfies P'(0) = σ_d·Σ_k (−1)^k w_k P(η_k). Moreover Σ_k (−1)^k w_k = 0 and Σ_k w_k = d.
Proof.
1. The nodes are the zeros of ω(t) = (t²−1)T_d'(t), up to a constant c. Lagrange interpolation is exact for degree ≤ d, so P'(0) = Σ_k ℓ_k'(0)P(η_k) with ℓ_k = ω/((t−η_k)ω'(η_k)).
2. For odd d, T_d' is even, so ω is even and ω'(0) = 0. No node equals 0. Hence ℓ_k'(0) = −ω(0)/(η_k²ω'(η_k)).
3. At an interior node, T_d'(η_k) = 0. The Chebyshev equation (1−t²)T'' − tT' + d²T = 0 then gives ω'(η_k) = c(η_k²−1)T_d''(η_k) = c·d²(−1)^k.
4. At the endpoints, T_d'(±1) = d² (d odd), so ω'(1) = 2cd² and ω'(−1) = −2cd².
5. ω(0) = −cT_d'(0) = −c·d·σ_d.
6. Hence ℓ_k'(0) = σ_d(−1)^k/(dη_k²) for interior k, and ℓ_0'(0) = σ_d/(2d), ℓ_d'(0) = −σ_d/(2d) = σ_d(−1)^d/(2d).
7. Σ_k ℓ_k(t) ≡ 1 gives Σ_k ℓ_k'(0) = 0, which is Σ(−1)^k w_k = 0. Σ_k (−1)^k ℓ_k = T_d gives Σ_k w_k = σ_d T_d'(0) = d. ∎
(nodes_check.py checks all of this in 30-digit arithmetic for d = 3..31.)

Lemma 2. If D ∈ (0,∞] and α + β ≤ D, then tanh α + tanh β ≤ 2tanh(D/2).
Proof. Let s = α + β. Then tanh α + tanh β = 2sinh s/(cosh s + cosh(α−β)). If s ≤ 0 this is ≤ 0. If s > 0 it is ≤ 2sinh s/(cosh s + 1) = 2tanh(s/2) ≤ 2tanh(D/2). ∎

Lemma 3. Let λ_k = Σ_{j=0}^k (−1)^{k−j}w_j for 0 ≤ k ≤ d−1, and λ_{−1} = λ_d = 0. Then w_k = λ_{k−1} + λ_k for 0 ≤ k ≤ d, every λ_k ≥ 0, and Σ_k 2λ_k = d.
Proof.
1. The recursion λ_k = w_k − λ_{k−1} gives w_k = λ_{k−1} + λ_k for k ≤ d−1. For k = d, w_d = λ_{d−1} is equivalent to Σ_j (−1)^j w_j = 0, which is Lemma 1.
2. The w_j are symmetric (w_j = w_{d−j}) and strictly increase for 0 ≤ j ≤ (d−1)/2; w_0 = 1/(2d) < w_1.
3. For k ≤ (d−1)/2, λ_k = (w_k − w_{k−1}) + (w_{k−2} − w_{k−3}) + … ≥ 0.
4. For k ≥ (d+1)/2, step 1 gives λ_k = (w_{k+1} − w_{k+2}) + … ≥ 0, since w decreases there.
5. Summing w_k = λ_{k−1} + λ_k over k gives Σ_k 2λ_k = Σ_k w_k = d. ∎

Theorem B. Let d be odd and f Boolean with deg f ≤ d. Define D_k = d·(artanh η_k − artanh η_{k+1}) for 0 ≤ k ≤ d−1, so D_0 = D_{d−1} = ∞. Then
  Σ_i f̂(i) ≤ B(d) := Σ_{k=0}^{d−1} 2λ_k·tanh(D_k/2) = d − Σ_k 2λ_k(1 − tanh(D_k/2)).
For even d, apply the same argument on the (d+1)-node grid with Lipschitz constant d. The result is B(d) ≤ B(d+1), where B(d+1) is the odd-d bound.
Proof.
1. If f is constant, Σ = 0. Otherwise let a_k = σ_d(−1)^k P(η_k) ∈ [−1,1].
2. By Lemmas 1 and 3, Σ_i f̂(i) = P'(0) = Σ_k w_k a_k = Σ_{k=0}^{d−1} λ_k(a_k + a_{k+1}).
3. Interior edge (1 ≤ k ≤ d−2): artanh a_k + artanh a_{k+1} = σ_d(−1)^k[artanh P(η_k) − artanh P(η_{k+1})] ≤ D_k by Corollary H'. Lemma 2 gives a_k + a_{k+1} ≤ 2tanh(D_k/2).
4. Boundary edges: a_k + a_{k+1} ≤ 2 = 2tanh(∞).
5. Multiply step 3 or 4 by λ_k ≥ 0 and sum.
6. Even d: P also has degree ≤ d+1, and Theorem H holds with constant d < d+1. The hyperbolic lengths are scaled by d instead of d+1, and tanh is increasing, so the bound is ≤ B(d+1). ∎
Since the central λ is > 0 and the central D_k is finite, B(d) < d for every odd d ≥ 3.

Proposition (asymptotics). B(d) ≤ tanh(π/2)·d + 46 for odd d, so G(d) ≤ tanh(π/2)·d + 47 for all d.
Proof.
1. Put θ = kπ/d. d/dθ artanh(cos θ) = −1/sin θ, so D_k = d∫_{θ_k}^{θ_{k+1}} dθ/sin θ = π + d∫(1/sin θ − 1)dθ ≥ π.
2. tanh(D/2) − tanh(π/2) ≤ min((D−π)/2, 1 − tanh(π/2)), and 1 − tanh(π/2) < 0.083.
3. Let ψ = |θ − π/2|. The nodes sit at ψ = (j − 1/2)π/d. Then η² = sin²ψ, so w = 1/(d sin²ψ) ≤ d/(4(j−1/2)²), using sin x ≥ 2x/π.
4. λ_k is an alternating sum of a monotone sequence, so it is at most the weight of the inner node of its edge.
5. For ψ ≤ 1, 1/cos ψ − 1 ≤ ψ², so on an edge with outer distance ψ_out ≤ 1, (D−π)/2 ≤ πψ_out²/2.
6. Central edge (ψ ≤ π/(2d), λ ≤ d): excess ≤ 2d·(π/2)(π/(2d))² = π³/(4d) ≤ 0.6 for d ≥ 13.
7. Edge j ≥ 1 with (j+1/2)π/d ≤ 1: excess ≤ [d/(2(j−1/2)²)]·[π³(j+1/2)²/(2d²)] ≤ 9π³/(4d). There are ≤ 2d/π such edges, total ≤ 9π²/2 < 44.5.
8. Remaining edges, with j > J ≈ d/π: excess ≤ 2·(d/2)·0.083·Σ_{j>J}(j−1/2)^{-2} ≤ 0.083·d/(J − 1/2) ≤ 0.6 for d ≥ 13.
9. Total ≤ 44.42 + 0.6 + 0.6 < 46 for odd d ≥ 13. For d < 13 the trivial bound d is smaller.
10. Even d: G(d) ≤ B(d+1) ≤ tanh(π/2)(d+1) + 46. ∎
(Bscan.py computes B(d) for every 3 ≤ d ≤ 10001. The true excess is ≤ 0.779, and B(d)/d decreases monotonically along odd d: 0.9444, 0.9347, 0.9303, … → 0.91715.)

Theorem C (follow-up; supersedes Theorem B). Let A = (√17−1)/2 and a = A/2 = (√17−1)/4 = 0.7807764…; note A² + A − 4 = 0. For every Boolean f with deg f ≤ d:
  Σ_i f̂(i) ≤ U(d) ≤ a·d + 0.6226 + 2.479/d.
Step 1 (multipliers).
- Let g(λ) = λ/(A + λ²/2) on [0,1], ω_k = (k − 1/2)π, b_k = (−1)^{k+1}∫_0^1 g(λ)sin(ω_kλ)dλ for k ≥ 1, and b_{1−k} := b_k. Put ψ_k = (k − 1/2)π for all k ∈ ℤ.
- Lemma C1.
  (i) b_k = [g'(1) − (−1)^{k+1}J_k]/ω_k², where J_k = ∫_0^1 g''(λ)sin(ω_kλ)dλ = ω_k^{-1}∫_0^1 g'''(λ)cos(ω_kλ)dλ.
  (ii) 0 < b_k ≤ 1/(A·ω_k²) for every k.
  (iii) Σ_{k∈ℤ} b_k = 1/(A + 1/2).
  (iv) For every λ ∈ [−1,1], Σ_{k∈ℤ}(−1)^{k+1}b_k(A + λ²/2)e^{iλψ_k} = iλ, absolutely convergent.
- Proof.
  1. (i): integrate by parts twice, using g(0) = 0, g''(0) = 0 (g is odd), cos ω_k = 0 and sin ω_k = (−1)^{k+1}.
  2. (ii): g'' = −λ(3A − λ²/2)/(A + λ²/2)³ ≤ 0 on [0,1], and g'(1) = (A − 1/2)/(A + 1/2)² = 0.24978.
  3. k = 1: sin(ω_1λ) ≥ 0 on [0,1], so J_1 ≤ 0 and b_1 ≥ g'(1)/ω_1² > 0.
  4. k ≥ 2: |J_k| ≤ ∫_0^1|g'''|/ω_k ≤ 0.5785/(3π/2) < 0.123 < g'(1), so b_k > 0. (∫_0^1|g'''| = 0.57840 by 30-digit quadrature; only < 1.17 is needed.)
  5. Upper bound: |J_k| ≤ ∫_0^1|g''| = g'(0) − g'(1), so b_k ≤ g'(0)/ω_k² = 1/(Aω_k²).
  6. (iii), (iv): {sin(ω_kλ)}_{k≥1} is a complete orthogonal system on [0,1] (eigenfunctions of −u'' with u(0) = u'(1) = 0), each with squared norm 1/2. So the sine coefficients of g are 2(−1)^{k+1}b_k.
  7. By (ii) these coefficients are absolutely summable, so the series converges uniformly to g on [0,1], and by oddness on [−1,1].
  8. Pairing k with 1 − k gives Σ_{k∈ℤ}(−1)^{k+1}b_k e^{iλψ_k} = 2iΣ_{k≥1}(−1)^{k+1}b_k sin(ω_kλ) = i·g(λ). Multiplying by A + λ²/2 gives (iv).
  9. At λ = 1: g(1) = 2Σ_{k≥1}b_k = Σ_{k∈ℤ}b_k, which is (iii). ∎
Step 2 (exact identity). For every real trigonometric polynomial Q of degree ≤ d and every θ0,
  Q'(θ0) = d·Σ_{k∈ℤ}(−1)^{k+1}b_k[A·Q(θ0 + ψ_k/d) − Q''(θ0 + ψ_k/d)/(2d²)].   (★)
- Proof: both sides are linear in Q. For Q = e^{inθ} with |n| ≤ d, put λ = n/d ∈ [−1,1]. The right side is d·e^{inθ0}·Σ_k(−1)^{k+1}b_k(A + λ²/2)e^{iλψ_k} = d·e^{inθ0}·iλ = Q'(θ0) by (iv). ∎
- (cert_identity_check.py confirms (★) on random trigonometric polynomials up to the truncation error.)
Step 3 (pointwise constraint from H1, H2).
- Let Q(θ) = P(cos θ), where P = P_f has degree ≤ d. Then Q'' = sin²θ·P''(cos θ) − cos θ·P'(cos θ).
- At t = cos θ with sin θ ≠ 0 and u = P(t):
  - H2 gives sin²θ|P''| ≤ 2d(d−1)(1−u²)/sin²θ;
  - H1 gives |cos θ·P'| ≤ d|cos θ|(1−u²)/sin²θ.
- So |Q''(θ)|/(2d²) ≤ ρ(θ)(1−u²) with ρ(θ) = (2(d−1) + |cos θ|)/(2d sin²θ).
- Bernstein (|Q| ≤ 1) gives |Q''|/(2d²) ≤ 1/2.
- Hence each term satisfies (−1)^k b_k[A·Q(θ_k) − Q''(θ_k)/(2d²)] ≤ b_k·Ψ(ρ(θ_k)), where Ψ(ρ) := max_{0≤v≤1}[A·v + min(ρ(1−v²), 1/2)], and Ψ(∞) := A + 1/2 where sin θ = 0.
Step 4. Take θ0 = π/2 and θ_k = π/2 + ψ_k/d. Since P'(0) = −Q'(π/2), (★) gives
  Σ_i f̂(i) = P'(0) = d·Σ_k(−1)^k b_k[A·Q(θ_k) − Q''(θ_k)/(2d²)] ≤ U(d) := d·Σ_{k∈ℤ} b_k·Ψ(ρ(θ_k)).
Step 5 (explicit constant).
1. Let Φ* := max_v[Av + (1−v²)] = 1 + A²/4 (attained at v = a). By (iii), Φ*·Σ_k b_k = (1 + A²/4)/(A + 1/2) = a, using A² + A − 4 = 0.
2. Ψ(ρ) ≤ A + 1/2 = Φ* + E∞ with E∞ = 0.451941.
3. Ψ(ρ) ≤ max_v[Av + ρ(1−v²)] ≤ Φ* + (ρ − 1)_+, because 1 − v² ≤ 1.
4. ρ(θ_k) ≤ 1/cos²(ψ_k/d), so (ρ − 1)_+ ≤ tan²(ψ_k/d) when |ψ_k|/d < π/2.
5. Let x0 = arctan√E∞ = 0.591869. On [0, x0], tan²x ≤ 1.290122·x². Using b_k ≤ 1/(Aω_k²):
   U(d) − a·d ≤ 2d·Σ_{k≥1}(1/(Aω_k²))·min(tan²(ω_k/d), E∞)
   ≤ (2·1.290122/A)·(x0/π + 1/(2d)) + (2E∞/A)·(1/(πx0) + 1/(x0²d))   [split at ω_k = x0·d; for ω > X, Σ 1/ω_k² ≤ 1/X² + 1/(πX)]
   = 0.6226 + 2.479/d. ∎
Optimality (the limit of the H1+H2 program).
- For odd d, let a_d be the positive root of 2(1−1/d)(1−a²) = a(1 + 1/(2d)); a_d → a.
- Then P = a_dT_d satisfies H1 (Barrier 1, since a_d ≤ √3/2) and H2.
  - Indeed (1−t²)²T_d'' = (1−t²)(tT_d' − d²T_d) = d·t·sin θ·sin dθ − d²·sin²θ·cos dθ, whose absolute value is ≤ d/2 + d²y with y = |cos dθ|.
  - H2 then needs a(1/(2d) + y) ≤ 2(1−1/d)(1 − a²y²), and the worst case is y = 1.
- So V(d) ≥ a_d·d, while V(d) ≤ U(d) ≤ ad + O(1). Hence V(d)/d → (√17−1)/4 exactly. (Even d: use T_{d−1}.)
- Numerically (univar_opt.py), V(11), V(21), V(41) = 0.7725d, 0.7765d, 0.7787d, against U(d)/d = 0.77828, 0.77860, 0.77936. At d = 41, U − V = 0.026.
- H1 enters Theorem C only through the lower-order term cos θ·P'. The binding constraint is H2 at the peaks of the extremal, where P = ±a and P' = 0.

Barrier 1 (proved). P = aT_d with a = √3/2 and d odd satisfies |P| ≤ 1 and Theorem H on [−1,1], and P'(0) = (√3/2)d.
Proof. With t = cos θ, (1−t²)|T_d'(t)| = d·sin θ·|sin dθ| ≤ d·y, where y = |sin dθ|. It suffices that a·y ≤ 1 − a²(1−y²), i.e. a²y² − ay + 1 − a² ≥ 0 for y ∈ [0,1]. The discriminant a² − 4a²(1−a²) is ≤ 0 iff a² ≤ 3/4. ∎
So no argument that uses only P together with first-order Theorem H can go below 0.866d. Numerically, the optimum of that univariate program is 0.8682d at d = 41, decreasing with d (univar_opt.py). Adding the second-order inequality H2 lowers the univariate optimum to exactly (√17−1)/4·d + O(1) (Theorem C and its optimality paragraph). Without Booleanness, the bounded degree-d function T_d((x_1+…+x_n)/n) has Σ f̂(i) → d as n → ∞. So o(d) must use Booleanness in a genuinely multivariate way.

Higher-order family H_k (follow-up question 3).
- What it is: H_k, (1−t²)^k|P^{(k)}| ≤ 2^{k−1}·d!/(d−k)!·(1−P²), proved above for all k ≤ d. In the scaled limit P(s/d) = h(s) it reads |h^{(k)}| ≤ 2^{k−1}(1−h²).
- Fixed K, proved: for every fixed K, the univariate program with H_1,…,H_K has limit exactly (√17−1)/4.
  - The upper bound is Theorem C.
  - Lower bound: P = a_dT_d. For 3 ≤ k ≤ K, write (1−t²)^kP^{(k)} = Σ_{j≤k} c_{k,j}(θ)Q^{(j)}(θ). Here the c_{k,j} are trigonometric polynomials independent of d (recursion c_{k+1,j} = −(sin θ·c_{k,j}' − 2k·cos θ·c_{k,j}) − sin θ·c_{k,j−1}), with c_{k,k} = (−1)^k sin^kθ.
  - With Bernstein |Q^{(j)}| ≤ d^j this gives |(1−t²)^kP^{(k)}| ≤ a(d^k + C_kd^{k−1}).
  - The right side of H_k is ≥ 2^{k−1}(d−k+1)^k(1 − a²) ≥ (1.56 − o(1))·d^k > a·d^k(1 + o(1)).
- All orders k ≤ d at once:
  - Proved: for P = aT_d, the top order H_d forces a ≤ (√5−1)/2 + o(1). P^{(d)} is the constant 2^{d−1}d!, and at the Lobatto node η = sin(π/(2d)) nearest 0, H_d reads a(1−η²)^d ≤ 1 − a².
  - Numerical: lowering the degree by 2 removes this. P = aT_{d−2} satisfies every H_k, k = 1..d, with largest a = 0.7950, 0.7902, 0.7865, 0.7856 at d = 41, 61, 101, 121. The binding constraint is always k = 2, and P'(0)/d = 0.7562, 0.7643, 0.7709, 0.7726, increasing toward 0.7808 (hk_family.py in float; spot-checked with 60-digit arithmetic at d = 41, 61 in hk_mp_check.py; float breaks down beyond d ≈ 140).
- Conclusion: the whole H_k family is exhausted at (√17−1)/4, so it cannot give o(d). Any proof of o(d) must use information that the bias polynomial along one direction does not carry: multivariate structure, sign patterns, or joint granularity.

Barrier 2 (numerical, monotone). For monotone f, P' ≥ 0. The maximum of P'(0) over monotone polynomials with |P| ≤ 1 equals 2·max(K_k(0,0), K'_{k−1}(0,0)) (Lukács + Christoffel functions), ≈ d/π in the Σ f̂(i) normalization: 0.3729d, 0.3490d, 0.3339d, 0.3203d at d = 11, 21, 41, 321. With H1 and H2 added the optimum does not move at all (mono_univar.py). So the bias polynomial plus Theorem H cannot improve the known monotone bound; (A) needs multivariate structure.
- Normalization note: klurman_check.py builds a bounded monotone degree-41 function on 2000 bits with Σ f̂(i) = 12.73 > 41/(2π) ≈ 6.5. So the brief's FHKL value "d/(2π)" must be stated for a {0,1}-valued normalization; in Σ f̂(i) for ±1-valued functions it is d/π.

Toward (A): proved facts plus a conjecture.
- Write Θ_f(t) = (1−t²)P_f'(t)²/(1−P_f(t)²).
- Conjecture A*: for every monotone Boolean f, Θ_f(t) ≤ deg f for all t ∈ (−1,1). Equivalently, arcsin P_f is √(deg f)-Lipschitz in arcsin t; in Fisher-information terms, the bias is informative at most like deg f independent coordinates.
- (a) A* at t = 0 gives I[f] ≤ √(deg f·Var f) ≤ √(deg f), i.e. (A) with C = 1.
- (b) For disjoint-block composition, Θ_{f∘g}(t) = Θ_f(P_g(t))·Θ_g(t) and deg(f∘g) ≤ deg f·deg g. So A* is closed under composition, as (A) itself is not obviously.
- (c) By Theorem H, A* holds at every t with P_f'(t) ≤ 1, because Θ = P'·[(1−t²)P'/(1−P²)] ≤ P'·d ≤ d (P' ≥ 0 for monotone f).
- (d) A* is sharp: equality for dictators, and Θ_{AND_k}(t) → k as t → 1 (OR_k as t → −1).
- (e) Refutation criterion (proved). Suppose a monotone g has an interior fixed point P_g(t*) = t*, t* ∈ (−1,1), with λ = P_g'(t*) and λ² > deg g. Then (A) fails.
  - Let C = max|P_g''| on [−1,1], fix η > 0 small with (λ − Cη)² > deg g, and let λ' = λ + Cη.
  - Construction: F = g^{∘k} applied to disjoint copies of a monotone threshold h of m binary-weighted uniform bits, where m = O(k log λ' + log(1/η)), chosen so that |P_h(0) − t*| ≤ ηλ'^{-k}.
  - By induction the orbit s_j = P_g^{∘j}(P_h(0)) satisfies |s_j − t*| ≤ ηλ'^{j−k} ≤ η for j ≤ k, so every factor P_g'(s_j) ≥ λ − Cη.
  - E_t F = P_g^{∘k}(P_h(t)), so Σ F̂(i) = (P_g^{∘k})'(P_h(0))·I[h] ≥ (λ − Cη)^k·(1 − P_h(0)²) by Poincaré, while deg F ≤ (deg g)^k·m.
  - Hence Σ F̂(i)/√(deg F) → ∞ as k → ∞.
  - The same argument works for anti-fixed points P_g(t*) = −t*, using the dual g ↦ −g(−x) on alternate levels.
  - Any composition-based counterexample to (A) must violate A* somewhere.
- GAP: A* itself is unproved. I found no route that gives even I[f] = O(d^{1−ε}) for monotone f.

COMPUTATION: all scripts are in this folder; numpy and mpmath only (scipy is not installed).
- mono6.py: all 7,828,354 monotone functions on ≤ 6 variables. Max I over each degree d = 1..6 is 1, 1, 1.5, 1.5, 1.875, 1.875. I ≤ √deg everywhere; equality only for the dictator; next best Maj3 at 0.866√deg.
- mono6_pbiased.py: all 563 distinct (bias profile, degree) pairs. A* holds on a fine grid of t. Max Θ/deg is 1 only for the dictator, → 1 for AND_k/OR_k at the ends, otherwise ≤ 0.75 (Maj3).
- fixedpoint6.py: at all bias fixed points (and anti-fixed points), λ²/deg ≤ 0.764 (AND2 at the golden-ratio point) except the dictator. So criterion (e) never fires on ≤ 6 variables.
- mono_dt.py: optimal average-case decision-tree depth for the 1,286,924 monotone 6-variable functions with deg < #relevant variables. Max (avg depth)/deg = 0.917, so the O'Donnell–Servedio route to (A) with C = 1 is consistent there. Worst-case depth can exceed deg (4 vs 3).
- mono_relvars.py, decode.py: minimum degree versus number of relevant variables (3→3, 4→3, 5→4, 6→4), with extremal examples decoded.
- designs.py: block-containment functions of the Fano plane, AG(2,3), PG(2,3) and K5-triangles all have full degree and I²/deg ≤ 0.554.
- checkH.py: Theorem H and H2 on all Boolean functions of 4 variables (no violation).
- nodes_check.py: Lemma 1 in high precision, d = 3..31.
- auditB.py: the whole chain of Theorem B on all 65,536 functions of 4 variables (interpolation identity to 10^{-15}, every edge inequality holds).
- Bbound.py, Bscan.py: B(d) exactly (mpmath) and for all d ≤ 10001; λ_k ≥ 0 and the consistency check pass.
- chain_bound.py: simpler central-pair bound ≈ 0.9328d.
- univar_opt.py, mono_univar.py, christoffel.py, turnaround.py: the barrier programs above (log-barrier Newton).
- deg2cells.py, partition_search.py, cond_mean_test.py: small OpenAI-style partition searches (retained variance/D = 1 in every small case) and a conditional-mean lemma check.

- cert_bk.py (mpmath, 30 digits): b_k for k ≤ 400; min b_kω_k² = 0.2113 > 0; ∫|g'''| = 0.57840; Σ b_k matches 1/(A+1/2) = 0.4850713; the certificate constant equals (√17−1)/4 = 0.780776406404415.
- cert_U.py, cert_U_all.py: U(d) for every 1 ≤ d ≤ 2000 and for d up to 10001 (b_k by Gauss–Legendre, agreeing with mpmath to 10^{-9}; tail beyond k = 3000 bounded by (g'(1) + I3/ω)/ω²).
  - max_d (U(d) − a·d) = 0.2192, at d = 1.
  - U(d) − a·d ≤ 1.1·10^{-6} for 5 ≤ d ≤ 2000, and < 0 for 6 ≤ d ≤ 10001 among the values computed.
  - U/d = 0.79175, 0.77828, 0.77936, 0.78012, 0.78077 at d = 3, 11, 41, 101, 10001.
- cert_identity_check.py: identity (★) on random trigonometric polynomials of degree 3..12 (agreement to the 10^{-5} truncation error).
- hk_family.py, hk_mp_check.py: the all-orders H_k witnesses above.

STILL MISSING:
- (B): G(d) = o(d). Theorem C, at (√17−1)/4·d + O(1), is the exact limit of every method that uses only the bias polynomial together with the Boolean derivative inequalities H_k. So o(d) needs genuinely multivariate input. Candidates: the ℓ^∞ form of H1 along non-constant sign patterns, sign information lost in |E D_S f| ≤ E|D_S f|, or the granularity f̂(S) ∈ 2^{1−d}ℤ used jointly across directions. No Boolean f is known whose bias polynomial is close to a·T_d with a = Θ(1); deciding whether one exists would settle (B) in one direction or show the univariate barrier is real.
- (A): a proof of A* (or of average decision-tree depth ≤ C·deg for monotone f), or a monotone g with a bias fixed point where λ² > deg g. None exists on ≤ 6 variables.
