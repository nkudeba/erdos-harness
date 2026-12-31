VERDICT: partial. I proved the barrier: the natural multivariate convex relaxation has a linear optimum, and so does the Shor SDP of Booleanity. I found no bound c·d on G(d) with c < 0.70, and no o(d).

RESULT

1. **Theorem 1 (multivariate convex relaxation = univariate relaxation; proved).**
   - Let M(d) be the supremum of L(f) = Σ_i f̂(i) over real multilinear f of degree ≤ d, in any number of variables, subject to:
     - (B) |f| ≤ 1 on the cube;
     - (H) the line form of every H_k, at every product measure (each coordinate may have its own bias, and directions are arbitrary);
     - (G) Σ_S |f̂_ρ(S)| ≤ 2^{d−1} for every restriction ρ (fixing, flipping or identifying variables). Line restrictions are then also bounded by 2^{d−1} on the complex unit disk.
   - All of these constraints hold for Boolean f of degree ≤ d, and each one is convex in f.
   - Then M(d) = U₁(d) exactly. Here U₁(d) is the univariate relaxation (|P| ≤ 1, H_k, Σ_k|W_k| ≤ 2^{d−1}) with strict slack, taken in the closure.
   - Bounds:
     - Upper: M(d) ≤ 0.727269d + 1.39 for all d, and limsup M(d)/d ≤ 0.71328 (cgs3 and cgs2 apply unchanged).
     - Lower, proved: for each fixed K, M_K(d) ≥ (βA(β) − o(1))·d with β = ln2/ln(1+√2). Here βA(β) = 0.67418…, and M_K is M with H_1..H_K only.
     - Lower, all orders, numerical in floats: M(41) ≥ 0.6895·41 and M(21) ≥ 0.6822·21.
     - LP estimates of the optimum: 0.6905d at d = 41, against 0.6951d for the disk version.
   - So the multivariate convex relaxation is linear, about 0.69d. The only gain it offers over the univariate disk program is about 0.005d.
2. **Theorem 2 (Shor SDP of f² = 1; proved).**
   - The degree-2 (Shor) relaxation of Booleanity has value exactly d − o(1) for odd d, taking the supremum over n. Equivalently: f is the first coordinate of a unit-vector-valued map of degree d.
   - Witness: F(x) = (T_d(x̄), (x_i − x̄)U_{d−1}(x̄)/√n)_i. By the Pell identity T² + (1−y²)U² = 1 and the cube identity (1/n)Σ(x_i − x̄)² = 1 − x̄², |F(x)| = 1 exactly.
   - Adding all of Theorem 1's constraints to the SDP still leaves a value ≥ M(d).
3. **Remark 3 (spectral inequalities cost only a constant).**
   - F = ε·lift + (1−ε)·x₁ satisfies every convex constraint above. It also satisfies Talagrand's inequality whenever its constant C_T > 1 + 2ln(1/(1−ε)), and it trivially satisfies KKL and level-1. Its L is ≥ ε(0.674 − o(1))d.
   - Hypercontractivity holds for all real functions, so it adds nothing.
4. **Consequence.** A bound c·d with c below about 0.69, or o(d), must use a non-convex property. The two candidates:
   - exact integrality of individual coefficients, f̂(S) ∈ 2^{1−d}ℤ. This forces ≤ 4^{d−1} nonzero coefficients, so ≤ d·4^{d−1} relevant variables, which kills every lift;
   - f² = 1 used beyond degree-2 SOS.

   Small-n evidence that exact granularity is the strong ingredient (MILP):
   - d = 3: granular optimum = Boolean optimum = 3/2 for n ≤ 10, while the bounded LP rises to 1.75, 1.8, 1.8, 2.0 at n = 7..10.
   - d = 4: granular 7/4 against LP 1.8 at n = 8, 9.
5. **Side facts.**
   - G(4) ≥ 7/4: an explicit Boolean function on 7 variables, degree 4, mean −1/8, exactly verified. From n ≤ 4 the value was 3/2.
   - NAE₃ = (1 − x₁x₂ − x₁x₃ − x₂x₃)/2 refutes the natural strengthening I(f) ≤ d(1 − |Ef|): it has I = 3/2 > 1 = d(1 − |Ef|).
   - NAE₃ is also exactly H2-tight at a peak (P(0) = ½, P'(0) = 0, |P''(0)| = 3 = 2d(d−1)(1−P²)). So no sign-aware sharpening of H2 at peaks can hold.

KEY IDEA

- **Symmetrization.** The univariate data of f equals that of its symmetrization: P_f = P_{f_sym}, where f_sym is the average of f over coordinate permutations. f_sym is a bounded symmetric function, and asymptotically it is a lift q(x̄).
- **Why the relaxation collapses.** A lift satisfies every multivariate constraint of restriction type exactly when q satisfies the univariate version. Two exact facts make this work:
  - (i) **Schwarz–Pick for affine self-maps of [−1,1].** If |α| + |β| ≤ 1, then (1−s²)|α| ≤ 1 − (αs+β)². A line restriction of a lift at any product measure is q(αs+β) with |α| + |β| ≤ 1, so it inherits every H_k from q.
  - (ii) **Positivity.** The multilinear reduction of (Σ c_i x_i)^j has nonnegative coefficients (after sign flips), summing to (Σ|c_i|)^j. So the ℓ1 Fourier norm of q(x̄), and of every restriction of it, is at most Σ_j |q_j|.
- **Conclusion.** Every convex, restriction-type use of multivariate structure collapses to the univariate relaxation with the ℓ1 coefficient bound in place of the disk bound. Its value is linear (about 0.69d).
- **What remains.** Booleanity enters through integrality, which convex combinations (symmetrization) destroy. Numerically, exact granularity reproduces the Boolean optimum in every small case computed.

PROOF

**0. Setup.**
- f: {−1,1}^n → ℝ is multilinear of degree ≤ d, and p(t) = Σ_S f̂(S)Π_{i∈S}t_i for t ∈ [−1,1]^n. The univariate bias polynomial is P(t) = p(t,…,t) = Σ_k W_k t^k.
- C_k = 2^{k−1}d!/(d−k)!. The univariate H_k (ANSWER.md, proved for Boolean f of degree ≤ d) is (1−s²)^k|P^{(k)}(s)| ≤ C_k(1 − P(s)²).

**Lemma 1 (line constraints are valid).**
- *Statement.* Let f be Boolean of degree ≤ d, and let t⁰, v ∈ ℝ^n satisfy |t⁰_i| + |v_i| ≤ 1. Put g(s) = p(t⁰ + sv). Then for k ≤ d and s ∈ (−1,1), (1−s²)^k|g^{(k)}(s)| ≤ C_k(1 − g(s)²), and |g(z)| ≤ 2^{d−1} for |z| ≤ 1.
- *Proof.* Choose a random restriction ρ independently per coordinate:
  - fix x_i = sign(t⁰_i) with probability |t⁰_i|;
  - make x_i active, x_i = sign(v_i)·y_i, with probability |v_i|;
  - otherwise fix x_i = ±1 with probability (1 − |t⁰_i| − |v_i|)/2 each.

  Under y ~ μ_s^{⊗}, E x_i = t⁰_i + s v_i, and the coordinates are independent. Hence g(s) = E_ρ P_{f_ρ}(s), and each f_ρ is Boolean of degree ≤ d. Apply H_k to each P_{f_ρ} and average. Jensen gives E P_{f_ρ}² ≥ g², so (1−s²)^k|g^{(k)}| ≤ C_k(1 − E P_{f_ρ}²) ≤ C_k(1 − g²). The disk bound follows from |P_{f_ρ}(z)| ≤ Σ|f̂_ρ| ≤ 2^{d−1} (granularity plus Parseval).
- *Convexity.* g depends linearly on f. So the constraint set {(1−s²)^k|g^{(k)}(s)| + C_k g(s)² ≤ C_k} is convex, and so are (B) and (G). (G) holds for Boolean f because every restriction, including identifications, stays Boolean of degree ≤ d. ∎

**Lemma 2 (ℓ1 of lifts).**
- *Statement.* For integers c_i with N = Σ|c_i| ≤ n, the multilinear reduction of (Σ c_i x_i/n)^j has Fourier ℓ1 norm (N/n)^j ≤ 1. Hence for every restriction ρ of f_n = q(x̄), Σ|f̂_ρ| ≤ Σ_j|q_j|.
- *Proof.*
  - Put y_i = sign(c_i)x_i. Expanding (Σ|c_i|y_i)^j and reducing with y_i² = 1 never creates a minus sign. So all coefficients are ≥ 0, and they sum to the value at y = 1, which is N^j. Flipping signs does not change ℓ1.
  - A restriction of f_n has the form q(u + b), with u = Σ c_i y_i/n, Σ|c_i|/n + |b| ≤ 1, and c_i integers (identifications add, flips negate).
  - Then ℓ1 ≤ Σ_j|q_j|Σ_i C(j,i)ℓ1(u^i)|b|^{j−i} ≤ Σ_j|q_j|(N/n + |b|)^j ≤ Σ_j|q_j|. ∎

**Lemma 3 (Schwarz–Pick).**
- *Statement.* If |α| + |β| ≤ 1 and s ∈ [−1,1], then (1−s²)|α| ≤ 1 − (αs+β)².
- *Proof.*
  - Take 0 < α < 1; the case α = 1 forces β = 0 and is trivial, and α < 0 follows by s → −s.
  - 1 − (αs+β)² − α(1−s²) = α(1−α)s² − 2αβs + (1−α−β²). Its minimum over s ∈ ℝ is ((1−α)² − β²)/(1−α) ≥ 0. ∎
- *Consequence.* If q satisfies H_k with slack δ, then so does s ↦ q(αs+β). Indeed (1−s²)^k|α|^k|q^{(k)}(u)| ≤ (1−u²)^k|q^{(k)}(u)| with u = αs + β ∈ [−1,1].

**Lemma 4 (lift asymptotics).**
- *Statement.* Let q have degree ≤ d and f_n = q(x̄). Uniformly in t ∈ [−1,1]^n and in distinct i₁..i_k:
  - n^k ∂_{i₁…i_k}p_n(t) = q^{(k)}(t̄) + O_q(n^{−1/2});
  - p_n(t) = q(t̄) + O_q(1/n).
- *Proof.*
  - ∂_{I}p_n(t) = E_t[D_{i₁}⋯D_{i_k}f_n], where D_i f = (f|_{x_i=1} − f|_{x_i=−1})/2.
  - D_{i₁}⋯D_{i_k}f_n is the k-fold central difference of q with step 1/n at Y = Σ_{j∉I}x_j/n. So it equals n^{−k}q^{(k)}(ξ) with |ξ − Y| ≤ k/n (Hermite–Genocchi).
  - Finally E|Y − t̄| ≤ k/n + n^{−1/2}, and E q(X̄) − q(t̄) ≤ ‖q''‖/(2n). ∎

**Theorem 1.**
- *Claim.* Let q, of degree ≤ d, satisfy |q| ≤ 1 − δ, (1−u²)^k|q^{(k)}(u)| ≤ C_k(1 − q(u)²) − δ (for k ≤ K and u ∈ [−1,1]), and Σ_j|q_j| ≤ 2^{d−1}. Then for n ≥ n₀(q, δ), f_n = q(x̄) satisfies (B), (G) and every line form of H_1..H_K. Moreover L(f_n) → q'(0).
- *Proof.*
  - (B) holds exactly. (G) holds exactly by Lemma 2. The disk bound on line restrictions holds exactly, because |p_n(w)| ≤ Σ|f̂| for |w_i| ≤ 1.
  - For a line g_n(s) = p_n(t⁰ + sv): g_n^{(k)}(s) = Σ_{ordered distinct tuples} Πv_{i}·∂_I p_n. Since k!e_k(v) = (Σv_i)^k + O(n^{k−1}), Lemma 4 gives g_n^{(k)}(s) = v̄^k q^{(k)}(ū) + O(n^{−1/2}), with ū = t̄⁰ + s v̄.
  - Lemma 3 applies with α = v̄ and β = t̄⁰, since |α| + |β| ≤ avg(|v_i| + |t⁰_i|) ≤ 1. It gives (1−s²)^k|g_n^{(k)}(s)| ≤ C_k(1 − q(ū)²) − δ + O(n^{−1/2}).
  - Since q(ū) = g_n(s) + O(1/n), this is ≤ C_k(1 − g_n(s)²) for n large.
  - L(f_n) = n·∂₁p_n(0) → q'(0). ∎
- *The stronger ℓ1 forms also hold.* The lift also satisfies Σ_{ordered distinct I}Π_{i∈I}(1−t_i²)|∂_I p| ≤ C_k(1−p²) + o(1). By Maclaurin, k!e_k(w)/n^k ≤ w̄^k, and avg(1−t_i²) ≤ 1 − t̄². These ℓ1 forms imply every line form, because (1−s²)|v_i| ≤ 1 − (t⁰_i + sv_i)² by Lemma 3.
- **Corollary.** M(d) = U₁(d).
  - ≥: scaling q by (1−ε) creates slack, since 1 − (1−ε)²q² − (1−ε)(1−q²) ≥ ε.
  - ≤: restrict to the diagonal line (t⁰ = 0, v = 1), and use Σ|W_k| ≤ Σ|f̂|.
  - Restricting to the diagonal gives everything that cgs2/cgs3 use (|P| ≤ 1, H1, H2, |P| ≤ 2^{d−1} on the disk). So M(d) ≤ 0.727269d + 1.39.

**Explicit witness (proved for H_1..H_K, each fixed K).**
- *Choice.* q = ±aT_m with m odd, m ≤ (d−1)ln2/ln(1+√2), and a = A(β_d) − ε, where β_d = m/d → β and A(β) = (√(β⁴+16) − β²)/4. Then Σ|q_j| = a|T_m(i)| ≤ (1+√2)^m ≤ 2^{d−1}, because the coefficients of T_m alternate in sign.
- *H1.* (1−t²)|q'| = am·sinθ|sin mθ| ≤ am·x, with x = |sin mθ|. The condition is da²x² − amx + d(1−a²) > 0 for all x, i.e. β² < 4(1−a²). This holds because A(β)² + β²/4 < 1, which is true since A > ½.
- *H2.* (1−t²)²|q''| = a|m²cos mθ sin²θ − m sin mθ cosθ sinθ| ≤ a(m²y + m/2), with y = |cos mθ|. The worst case is y = 1, which needs aβ² + O(1/d) < 2(1−a²), i.e. a < A(β).
- *H_k, k ≥ 3.*
  - We have (1−t²)^k(d/dt)^k = L_{k−1}∘⋯∘L₀ with L_j = −sinθ d/dθ + 2j cosθ (induction: (1−t²)^{k+1}(d/dt)^{k+1}q = ((1−t²)d/dt + 2kt)[(1−t²)^k q^{(k)}]).
  - Each L_j maps a trig polynomial of degree N to one of degree N+1, multiplying the sup norm by at most N + 2j (Bernstein). So ‖(1−t²)^k q^{(k)}‖ ≤ aΠ_{j<k}(m+3j) = a m^k(1 + O_k(1/d)).
  - The condition aβ^k < 2^{k−1}(1−a²) follows from aβ²/2 ≤ 1 − a² and β < 2.
- *Value.* L → a·m = (βA(β) − ε − o(1))d, with βA(β) = 0.67418.
- *All orders, numerically.* The same witness satisfies all k ≤ d (hk_lift.py; mpmath spot check). LP witnesses do better: 0.6822d at d = 21 and 0.6895d at d = 41, verified on a 40,001-point grid for all k ≤ d.

**Theorem 2 (Shor relaxation).**
- *Setup.* Variables: X = [[1, cᵀ],[c, M]] ⪰ 0, indexed by S with |S| ≤ d, subject to Σ_{S,T}M_{ST}χ_S(x)χ_T(x) = 1 for all x. Objective: Σ_i c_{{i}}. Boolean f is the rank-one point.
- *Upper bound.* M ⪰ ccᵀ gives (Σ c_Sχ_S(x))² ≤ 1. So F₁ = Σc_Sχ_S is bounded of degree ≤ d, and Bernstein gives |P'(0)| ≤ d.
- *Lower bound.* Take the Gram matrix of e₀ together with the vector Fourier coefficients of F = (T_d(x̄), (x_i − x̄)U_{d−1}(x̄)/√n)_i. On the cube |F|² = T_d² + (1 − x̄²)U_{d−1}² = 1, and the degree is ≤ d. The objective is L(T_d(x̄)) → |T_d'(0)| = d for odd d (with a sign flip if needed).
- *With Theorem 1's constraints added.* Use F = (aT_m(x̄), √(1−a²), a(x_i − x̄)U_{m−1}(x̄)/√n)_i. ∎

**Remark 3.**
- Let F = εf_n + (1−ε)x₁ with q odd.
- Var f_n = O(1/n) and f̂_n(1) = O(1/n). So Var F = (1−ε)² + O(1/n) and Inf₁F = (1−ε)² + O(1/n).
- Talagrand's right side is ≥ C_T(1−ε)²/(1 + 2ln(1/(1−ε))). So the inequality holds for C_T > 1 + 2ln(1/(1−ε)).
- F inherits every convex constraint from f_n and x₁.

**Integrality kills lifts.**
- If |f| ≤ 1 and every f̂(S) ∈ 2^{1−d}ℤ, then each nonzero |f̂(S)| ≥ 2^{1−d}, and Parseval gives at most 4^{d−1} nonzero coefficients. So f depends on at most d·4^{d−1} variables.
- A lift needs coefficients of order n^{−k}, with n → ∞.

COMPUTATION (all in this folder; Python 3.12 for scipy, 3.11 for mpmath)
- **gran_milp.py, run2.py, run3.py → gran_milp.out, run2.out, run3.out.** Max Σf̂(i) for Boolean (MILP over truth tables), granular-bounded (integer k_S, f̂ = k_S2^{1−d}, |f| ≤ 1) and bounded (LP) functions.

  | d | n | Boolean | granular | bounded LP |
  |---|---|---|---|---|
  | 2 | ≤ 7 | 1 | 1 | 1 |
  | 3 | 3–6 | 1.5 | 1.5 | 1.5 |
  | 3 | 7 | 1.5 | 1.5 | 1.75 |
  | 3 | 8 | – | 1.5 | 1.8 |
  | 3 | 9 | – | 1.5 | 1.8 |
  | 3 | 10 | – | 1.5 | 2.0 |
  | 4 | ≤ 6 | 1.5 | 1.5 | 1.5 |
  | 4 | 7 | 1.75 | 1.75 | 1.75 |
  | 4 | 8 | – | 1.75 | 1.8 |
  | 4 | 9 | – | 1.75 | 1.8 |
  | 5 | 7 | 1.875 | 1.875 | 1.875 |
  | 5 | 8 | – | 1.875 | 1.875 |
- **witness_d4.py → witness_d4.out.** Exact rational check of the n = 7, d = 4 Boolean optimum: degree 4, L = 7/4, mean −1/8. Truth table in the .out file.
- **hk_lift.py → hk_lift.out.** Best q = aT_m under all H_k (k ≤ m) and Σ|q_j| ≤ 2^{d−1}. The binding constraint is always k = 2 near t = 0.

  | d | m | a | q'(0)/d |
  |---|---|---|---|
  | 21 | 15 | 0.8763 | 0.6259 |
  | 41 | 31 | 0.8645 | 0.6537 |
  | 61 | 47 | 0.8606 | 0.6631 |
  | 81 | 63 | 0.8586 | 0.6678 |
  | 101 | 79 | 0.8574 | 0.6707 |
  | 141 | 111 | 0.8561 | 0.6739 |

  These tend to βA(β) = 0.6742.
- **hk_mp_spot.py → hk_mp_spot.out.** 50-digit check: d = 41, m = 31, a = 0.8645 has max H_k ratio 0.99994; at d = 21, a = 0.85 the ratio is 0.8115.
- **lift_check.py → lift_check.out.**
  - Sphere map: ||F|² − 1| ≤ 5·10^{−15} exhaustively for n ≤ 14, with degree exactly m.
  - Lift of 0.85T₁₅ at d = 21: exact Fourier ℓ1 is 12,250 at n = 40, 93,127 at n = 120 and 178,848 at n = 400, always ≤ Σ|q_j| = 234,436 ≤ 2^{20}. |L(f_n)| is 0.76, 4.97 and 9.63, tending to 12.75 slowly (n ≫ m² is needed).
  - Multivariate H1/H2 forms on block product measures: the max ratios rise toward the univariate values 0.677 / 0.812 from below.

    | n | max H1 ratio | max H2 ratio |
    |---|---|---|
    | 400 | 0.459 | 0.289 |
    | 1600 | 0.571 | 0.564 |
    | 6400 | 0.647 | 0.732 |
- **univ_lp.py → univ_lp.out, univ_lp_l1.out.** Univariate LP (H_1..H_4 by tangent cuts on a 500-point grid, odd P), disk bound vs ℓ1 coefficient bound. Values are P'(0)/d.

  | d | disk | ℓ1 |
  |---|---|---|
  | 11 | 0.6845 | 0.6818 |
  | 15 | 0.6957 | 0.6830 |
  | 21 | 0.6894 | 0.6825 |
  | 27 | 0.6939 | 0.6882 |
  | 33 | 0.6957 | 0.6868 |
  | 41 | 0.6951 | 0.6905 |

  The first ℓ1 formulation failed numerically for d ≥ 27 (values 0.52, 0.27, 0.22). It was replaced by a scaled equality formulation, which gives the values above.
- **lp_certify.py → lp_certify.out.** The ℓ1-LP optima rescaled to satisfy all H_k, k ≤ d, on a 40,001-point grid (floats, Clenshaw): 0.6822d (d = 21) and 0.6895d (d = 41).

STILL MISSING
- Any bound with c < 0.70, or o(d), for G(d) itself. By Theorems 1–2 this needs a non-convex ingredient.
- **Granular relaxation.** The natural target is R_gran(d) = max L over f with |f| ≤ 1 and f̂(S) ∈ 2^{1−d}ℤ. It equals G(d) in every case computed. Whether it is o(d) is open; it is non-convex, so neither barrier applies.
- **Rigour gaps in the lower bound.** The all-orders (k up to d) version of the witness is numerical only. The fixed-K version is proved.
- The exact asymptotic value of U₁(d) = M(d) is unknown. It lies between 0.6742 and 0.7133; numerically it is about 0.69.
- Whether G(4) = 7/4 (n ≥ 8 was not searched for Boolean functions).
