VERDICT: proved (priority 1: the bound is now effective, every constant checked in interval arithmetic). Priority 2 (a constant below 0.71328, or a barrier) was not reached.

RESULT:
Let G(d) be the supremum of Σ_i f̂(i) over Boolean f of degree ≤ d. Put A(τ) = (√(τ⁴+16) − τ²)/4.

**Theorem A (simple effective bound).** Let τ_a* = 4 ln 2/π and c_a = τ_a*·A(τ_a*) = 0.7272690780261532545… Then:
- G(d) ≤ c_a·d + 1.39 for every d ≥ 1;
- G(d) ≤ c_a·d + 1.0016 for every d ≥ 12, and G(d) ≤ c_a·d + 1 for every d ≥ 13;
- G(d) ≤ c_a·d + 0.7756 for every d ≥ 2001.
- **Corollary:** G(d) ≤ 0.75·d for every d ≥ 38.

**Theorem B (the cgs2 constant, made effective).** Let τ₀ = (16·arcsin(3/4) + 3√7)/(8π) = 0.8557063871856125219… and c₀ = τ₀·A(τ₀) = 0.7132815560274595169… Then:
- G(d) ≤ c₀·d + 0.2·d^{1/3}(ln d)^{2/3} for every d ≥ 25;
- G(d) ≤ c₀·d + 0.2·d^{1/3}(ln d)^{2/3} + 0.964 for every d ≥ 1. The 0.964 is attained at d = 5, from the trivial G(5) ≤ 5.
- **Corollaries:** G(d) ≤ 0.72·d for every d ≥ 1144, G(d) ≤ 0.715·d for every d ≥ 11769, and G(d) ≤ 0.714·d for every d ≥ 50281.

This replaces the non-effective limsup G(d)/d ≤ c₀ of ANSWER-cgs2.md (Montel compactness) by an explicit inequality, with the same constant c₀. The error term d^{1/3}(ln d)^{2/3} is the rate this method gives. In the analytic tail (§6, Part 3) the coefficient tends to s₀β = 0.1919. With per-d optimized parameters it is about 0.105 at d = 10⁶ (COMPUTATION).

KEY IDEA:
1. **Hyperbolic coordinate instead of a local limit.** Put F(s) = P(tanh(s/d)). Then H1 and H2 together give |F''| ≤ 2(1−F²) at every real s, not only near 0. So no limit and no compactness are needed: F itself is admissible for the quadrature identity of cgs2, up to an error term. The strip |Im s| < πd/4 is the unit disk, so granularity and the harmonic majorant bound F on the lines Im s = ±η.
2. **An exact error functional.** For a function that is not of exponential type, F'(0) − Σ_k (−1)^k c_k [4A F(x_k) − F''(x_k)] equals ∫ F·𝓜 over the two lines Im s = ±η. 𝓜 is the Fourier transform of M(ω)e^{−|ω|η}1_{|ω|≥τ}, where M is the explicit "defect" of the quadrature (M = 0 on [−τ, τ]). Its L¹ norm is bounded in closed form: an exact term μπe^{−τη}/η for the kink of M at τ, plus a Fourier-tail bound for the rest.
3. **Over-provision the type.** Use a type τ slightly above the growth rate W(η)/η of log|F| on the lines. Then the error is ≤ e^{W(η)−τη}·(explicit), and the main term d·τA(τ) loses only d(τ−τ*)·(τA)'. With the arc majorant (type 4(d−1)ln2/(πd) uniformly), τ = τ_a + λ/d and η = πd/4 give an O(1) error. With the full majorant, V(i tan r) ≤ τ₀r + κr³, so r ~ (ln d/d)^{1/3} and τ − τ₀ ~ (ln d/d)^{2/3}. That gives the d^{1/3}(ln d)^{2/3} term.
4. **Exact constants.** The Fourier coefficients a_n of the majorant's boundary data have closed forms (α_n·arcsin(3/4) + β_n·√7)/π with α_n, β_n rational. So τ₀, c₀ and a 41-term series majorant of V(iy) are evaluated in interval arithmetic. Positivity of the weights c_k and the curvature bound K2 are certified on τ-bins.

PROOF:

**0. Inputs (all proved and refereed in the gs folder).** f: {±1}^n → {±1} has degree ≤ d, P(z) = Σ_{k≤d} W_k z^k with W_k = Σ_{|S|=k} f̂(S), and P'(0) = Σ_i f̂(i).
- (a) |P(t)| ≤ 1 on [−1, 1].
- (H1) (1−t²)|P'(t)| ≤ d(1−P²) (ANSWER.md, Theorem H). At t = 0 this gives the trivial bound G(d) ≤ d.
- (H2) (1−t²)²|P''(t)| ≤ 2d(d−1)(1−P²) (ANSWER-cgs2.md, Step 1(b)).
- (c) |P(z)| ≤ 2^{d−1} for |z| ≤ 1, by granularity (cgs2, Step 1(c)).
- (e) log|P(z)| ≤ d·V(z) on U = {|z| < 1, Im z > 0} (cgs2, Step 2). Here V is the Poisson extension to U of b = min(ln 2, g) on the arc and 0 on (−1, 1), with g(e^{iθ}) = arsinh(√(sin θ)) = ½ln(1 + 2s + 2√(s+s²)), s = sin θ. Also |P(z̄)| = |P(z)|.
- Theorem C (ANSWER.md): G(d) ≤ ((√17−1)/4)d + 0.63 + 2.5/d.

**1. The hyperbolic coordinate.** Let F(s) = P(tanh(s/d)). Then:
- (F1) F is holomorphic for |Im s| < πd/2 and real on ℝ, and F'(0) = P'(0)/d.
- (F2) |F| ≤ 1 and |F''| ≤ 2(1−F²) on ℝ.
  - Proof. With t = tanh(s/d) we have dt/ds = (1−t²)/d, so F'' = [(1−t²)²P'' − 2t(1−t²)P']/d².
  - By H2 and H1, |F''| ≤ [2d(d−1) + 2|t|d](1−P²)/d² = 2(1 − (1−|t|)/d)(1−F²) ≤ 2(1−F²). ∎
- (F3) Let Y = πd/4. The map s ↦ tanh(s/d) sends {0 < Im s < Y} into U and {|Im s| ≤ Y} into the closed unit disk, since tanh(x + iπ/4) = (sinh 2x + i)/cosh 2x has modulus 1. So F is bounded on |Im s| ≤ Y. For 0 ≤ η ≤ Y, sup_σ log|F(σ ± iη)| ≤ W(η), where either:
  - **(arc)** W_a(η) = τ_a·η with τ_a = τ_a(d) = 4(d−1)ln 2/(πd).
    Proof: log|F| is subharmonic and bounded above on the strip 0 ≤ Im s ≤ Y. It is ≤ 0 on ℝ by (a) and ≤ (d−1)ln 2 on Im s = Y by (c). The three-lines theorem (Phragmén–Lindelöf in a strip) gives log|F(σ+iη)| ≤ (η/Y)(d−1)ln 2. Use conjugate symmetry for −η.
  - **(full)** W_f(η) = d·V(i tan(η/d)).
    - Proof. By (e), log|F(s)| ≤ d·u(s/d), where u(w) = V(tanh w) is bounded and harmonic on the strip 0 < Im w < π/4.
    - u is continuous up to the boundary, with boundary values 0 on Im w = 0 and β(x) = b(e^{iθ(x)}) on Im w = π/4, where sin θ(x) = 1/cosh 2x.
    - b is a nondecreasing function of sin θ, so β is even and nonincreasing in |x|.
    - u is the Poisson integral of its boundary values, and only the top line contributes: u(x+iy) = ∫K(x−t, y)β(t)dt with K(x, y) = (2/π)·sin 4y/(cosh 4x + cos 4y). This kernel is even and nonincreasing in |x|.
    - A convolution of two even functions that are nonincreasing in |x| is again such a function (both are mixtures of indicators of symmetric intervals). So sup_x u(x+iy) = u(iy) = V(tanh(iy)) = V(i tan y). ∎
- (F4) **Series for V on the imaginary axis.** Odd reflection gives V(re^{iθ}) = Σ_{n≥1} a_n r^n sin nθ with a_n = (2/π)∫_0^π b(θ) sin nθ dθ. Since b(θ) = b(π−θ), only odd n occur, and V(iy) = Σ_{n odd} (−1)^{(n−1)/2} a_n yⁿ for 0 ≤ y < 1.
  - Integrating by parts, using b(0) = b(π) = 0 and total variation TV(b) = 2 ln 2, gives |a_n| ≤ 4 ln 2/(nπ). So the tail after n = N is at most (4 ln 2/((N+2)π))·y^{N+2}/(1−y²).
  - **Closed forms.**
    - Integration by parts once more gives a_n = (4/(nπ))∫_0^{θ₁} b'(θ) cos nθ dθ, with sin θ₁ = 9/16.
    - Substitute sin θ = sin²φ, so b = arsinh(sin φ) and cos θ = cos φ·√(1+sin²φ). Write T_n(c) = c·Q_n(c²) for odd n. Then a_n = (4/(nπ))∫_0^{φ₁} cos²φ·Q_n(1 − sin⁴φ) dφ with φ₁ = arcsin(3/4).
    - The integrand is a polynomial in sin²φ. Using I_m = ∫_0^{φ₁} sin^{2m}φ dφ = ((2m−1)/(2m))I_{m−1} − (3/4)^{2m−1}(√7/4)/(2m), every a_n = (α_n φ₁ + β_n √7)/π with α_n, β_n ∈ ℚ.
    - Examples:
      - a_1 = τ₀ = (16φ₁ + 3√7)/(8π), which agrees with cgs2's τ₀;
      - a_3 = (512φ₁ + 243√7)/(1536π) = 0.2232159170…;
      - a_5 = 0.0844066844…, a_7 = 0.0364950364…, a_9 = 0.0243639654…
    - These match direct quadrature of the definition to 25 digits (an_exact.py).

**2. The quadrature identity and its weights (from cgs2, with a stronger positivity proof).** Fix τ ∈ [0.70, 1.10]. Let A = A(τ) (so 2A² + τ²A = 2), a = 4A, u(ω) = ω/(a+ω²), x_k = (π/τ)(k + ½), and c_k = ((−1)^k/τ)∫_0^τ u(ω) sin(x_kω) dω for k ∈ ℤ.
- The c_k are the coefficients of the 2τ-antiperiodic extension of iu(ω) in the basis e^{iωx_k}. That extension is continuous and piecewise smooth, so c_k = O(k^{−2}).
- Γ(ω) := Σ_k (−1)^k c_k e^{iωx_k} equals iu(ω) on [−τ, τ], and Γ(ω + 2τ) = −Γ(ω).
- Also c_{−1−k} = c_k, and Σ_k c_k = −iΓ(τ) = u(τ) = τ/(a+τ²).

*Lemma 2.1 (positivity).* c_k > 0 for every k ∈ ℤ and every τ ∈ [0.70, 1.10].
- Proof.
  - c_0 > 0, because its integrand is positive. By symmetry it suffices to treat k ≥ 1, where x_k ≥ x_1 = 3π/(2τ).
  - Integrating by parts twice, using u(0) = 0, cos(x_kτ) = 0 and sin(x_kτ) = (−1)^k, gives c_k = (τx_k²)^{−1}[u'(τ) − (−1)^k ∫_0^τ u'' sin(x_kω) dω].
  - A third integration by parts (with u''(0) = 0) gives |∫_0^τ u'' sin(x_kω)| ≤ TV_{[0,τ]}(u'')/x_k.
  - u'' = 2ω(ω² − 3a)/(a+ω²)³ is 0 at 0. Its only minimum on [0, ∞) is at r = √(a(3−2√2)), where u''(r) = −4√2(√2−1)/(a^{3/2}(4−2√2)³). Hence TV_{[0,τ]}(u'') ≤ M3 := u''(τ) − 2u''(r).
  - So c_k > 0 if u'(τ) − 2τM3/(3π) > 0. Interval arithmetic on 200 τ-bins of width 0.002 gives a margin ≥ 0.02124 (rig_tau_tables.py). ∎

*Lemma 2.2 (main term).* If F is real on ℝ with |F| ≤ 1 and |F''| ≤ 2(1−F²), then Σ_k (−1)^k c_k [4AF(x_k) − F''(x_k)] ≤ τA(τ).
- Proof. Each term is at most c_k·max_{|y|≤1}(4A|y| + 2 − 2y²) = c_k(2 + 2A²), since A ≤ 1.
- Also 2 + 2A² = A(4A + τ²), so the sum is ≤ A(a + τ²)·u(τ) = τA. ∎

**3. The error functional.**
- Let M(ω) = iω − (a+ω²)Γ(ω). It is purely imaginary: M = i·m̃ with m̃ real.
- M vanishes on [−τ, τ], and M(−ω) is the complex conjugate of M(ω).
- On [(2j−1)τ, (2j+1)τ] with j ≥ 1: m̃(ω) = ω − (−1)^j (a+ω²)φ(ω − 2jτ), where φ(ν) = ν/(a+ν²).
- m̃ is continuous. Its slope at τ+ is μ := 2(a−τ²)/(a+τ²) > 0.
- m̃' jumps at (2j+1)τ by 2(a + (2j+1)²τ²)(a−τ²)/(a+τ²)². Here a > τ² throughout [0.70, 1.10].
- Let K2 ≥ sup_{[τ,3τ]}|m̃''|, where m̃'' = 2φ + 4ωφ' + (a+ω²)φ'' with ν = ω − 2τ.

*Lemma E.* Let η > 0 and let F be holomorphic on a neighbourhood of {|Im s| ≤ η}, bounded there and real on ℝ. Put E(F) = F'(0) − Σ_k (−1)^k c_k [4AF(x_k) − F''(x_k)], a sum that converges absolutely. Let Φ = sup_{|Im s|=η}|F|. Then

  |E(F)| ≤ Φ·e^{−τη}·[μ/η + (4/π)√(N0s·N2s)],

where, with c₀⁺ = max(τ(1−μ), 0),
- p0(ω) = c₀⁺ + (1+μ)ω + (τ/a)ω²,
- p1(ω) = (2+μ) + (2τ/a)ω + ω²/a,
- p2(ω) = 8τ/a + (4/a)ω + (6τ/a²)ω²,
- N0s = K2/η³ + e^{τη}∫_{3τ}^∞ p0 e^{−ωη} dω,
- N2s = 4K2/η + 2(a−τ²)(a+9τ²)(a+τ²)^{−2}·x(1+x)/(1−x)³ + e^{τη}∫_{3τ}^∞ (p2 + 2ηp1 + η²p0) e^{−ωη} dω, with x = e^{−2τη}.

The integrals are elementary closed forms (rig_common.err_pieces).

Proof.
- **(i) Window.** Let F_ε(s) = F(s)e^{−εs²}. It decays like a Gaussian on every horizontal line of the strip. Shifting contours gives |F̂_ε(ω)| ≤ C_ε e^{−|ω|η}.
  - So F_ε'(0) = (1/2π)∫iωF̂_ε. Since Σ|c_k| < ∞, Fubini gives Σ_k(−1)^k c_k[4AF_ε − F_ε''](x_k) = (1/2π)∫(a+ω²)Γ(ω)F̂_ε(ω)dω.
  - Hence E(F_ε) = (1/2π)∫F̂_ε M dω, and only |ω| ≥ τ contributes.
  - For ω ≥ τ, write F̂_ε(ω) = ∫_{ℝ−iη} F_ε(s)e^{−iωs}ds. The integrand is bounded by |F_ε(σ−iη)|e^{−ωη}, and |M| ≤ C(1+ω²), so Fubini applies. This gives E(F_ε) = ∫_{ℝ−iη} F_ε 𝓜₊ ds + ∫_{ℝ+iη} F_ε 𝓜₋ ds, with 𝓜₊(σ−iη) = (1/2π)ĝ(σ), g = M(ω)e^{−ωη}1_{ω≥τ}. 𝓜₋ is the mirror image.
- **(ii) Limit.** ĝ ∈ L¹, because g is continuous (M(τ) = 0) and piecewise C², with g', g'' integrable (see (iii)).
  - As ε → 0, F_ε → F, and F_ε'' is uniformly bounded on ℝ. Dominated convergence on both sides gives the same identity for F.
  - By the symmetry M(−ω) = conj M(ω), |E(F)| ≤ 2Φ·(1/2π)‖ĝ‖₁.
- **(iii) The L¹ bound.** Write g = iμ(ω−τ)e^{−ωη}1_{ω≥τ} + h.
  - The first part has Fourier transform iμe^{−τη}e^{−iτσ}/(η+iσ)², whose L¹ norm is exactly μπe^{−τη}/η.
  - h = i·r(ω)e^{−ωη}1_{ω≥τ} with r = m̃ − μ(ω−τ), so r(τ) = r'(τ) = 0.
  - Then |ĥ(σ)| ≤ min(‖h‖₁, TV(h')/σ²), which gives ‖ĥ‖₁ ≤ 4√(‖h‖₁·TV(h')).
  - On [τ, 3τ]: |r''| ≤ K2, |r'| ≤ K2(ω−τ) and |r| ≤ K2(ω−τ)²/2. These contribute ≤ K2e^{−τη}/η³ to ‖h‖₁ and ≤ 4K2e^{−τη}/η to ∫|h''|.
  - On [3τ, ∞), use |φ| ≤ τ/a, 0 ≤ φ' ≤ 1/a and |φ''| ≤ 6τ/a² (valid for |ν| ≤ τ ≤ √a). These give |r| ≤ p0, |r'| ≤ p1 and |r''| ≤ p2, and |h''| ≤ (|r''| + 2η|r'| + η²|r|)e^{−ωη}.
  - The jumps of h' at (2j+1)τ, j ≥ 1, are those of m̃' times e^{−(2j+1)τη}. Since (a + (2j+1)²τ²) ≤ (a+9τ²)j², their sum is at most the middle term of N2s times e^{−τη}.
  - So ‖h‖₁ ≤ N0s·e^{−τη} and TV(h') ≤ N2s·e^{−τη}.
  - Collecting: |E| ≤ 2Φ(1/2π)[μπe^{−τη}/η + 4e^{−τη}√(N0s N2s)]. ∎
- **Sanity checks.**
  - E(sin ω₀s) = m̃(ω₀) was confirmed numerically for five values of ω₀ (test_M.py).
  - For iterated Maj3 compositions (d = 3, 9, 27, 81) the actual E(F) is 0.11, 9·10⁻⁴, 1.4·10⁻⁸ and 9·10⁻¹⁰ at τ = τ_a. The bound of Lemma E gives 2.05, 0.30, 0.073 and 0.021 (test_E.py).

**4. Assembly.** By (F1), Lemma 2.2, (F2), Lemma E and (F3): for every τ ∈ [0.70, 1.10], 0 < η ≤ Y, and W ≥ sup log|F| on Im s = ±η,

  G(d) ≤ B(d; τ, η, W) := d·τA(τ) + d·e^{W−τη}[μ/η + (4/π)√(N0s N2s)].   (★)

*Monotonicity remark (used in §5–6).* The coefficients of p0, p1 and p2 are ≥ 0, and so is s = 3τ. Hence η³N0s and N2s/η are sums of nonnegative multiples of η^{−m} (m ≥ 0) and η^k e^{−2τη} (k ≤ 2). So for fixed τ both are nonincreasing in η once η ≥ 1/τ. Also d·√(N0s N2s) = (d/η)·√((η³N0s)(N2s/η)).

*Concavity.* (τA)'' = ¼[(6τ⁷ + 160τ³)/(τ⁴+16)^{3/2} − 6τ] < 0 on (0, 1.2], because 3τ⁶ + 80τ² ≤ 124.2 < 192 ≤ 3(τ⁴+16)^{3/2} there. So τA(τ) ≤ τ*A(τ*) + (τA)'(τ*)(τ − τ*) on (0, 1.2].

**5. Proof of Theorem A.** Take η = Y = πd/4 and W = (d−1)ln 2 (arc), with τ = τ_a(d) + λ/d. Then W − τY = −λπ/4 exactly, and (★) reads

  G(d) ≤ d·τA(τ) + e^{−λπ/4}(4/π)[μ + d√(N0s N2s)].
- **10 ≤ d ≤ 2000.** For each d, λ(d) ∈ (1/100)ℤ is chosen by a float search, and the bound is evaluated in interval arithmetic (rig_arc.py).
  - The certified maximum of (bound − c_a d) over 12 ≤ d ≤ 2000 is 1.001595, at d = 12. It is < 1 for 13 ≤ d ≤ 2000 (0.98877 at d = 13).
  - The bound is ≤ 0.75d for every 38 ≤ d ≤ 2000. It is not ≤ 0.75d at d = 33, …, 37.
- **d ≥ 2001.** Take λ = 9/8. Then τ = τ_a* + (9/8 − τ_a*)/d ∈ [τ_a*, τ_a* + 0.000122].
  - By concavity, d(τA(τ) − c_a) ≤ s_a(9/8 − τ_a*) = 0.1234242, with s_a = (τA)'(τ_a*) = 0.5090548.
  - μ is decreasing in τ, so e^{−9π/32}(4/π)μ(τ) ≤ 0.6501510.
  - The remaining term e^{−9π/32}(4/π)·d√(N0s N2s) is nonincreasing in d by the monotonicity remark. It is evaluated at d = 2001 with τ ranging over the whole interval and K2 valid there: 0.0020126.
  - Total ≤ 0.7755879 (rig_arc_tail.py).
- **d ≤ 9.** Use min(d, Theorem C). The excess over c_a d is at most 1.3894, at d = 9 (small_d.py).
- **Corollary.** For d ≥ 2001, c_a d + 0.7756 ≤ 0.75d because d ≥ 35. Together with the per-d range this gives G(d) ≤ 0.75d for all d ≥ 38. ∎

**6. Proof of Theorem B.** Write f(d) = d^{1/3}(ln d)^{2/3}. f is concave on d > 1: f''/f = −(2/9)(1 + 1/L + 1/L²)/d² with L = ln d.
- **Part 1, 25 ≤ d < 150.** The Theorem A bound of §5 is certified ≤ c₀d + 0.2f(d) for each d (rig_full.py, minimum slack 0.0246).
- **Part 2, 150 ≤ d ≤ 10⁵.** Cells [d_i, d_{i+1}] with ratio 1.01, 1.03 and 1.06 (342 cells). Each cell has a fixed rational pair (τ_i, r_i), τ_i ≥ τ₀, η = r_i d, and W = d·V⁺(tan r_i), where V⁺ is the 41-term series with tail (F3–F4).
  - Each cell checks φ_i = τ_i r_i − V⁺(tan r_i) > 0. Then the error part of (★), e^{−φ_i d}[μ/r_i + (4/π)·d√(N0s N2s)], is nonincreasing in d (η ≥ 78 ≫ 1/τ), so it is ≤ its value at d_i.
  - The main part d(τ_iA(τ_i) − c₀) is linear in d, and 0.2f(d) is concave. So the slack 0.2f(d) − (excess) is ≥ a concave function of d. It is certified positive at both endpoints, in interval arithmetic.
  - Minimum certified slack: 0.023 on [150, 2000] and 2.1 on [2000, 10⁵].
- **Part 3, d ≥ 10⁵ (rig_full_tail.py).**
  - *Step 1.* For 0 < r ≤ ½, V(i tan r) ≤ τ₀r + κr³ with κ = 0.0621.
    - Write (V(i tan r) − τ₀r)/r³ ≤ τ₀(tan r − r)/r³ + Σ_{n=3}^{41} (−1)^{(n−1)/2}a_n tanⁿr/r³ + tail/r³.
    - Every function of r here is increasing: (tan r − r)/r³ has positive Taylor coefficients, and tanⁿr/r³ = (tan r/r)³tan^{n−3}r.
    - So on each of 500 bins, positive terms are bounded at the right end and negative terms at the left end. The maximum is 0.062021.
  - *Step 2.* Let L = ln d, r = γ(L/d)^{1/3}, τ = τ₀ + β(L/d)^{2/3} and η = rd, with γ = 1.39 and β = 0.3598.
    - Then W − τη ≤ d(κr³ − (τ−τ₀)r) = −(βγ − κγ³)L ≤ −L/3, so e^{W−τη} ≤ d^{−1/3}.
    - Concavity gives d(τA(τ) − c₀) ≤ s₀βf(d), with s₀ = (τA)'(τ₀) = 0.5333673 and s₀β = 0.1919056.
    - The error is ≤ μ(τ₀)/(γL^{1/3}) + (4/π)(γL^{1/3})^{−1}√((η³N0s)(N2s/η)). Both terms are nonincreasing in d, since η = γL^{1/3}d^{2/3} increases and τ − τ₀ decreases.
    - At d = 10⁵ the total excess divided by f(d) is ≤ 0.19363 < 0.2. Here K2 and the positivity bins cover τ ∈ [τ₀, τ₀ + 0.00086]. ∎
- **All d.** For d ≤ 24, take the best of the trivial bound, Theorem C and the §5 bound (d ≥ 10). Its excess over c₀d + 0.2f(d) is at most 0.96391, at d = 5. At d = 24 it is already negative (−0.006).
- **Thresholds.** (ln d/d)^{2/3} is decreasing for d ≥ 3. So c₀ + 0.2(ln d/d)^{2/3} ≤ c holds from the first d where it holds, which bisection in interval arithmetic finds: 1144 for c = 0.72, 11769 for 0.715 and 50281 for 0.714. ∎

COMPUTATION (all in this folder; Python 3.11 with mpmath, sympy and numpy; interval arithmetic is mpmath.iv at 40 digits):
- rig_common.py: interval constants.
  - arcsin(3/4) is enclosed by bisection with iv.sin; it is checked that sin(lo) < 3/4 < sin(hi).
  - Exact rational (α_n, β_n) for odd n ≤ 41.
  - τ₀, c₀, V⁺, A, μ, the positivity margin, K2 enclosures and err_pieces / E_bound (Lemma E).
  - Printed values:
    - τ₀ ∈ [0.85570638718561252195308835006, …0534];
    - c₀ ∈ [0.71328155602745951691425229563413, …1417];
    - c_a ∈ [0.72726907802615325451973969706970708216, …5948];
    - τ_a* = 0.882542400610606373585….
- rig_tau_tables.py → tau_tables.json: 200 τ-bins on [0.70, 1.10].
  - Positivity margin ≥ 0.0212454.
  - K2 upper bounds from 1.689 (τ = 0.70) to 3.434 (τ = 1.10). The float sup at τ₀ is 2.21, so the bounds are tight.
- rig_arc.py → arc_check.json: the per-d certificate for Theorem A (d = 10…2000, with λ(d)).
  - Examples of (bound − c_a d): 1.0336 (d=10), 1.0016 (12), 0.9888 (13), 0.9267 (20), 0.8616 (38), 0.8095 (100), 0.7810 (500), 0.7773 (1000), 0.7755 (2000).
- rig_arc_tail.py: the d ≥ 2001 constant 0.7755878.
- rig_full.py → full_cells_150_2000.json and full_cells_2000_100000.json: the Part 1 and Part 2 certificates of Theorem B.
- rig_full_tail.py: Step 1 (κ) and Step 2 (ratio 0.19363 at d = 10⁵).
- small_d.py: the all-d constants and thresholds (output below).
- Float exploration, not part of the proof:
  - explore*.py, bfast.py, full_float.py.
  - Excess of the best full bound over c₀d, divided by f(d): 0.204 (d=100), 0.166 (10³), 0.138 (10⁴), 0.119 (10⁵), 0.105 (10⁶). So the true rate of this method is about 0.1·d^{1/3}(ln d)^{2/3} for large d.
  - c(d) = bound/d is 0.7193 at 10³, 0.7146 at 10⁴ and 0.71334 at 10⁶.
- Sanity: test_M.py (the defect M), test_E.py (Lemma E on Maj3^k), an_exact.py (closed forms against quadrature, 25 digits).
- small_d.py output:
  - E_a (d ≤ 9) = 1.389344, at d = 9 from Theorem C;
  - E₀ (d ≤ 24) = 0.963911, at d = 5;
  - the per-d excesses over c_a·d are 0.273, 0.545, 0.818, 1.091, 1.364, 1.368, 1.362, 1.371 and 1.389 for d = 1…9, and 1.034 at d = 10 and 0.905 at d = 24;
  - thresholds 1144 (0.72), 11769 (0.715) and 50281 (0.714).
- rerun_all.log: the full certificate rerun (6.5 minutes, all asserts passed) with the final code.

STILL MISSING:
- Priority 2 is not done. The method's constant is still c₀ = 0.71328, which is above the referee's finite-d LP values (0.699 at d = 61).
  - The natural route is the optimal harmonic majorant for granularity on an arc Γ around i only. That is the Green function of ℂ∖([−1,1] ∪ Γ ∪ Γ̄) plus ln 2 times harmonic measure.
  - Numerically it should give type τ* ≈ 0.833 and c ≈ 0.700. A rigorous version needs certified potential theory, for example a charge-simulation supersolution checked in interval arithmetic.
  - Lemma E and (★) would then apply unchanged: only W(η) changes.
  - No barrier for the relaxation was proved beyond cgs2's remark that A(τ)sin(τs) is admissible locally.
- Small d: G(d) ≤ 0.75d is shown only for d ≥ 38. For d ≤ 37 the best bound is still Theorem C or Theorem A.
- The error term of Theorem B, 0.2·d^{1/3}(ln d)^{2/3}, is not optimized. Smaller C works for large d: the slack at d = 10⁵ is 18, against 0.2f = 23. The d^{1/3}(ln d)^{2/3} rate is inherent to bounding V by τ₀r + κr³.
- The proof relies on cgs2's harmonic majorant (e) and on Theorem C for d ≤ 9. Both were refereed. The new parts (§1, Lemma 2.1, Lemma E and the certificates) have not been refereed independently.
