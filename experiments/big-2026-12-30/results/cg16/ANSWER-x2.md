VERDICT: partial

RESULT:
Theorem 1 (a better constant in the upper bound). Let A ⊆ {1,…,N} have no nontrivial solution of
x+2y+3z = x'+2y'+3z'. Trivial is meant per value, as in the brief: (x,y,z) = (x',y',z'), or x = y = z' and
z = x' = y'. If k = |A| >= 533, then

    k^3 - k  <  (2000/1127)·(3N - 5/2).

Consequently g(N)^3 - g(N) < (6000/1127)·N for every N >= 3·10^7. Hence g(N) < (5.32387·N)^{1/3} + 1, and

    lim sup g(N)/N^{1/3}  <=  (6000/1127)^{1/3} = 1.74613...   <   6^{1/3} = 1.81712...

Comparison with what is known.
- The brief gives the upper bound (12N)^{1/3} ≈ 2.289·N^{1/3}.
- Exact counting gives |A|^3 - C(|A|,2) <= 6N - 5, i.e. (6N)^{1/3}(1+o(1)). The brief's frontier text says
  no bound better than this was known.
- Theorem 1 lowers the constant C in g(N)^3 <= C·N from 6 to 5.32387, an 11.3% gain, and so shows that
  counting is not tight. The exponent 1/3 does not move, so Zhao's question stays open.

Theorem 2 (what this method can and cannot give).
(a) The constant in Theorem 1 is essentially the exact limit of the kurtosis argument. That limit is
    3/L* = 5.3238181246..., where L* = 0.5635053508... is computed exactly below.
(b) Barrier, proved by an exact computation. There is an explicit probability density ν on [0,1] for which all
    four signed sums ±X ± 2Y ± 3Z (X,Y,Z iid ~ ν) have density at most 0.248683. So no argument that uses only
    the coarse-grained (weak-limit) density information can prove lim sup g(N)^3/N < 4.0212.
    Numerically, the best constant such arguments could give is about 4.03, i.e. about 1.59·N^{1/3}.
    Any improvement of the exponent therefore has to use fine-scale arithmetic structure.

KEY IDEA:
Flip the sign of z. The swap pairs (a,a,b) ~ (b,b,a) of the original equation become exactly the diagonal
triples (a,a,a), and all of them map to 0. So τ(x,y,z) = x+2y-3z is injective on the non-diagonal triples of
A^3. Its values lie in an interval of length 6N. The random variable T = X+2Y-3Z, with X,Y,Z iid uniform on A,
therefore has a distribution with point masses <= 1/(k^3-k) off 0, and its mean is exactly 0.
For iid weighted sums with weights (1,2,-3), sum a^4 = 98 = (sum a^2)^2/2, which gives
Kurt(T) = (3 + Kurt(X))/2 >= 2.
On the other hand, a mean-zero density bounded by H on an interval of length 6 has kurtosis < 2 unless
H >= L*/3 = 0.18784. After centring, this extremal problem is concave. Symmetrisation and the bathtub principle
reduce it to a one-parameter family of three-block sets, which is solved exactly (Sturm sequences).

PROOF.

Notation. For a random variable W with Var W > 0 put Kurt(W) = E(W-EW)^4 / (Var W)^2. For a density f, write
μ_j(f) = ∫ v^j f(v) dv.

Lemma 1 (pattern Z is injective off the diagonal). Let A have no nontrivial solution, and put
τ(x,y,z) = x+2y-3z on A^3. Then:
- τ maps the k diagonal triples (a,a,a) to 0, and no other triple to 0;
- τ is injective on the non-diagonal triples.
Proof. Suppose τ(x,y,z) = τ(x',y',z'). Then x+2y+3z' = x'+2y'+3z, so (t_1..t_6) = (x,y,z',x',y',z) is a
solution of the original equation, and by hypothesis it is trivial.
- Identity case, (t_1,t_2,t_3) = (t_4,t_5,t_6): then x = x', y = y', z' = z, so the two triples coincide.
- Swap case, t_1 = t_2 = t_6 and t_3 = t_4 = t_5: then x = y = z and z' = x' = y', so both triples are diagonal.
So two distinct triples with the same τ-value are both diagonal, and every diagonal triple has τ = 0. ∎
(Checked on greedy and moment-curve sets in sanity_discrete.py.)

Lemma 2 (kurtosis of the weighted sum). Let X,Y,Z be iid with finite fourth moment and Var X > 0, and put
T = X+2Y-3Z. Then Kurt(T) = (3 + Kurt(X))/2 >= 2.
Proof. Cumulants are additive and homogeneous, so κ_j(T) = (1 + 2^j + (-3)^j) κ_j(X). In particular
κ_2(T) = 14κ_2 and κ_4(T) = 98κ_4. Hence
    Kurt(T) = 3 + κ_4(T)/κ_2(T)^2 = 3 + 98κ_4/(196κ_2^2) = 3 + (Kurt(X) - 3)/2.
Finally Kurt(X) >= 1 by Cauchy–Schwarz, since E(X-μ)^4 >= (E(X-μ)^2)^2. ∎

Lemma 3 (extremal lemma). Let L_0 = 1127/2000. Let f be measurable with 0 <= f <= 1, f = 0 outside
[-L_0, L_0], ∫f = 1 and ∫v f = 0. Then
(a) μ_2(f) <= m̄ := (2/3)(L_0^3 - (L_0 - 1/2)^3) < 0.119117;
(b) Φ(f) := μ_4(f) - 2μ_2(f)^2 <= -10^{-7}.
Proof.
(a) Bathtub principle: to maximise ∫v^2 f under these constraints, put f = 1 on {|v| >= L_0 - 1/2}.
(b) Step 1 (symmetrise). The admissible set 𝒜 is convex and invariant under the reflection
    (Rf)(v) = f(-v). On 𝒜 the moments μ_j are linear in f, so Φ is concave on 𝒜, and Φ(Rf) = Φ(f). Hence
    Φ(f) <= Φ((f + Rf)/2), and we may assume f is even.
    Step 2 (bang-bang). Let g = f restricted to [0, L_0]. Then ∫g = 1/2, μ_2 = 2∫v^2 g and μ_4 = 2∫v^4 g.
    - Among 0 <= g' <= 1 on [0, L_0] with ∫g' = 1/2 and ∫v^2 g' = ∫v^2 g, the functional ∫v^4 g' attains its
      maximum at some g*, by weak-* compactness.
    - The moment map g' ↦ (∫g', ∫v^2 g', ∫v^4 g') sends {0 <= g' <= 1} onto a compact convex set K ⊂ R^3. The
      image of g* maximises the last coordinate on its fibre, so it lies on ∂K.
    - A supporting hyperplane therefore gives Q(v) = c_0 + c_2 v^2 + c_4 v^4, not identically zero, such that g*
      maximises ∫g'Q over all 0 <= g' <= 1. Since Q has finitely many zeros, g* = 1_{Q>0} a.e.
    - Write Q(v) = q(v^2) with deg q <= 2. The set {w ∈ [0, L_0^2] : q(w) > 0} is one of: ∅; everything;
      [0,w_1); (w_2, L_0^2]; (w_1,w_2); or [0,w_1) ∪ (w_2, L_0^2]. Two pieces can only occur when q is positive
      outside its two roots.
    - The set {Q>0} ∩ [0,L_0] has measure 1/2. Since 0 < 1/2 < L_0, the cases ∅ and "everything" are excluded.
    - So the even function f*(v) = g*(|v|) is admissible, has μ_2(f*) = μ_2(f) and μ_4(f*) >= μ_4(f), hence
      Φ(f*) >= Φ(f). Moreover f* is the indicator of one of the following sets:
        E_a = [-L_0, -L_0+a] ∪ [-(1-2a)/2, (1-2a)/2] ∪ [L_0-a, L_0],   0 <= a <= 1/2,
          (this covers the [0,r_1) ∪ (r_2,L_0] case, including a = 0 and a = 1/2);
        B_r = [-r-1/2, -r] ∪ [r, r+1/2],   0 <= r <= L_0 - 1/2.
    Step 3 (exact evaluation).
    - Φ(B_r) = -r^4 - r^3 - r^2/3 - r/24 - 1/720 <= -1/720.
    - Φ(E_a) = F(a, L_0), where
          F(a,L) = (2/5)(L^5 - (L-a)^5) + (1-2a)^5/80 - 2[(2/3)(L^3 - (L-a)^3) + (1-2a)^3/12]^2.
      F(·, L_0) is a polynomial of degree 4 in a. Sturm's theorem (exact rational arithmetic) shows that
      F(a, L_0) + 10^{-7} has no root in [0, 1/2], and it is negative at a = 1/10. So F(a, L_0) <= -10^{-7} on
      [0, 1/2] (verify_kurtosis_bound.py, items 1, 1b and 1c). ∎
    (Independent check: projected-gradient ascent on a 4000-cell discretisation, with no symmetry imposed and three
    random starts, reproduces max_a F(a,L) for L = 0.55, 0.5635, 0.57, 0.6. See check_extremal_lemma.py.)

Proof of Theorem 1. Let A ⊆ [1,N] be solution-free, with k = |A| >= 533, and let X,Y,Z be iid uniform on A.
1. T = X+2Y-3Z takes integer values in [3-3N, 3N-3], and E T = 0. By Lemma 1, P(T=0) = 1/k^2 and P(T=n) <= 1/k^3
   for n ≠ 0. By Lemma 2, Kurt(T) >= 2.
2. Let T' be T conditioned on (X,Y,Z) being non-diagonal. The diagonal triples contribute T = 0, so:
   - E T'^j = E T^j/(1 - k^{-2}) for j >= 1, hence E T' = 0 and Kurt(T') = (1 - k^{-2})·Kurt(T) >= 2 - 2/k^2;
   - P(T' = n) <= 1/(k^3 - k) for every n, and P(T' = 0) = 0.
3. Let T'' = T' + U, with U uniform on (-1/2, 1/2) and independent. Then T'' has a density bounded by
   H := 1/(k^3 - k), supported in [-(3N - 5/2), 3N - 5/2], with mean 0. Put s = E T'^2 (>= 1, because T' is a
   nonzero integer) and c = 2 - 2/k^2 <= 2. Then E T''^4 = E T'^4 + s/2 + 1/80 and E T''^2 = s + 1/12, so
       E T''^4 - c(E T''^2)^2 >= s/2 - cs/6 + 1/80 - c/144 >= s/6 - 1/720 > 0.
   Hence Kurt(T'') >= 2 - 2/k^2.
4. V = H·T'' has a density f_V <= 1, supported in [-L, L] with L = H(3N - 5/2), with mean 0 and
   Kurt(V) >= 2 - 2/k^2. In particular
       μ_4(f_V) - 2μ_2(f_V)^2 >= -(2/k^2) μ_2(f_V)^2.
5. Suppose L <= L_0. Then Lemma 3 gives μ_4 - 2μ_2^2 <= -10^{-7} and μ_2 <= m̄, so
   10^{-7} <= 2m̄^2/k^2, i.e. k^2 <= 2m̄^2·10^7 < 283771. This contradicts k >= 533.
   Therefore L > L_0, i.e. (3N - 5/2)/(k^3 - k) > 1127/2000, which is the claim.
6. For N >= 3·10^7: if g(N) >= 533, apply the claim. Otherwise g(N)^3 - g(N) < 532^3 = 150568768, which is less
   than (6000/1127)·3·10^7 = 159716060. Finally, g^3 - g < X forces g < X^{1/3} + 1. ∎

Proof of Theorem 2.
(a) Let L* be defined by F = ∂F/∂a = 0. Solving numerically to 50 digits gives a* = 0.096575299040...,
    L* = 0.563505350816374920... At any L slightly above L*, F(a*, L) > 0 (for example F = 2.9·10^{-6} at
    L = 0.5636). The set E_{a*} at L = L* is a mean-zero density bounded by 1 with kurtosis exactly 2.
    So "mean 0 + density bound + Kurt >= 2" alone cannot give anything better than 3/L* = 5.32381812...
    Theorem 1 uses 3/L_0 = 5.3238687.
(b) exact_barrier.py takes the piecewise-constant density ν on 240 cells found by the optimiser, rationalises it,
    and computes exactly the supremum of each of the four signed-sum densities. These are piecewise quadratic, and
    the maximum is taken over every piece. The result is max = 0.248683.
    Why this is a barrier. Take any solution-free sets A_N with k^3/N → ρ, and pass to a weak limit ν of the
    uniform measures on A_N/N. All four signed sums then have density <= 1/ρ, by the counting in Lemma 1 and its
    analogues for flipping x or y, whose exceptional triples number O(k^2). These four density bounds are the
    information that coarse-grained arguments use. Refining by residue classes adds nothing, because an
    equidistributed set satisfies the refined bounds whenever it satisfies these. The explicit ν satisfies the
    four bounds with 1/ρ = 0.248683, so they cannot rule out ρ = 4.0212. ∎

Remarks.
1. The sign flip is essential. Among the four sign patterns, only x+2y-3z has coefficient sum 0, so only it
   has mean exactly 0. For S = X+2Y+3Z the mean is not fixed, and the same argument only gives H >= 0.1834
   (or 0.1855 with the skewness term). The exact mean zero is what makes the symmetric reduction work.
2. An independent and simpler qualitative argument shows that the counting constant 6 is not attained by the
   limit model. If X+2Y+3Z were exactly uniform on [0,6], then φ(t)φ(2t)φ(3t) = e^{3it} sin(3t)/(3t) would hold
   for real t. The right side vanishes at t = π/3, so φ vanishes at π/3, 2π/3 or π. But then the right side
   would vanish at π/6, 2π/9 or π/2 respectively, and it does not. Lemma 3 makes this quantitative.

COMPUTATION (all scripts and outputs in this folder; Python 3.11 with numpy and sympy on Windows; every run took
under 10 minutes):
- verify_kurtosis_bound.py (output verify_kurtosis_bound_output.txt): the exact computations behind Lemma 3 and
  Theorems 1 and 2(a).
  - Sturm root counts: F(·, L_0) and F(·, L_0) + 10^{-7} have no root in [0, 1/2]. F(1/10, L_0) = -1.57·10^{-6},
    and the grid maximum is -1.66·10^{-7}.
  - The closed form of Φ(B_r).
  - m̄ = 0.119116 and the threshold k >= 533, with 532^3 < (6000/1127)·3·10^7.
  - L* and a* to 30 or more digits, and F > 0 just above L*.
  - The cumulant identity behind Lemma 2.
  - Item 3 of the output checks the algebra of an earlier, longer reduction (no root-sum or mean-zero asymmetric
    3-piece sets). It is not needed after the symmetrisation step.
- check_extremal_lemma.py (output check_extremal_lemma_output.txt): projected-gradient ascent with no symmetry
  imposed agrees with max_a F(a,L), for example -3.8826e-4 vs -3.8818e-4 at L = 0.55, and 2.0667e-4 vs 2.0674e-4
  at L = 0.57.
- sanity_discrete.py (output sanity_discrete_output.txt): runs on greedy solution-free sets (N up to 60000, k up
  to 16) and on the brief's moment-curve sets A_{p,T}, rebuilt here for p = 7, 13, 19, 31, 43. For each set it
  checks, in exact arithmetic:
  - the set has no solution: #values = k^3 - C(k,2);
  - pattern-Z collisions occur only on the diagonal, at 0;
  - Kurt(T) >= 2, and Kurt(T'') >= 2 - 2/k^2 for the smoothed variable of the proof;
  - the inequality of Theorem 1.
  All checks pass.
- minmax_density.py and minmax_multi.py (outputs minmax_*.json): numerical minimisation of the coarse-grained
  problem over piecewise-constant ν.
  - Single pattern: inf ||density of X+2Y+3Z||_∞ ≈ 0.2416 (M = 480 cells; 10 multistarts at M = 120 all give
    0.2425–0.2547).
  - Four patterns: ≈ 0.2487 (M = 240).
  - The near-optimal ν has three clumps near 0, 1/2 and 1.
- exact_barrier.py (output exact_barrier_output.txt): exact suprema for the M = 240 four-pattern ν are 0.248681,
  0.248681, 0.248682 and 0.248683, giving barrier 1/m* >= 4.0212. For the M = 60 ν the barrier is 3.990.
- Exploratory only, not used in any proof:
  - kurt_explore.py and kurt_explore2.py: the pattern + kurtosis bound (0.1834 and 0.1855) and skew penalties.
  - moment_relax.py and its variants (_odd, _noloc, _Z), and d6_symZ.py: degree-6 and degree-8 Hausdorff-moment
    relaxations, searched heuristically over bang-bang densities. The frontiers are H ≈ 0.195 for degree 6 with
    the support constraint (≈ 0.187–0.189 without it) and ≈ 0.21–0.22 for degree 8. So higher moments would
    improve the constant further, but their reduction is not monotone and they were not made rigorous.
  - cell_relax.py: coarse cell discretisations with exact containment give nothing above 1/6 for n <= 4 cells.

STILL MISSING:
- The exponent. Zhao's question, N^{1/3-o(1)} versus N^{1/3-ε}, is untouched. By Theorem 2(b), no
  coarse-grained argument can prove g(N) = o(N^{1/3}), or even lim sup g^3/N < 4.02. An exponent gain would need
  fine-scale arithmetic input, for example a multi-scale use of the swap and diagonal coincidences. None was
  found.
- The optimal constant of the coarse-grained method (numerically ≈ 4.03, so g(N) <~ 1.59·N^{1/3}) is not proved.
  This would need a computer-assisted solution of a nonconvex min-max problem in ν.
- Cheaper rigorous gains look possible:
  - degree-6 and degree-8 moment relaxations, heuristically H ≈ 0.195–0.21, i.e. a constant ≈ 4.8–5.1;
  - coupling Lemma 2 with the "diagonal clump" inequality: for disjoint intervals J_i of length w,
    Σ ν(J_i)^3 <= P(|T| <= 3w) <= 6wH. Kurt(T) = 2 forces X to be two-point, which this inequality forbids.
  Neither was carried out rigorously.
- The constant 533 and the range N >= 3·10^7 in Theorem 1 are not optimised. Below that range the counting bound
  (6N)^{1/3} + O(1) applies.
