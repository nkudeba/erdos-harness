# cg16x-5: the minor-arc mass for x+2y+3z = x'+2y'+3z' (Zhao's question, Green's OP 16)

## VERDICT
**partial.**
- (1) I checked the ANSWER-x3 reduction. It is correct, but one point needs correcting: no lower bound on c is proved. The value 0.5615 is the random-polynomial value, not a theorem.
- (2) Not achieved. I found no unconditional lower bound on the minor-arc mass m, so no constant below 1.59 or 1.7461.
- (3) Done, with explicit examples. Jensen's bound m >= c³ is exactly optimal for the information a Mahler-type argument uses, so such an argument can never get past the c > 0.6031 threshold. Even at the random law Exp(1) the best such bound is at most 0.1856 < 0.2195.

## RESULT
1. **Check of x3 (task 1).**
   - Theorem C is correct: m = 1 − ρQ + o(1), with major arc = the central arc |t| <= K/N only (K → ∞ slowly), and threshold m_* = 1 − 4.0212·0.194117 = 0.21942, i.e. c_* = 0.60315.
   - Theorem M is correct as a conditional statement: m >= c³ − o(1) with c = liminf M(F_A)²/|A|.
   - Correction: nothing is proved about c. Not even c > 0 is known for valid (or Sidon) sets, since M(F) >= 1 only gives c >= 1/k. Every tested valid set has c ≈ 0.565–0.583 < 0.603.
   - Two remarks.
     - m = 1 − ρQ is an identity between two coarse quantities. So any lower bound on m is a coarse upper bound on ρQ in disguise, and it must come from non-coarse input.
     - With only the rigorous Q >= 1/6, a proved m0 > 0.11269 (c > 0.48301) would already beat the refereed 6000/1127. For example c = e^{−γ} would give ρ <= 4.938, constant 1.7029. Beating the coarse barrier 4.0212 needs m0 > 0.2194, and that step uses x3's numerical min-max V(c).
2. **Theorem B1 (Jensen is sharp for Mahler-type information; proved, closed form).**
   - Statement. For every c in (0,1) there is an explicit 4-atom law μ_c and a coupling (U1,U2,U3) with:
     - every U_i ~ μ_c;
     - E U = 1 and E U² = 2 (the Sidon moments);
     - E log U = log c (the Mahler ratio);
     - E U_iU_j = 1 for all three pairs (validity, Lemma P);
     - U1U2U3 ≡ c³.
   - Hence the infimum of E[U1U2U3] under exactly this information is c³.
   - The coupling also satisfies the third-moment lower bound E u³ >= 6 − ρC₃(ν) that integrality provides, whenever ρ >= 1.63 (at c = e^{−γ}) or ρ >= 0.79 (at c = 0.6031). So it satisfies it at ρ ≈ 4.
   - It is realised with exact dilation structure x ↦ 2x, 3x on Z_M^*. For example M = 160681 and c = 1 − √(19/99) = 0.56191, with U(x)U(2x)U(3x) = c³ for every x and every listed identity exact.
   - Since c ranges over all of (0,1), the currently provable minor-arc statistics imply no positive lower bound on m at all.
3. **Theorem B2 (random law; LP, solution verified independently).** There is a coupling with exactly Exp(1) marginals (so c = e^{−γ}) and E u_iu_j = 1 for which E[u1u2u3] = 0.18563 < 0.2195. So knowing that the law is exactly the random one does not help.
4. **Self-cap (trivial but decisive).** Every valid A satisfies c(A)³ <= m(A) + o(1) = 1 − ρQ + o(1).
   - So "c > 0.603 for near-extremal sets" is strictly stronger than the conclusion it is meant to prove.
   - Near-extremality pushes c down, not up.
5. **What would suffice (conditional; it shows what is missing).**
   - Weighted Jensen (Theorem W, proved): m >= exp(∫ u(t)u(2t) log u(3t) dt) − o(1) = c·exp(Cov(W, log u)) − o(1). On all known valid sets this is 0.57–0.82, but its covariance term is not controlled.
   - If the three dilates were pairwise independent Exp(1) on the minor arcs, then m >= 0.4646. This is a rigorous LP lower bound, up to solver tolerance, above 0.2195.
   - LP upper bounds for the infimum (not rigorous lower bounds), all with Exp(1) marginals:
     - with the single extra pair moment E u_i²u_j = 2: 0.379;
     - with mean independence: 0.477.
   - These need pair statistics beyond correlation, for example the 3-AP-type counts #{(a1−a2)+(a3−a4) = 2(a5−a6)} at their random value. Validity does not control them.
6. **Numerics (task: actual minor-arc masses).**
   - Every greedy, random-greedy, base-14 and quarter test set has ρ <= 0.56 and m_K ≈ Σr²/k³ − ρQ ≈ 1 (for example base-14 with k = 37: m = 1.0263 = 1 + 1/k − 1/k²).
   - The densest known sets ({0,1,7}, {0,1,19,23}, {0,1,8,47,53}, ρ = 3.38, 2.67, 2.31) have m_1 = 0.43, 0.69, 0.72 and c = 0.645, 0.606, 0.651.
   - In the cyclic model the perfect set {0,1} mod 7 attains Jensen equality exactly: m_cyc = (6/7)c³ = 0.1071, c = 1/2.

## KEY IDEA
- A Mahler-type argument sees the three dilates u_j = |F(jt)|²/k on the minor arcs only through a few statistics:
  - the common law of u, in particular its Mahler ratio c = exp E log u;
  - the Sidon moments E u = 1, E u² = 2;
  - the pair correlations E u_iu_j = 1. These are the only pair statistics validity fixes, through Lemma P.
- The triple moment m = E u1u2u3 is a functional of the joint law. The question therefore becomes a moment-constrained multi-marginal transport problem: minimise E[XYZ] over couplings.
- The answer is exactly c³. Jensen equality needs XYZ ≡ c³. Mix the constant triple (c,c,c) with cyclic rotations of one spread triple (p,q,r), pqr = c³.
  - The three moment constraints then fix the mean m of the spread triple, its pair-sum e, and the mixing weight w.
  - A discriminant computation shows that p, q, r are real and positive for every c.
- The coupling is cyclic, so it is realised exactly by a function on Z_M^*:
  - choose a cubic character ψ of the subgroup ⟨2,3⟩ with ψ(2) = ω and ψ(3) = ω²;
  - then 1 + ψ(2) + ψ(3) = 0, so log U can lie in the kernel of h ↦ h(x) + h(2x) + h(3x).
- On the circle T this kernel is trivial (Lemma E), so exact equality is impossible there. That is the only loophole, and it is ergodic rather than arithmetic.
- Exp(1) marginals are not log-mixable, so the exact random law gives a little more than c³ = 0.177. The gain is to 0.186 only, and pair correlations add almost nothing.
- Full pairwise independence would give >= 0.46. So the missing input lies in pair statistics beyond correlation, or in genuinely triple structure, plus a lower-tail (Mahler) bound. Validity provides none of these.

## PROOF

### 0. Notation (as in x3)
- A ⊂ [N] valid, k = |A|, ρ = k³/N, F(t) = Σ_{a∈A} e(at), u(t) = |F(t)|²/k, G(t) = F(t)F(2t)F(3t).
- r(n) = #{(x,y,z) ∈ A³ : x+2y+3z = n}.
- 𝔪 = {t ∈ T : |t| > K/N}, with K → ∞ and K = o(N^{1/3}).
- m = k^{−3} ∫_𝔪 |G|² = ∫_𝔪 u(t)u(2t)u(3t) dt.

### 1. Verification of the x3 reduction (task 1)

**(a) Parseval and Theorem R / Lemma P.** Σr² = k³ + k² − k: the k³ − k(k−1) singletons, plus the C(k,2) swap values with r = 2. I re-checked this exactly on all 15 test sets (minor_mass.py, "Parseval=True").

**(b) Central arc.**
- Along a subsequence A/N → ν weakly, G(θ/N)/k³ → φ_ν(θ)φ_ν(2θ)φ_ν(3θ) uniformly on |θ| <= K.
- Hence ∫_{|t|<=K/N}|G|² = (k⁶/N)(∫_{|θ|<=K}|φφ₂φ₃|² + o(1)).
- Plancherel with the convention e(x) = e^{2πix} gives ∫_R |φ_S|² = ∫ g_ν² = Q. If ν had an atom, Q = ∞ would contradict "central mass <= Σr² = k³(1+o(1))", so g_ν ∈ L².
- So m = 1 − ρQ + o(1). Correct.
- Taking only the central arc as the major arc is the right choice. Arcs near a/q with q >= 2 belong to 𝔪, and any bias of A mod q only increases m.
- Q_σ = ∫|φ(θ)φ(±2θ)φ(±3θ)|² does not depend on the sign pattern σ, since |φ(−θ)| = |φ(θ)|. Hence m_σ = m for all four patterns.

**(c) Threshold.**
- With x2's barrier measure (ρ_* = 4.0212, Q_* = 0.194117), m_* = 1 − ρ_*Q_* = 0.219417 and c_* = m_*^{1/3} = 0.603147. Correct.
- This is the value at which x3's numerical min-max V(c) starts to move (unchanged at c = 0.58, 3.934 at 0.62). That min-max is not certified.
- The rigorous route uses only Q >= 1/6 (Cauchy–Schwarz on an interval of length 6): ρ <= 6(1 − m0).
  - It beats 6000/1127 iff m0 > 1 − 1000/1127 = 0.112689, i.e. c > 0.483014.
  - For example c = 0.6031 would give, rigorously, ρ <= 4.684, constant 1.6731.

**(d) Theorem M.**
- t ↦ jt preserves Lebesgue measure on T, so ∫ log u(jt) dt = ∫ log u = log c_A for j = 1, 2, 3, where c_A := M(F)²/k.
- On the central arc, log(|G|²/k³) <= 3 log k, so it contributes at most (2K/N)·3 log k → 0, and dropping it only removes negative values.
- Jensen on 𝔪 (measure 1 − 2K/N) gives m >= c_A³ − o(1). Correct.

**(e) Correction to the brief.**
- Theorem M is conditional on c. No inequality M(F_A)² >= c|A| with c > 0 is known for Sidon or valid A. Integrality gives only M(F) >= 1, i.e. c >= 1/k.
- "c ≈ 0.5615" is e^{−γ}, the value for random polynomials: |F|²/k ≈ Exp(1) and E log Exp(1) = −γ.
- The tested valid sets have c ∈ [0.565, 0.583] (x3, and minor_mass.py: 0.5650–0.5833 for k >= 6). Their hypothesis c > 0.603 is false for every one of them.
- So the reduction is sound, but "the Mahler argument gives mass >= 0.177" is a heuristic, not a theorem.

### 2. Self-cap (Lemma S)
For every valid A, Jensen (1d) gives c_A³ <= m(A) + o(1) = 1 − ρ_AQ(ν) + o(1).

**Consequences.**
- Any valid family with ρQ >= 0.7806 has liminf c <= 0.6031.
- A proof of "c > 0.603 whenever ρ is near 4.02" immediately implies m > 0.2194, the target itself. The converse fails.
- The Mahler step is therefore never a reduction, only a strengthening. ∎

### 3. Theorem B1 (Jensen is optimal for Mahler-type information)

**Statement.** Fix c ∈ (0,1). Put
- m = 1 + 1/(3(1−c));
- e = (1+c)m − c;
- w = (1−c)/(m−c) = 3(1−c)²/(3(1−c)² + 1) ∈ (0,1);
- p, q, r = the roots of f(λ) = λ³ − 3mλ² + 3eλ − c³.

Then p, q, r are real, distinct and positive. Define the coupling (U1,U2,U3):
- with probability 1 − w it is (c,c,c);
- with probability w/3 each it is (p,q,r), (q,r,p) or (r,p,q).

Then:
- (i) every U_i has the law μ_c = (1−w)δ_c + (w/3)(δ_p + δ_q + δ_r);
- (ii) E U = 1 and E U² = 2;
- (iii) E log U = log c;
- (iv) E[U_iU_j] = 1 for all i ≠ j;
- (v) U1U2U3 = c³ almost surely, so E[U1U2U3] = c³.

**Proof.**
- *The roots.* disc(f) = c²(3c² − 6c + 4)²(1 + 4c + 2c² − 3c⁴)/(1−c)⁴ (exact, sympy, b1_disc.py).
  - 3c² − 6c + 4 = 3(1−c)² + 1 > 0.
  - 1 + 4c + 2c² − 3c⁴ >= 1 + 4c − c² > 0 on (0,1).
  - So f has three distinct real roots. The coefficients alternate in sign (m, e, c³ > 0), so by Descartes all three roots are positive.
- *(i), (v), (iii).* (i) follows from the cyclic symmetry, and (v) from pqr = c³. (iii) follows from (v) and (i): 3E log U = E log(U1U2U3) = 3 log c.
- *The spread triple.* Write s1 = p+q+r = 3m, s2 = pq+qr+rp = 3e, and p²+q²+r² = 9m² − 6e.
- *Mean.* E U = (1−w)c + wm = c + w(m−c) = 1.
- *Pair correlations.* Every pair of coordinates sees (pq, qr, rp) once each on the spread part. So E U_iU_j = (1−w)c² + we = c² + w(e − c²). Since e − c² = (1+c)(m − c), this equals c² + (1+c)(1−c) = 1.
- *Second moment.* E U² − E U_iU_j = w((9m² − 6e)/3 − e) = 3w(m² − e). Now m² − e = m² − (1+c)m + c = (m−1)(m−c), so this is 3(1−c)(m−1) = 1. Hence E U² = 2. ∎

Verified to 30 digits on the grid c = i/2000 (b1_closed_form_output.txt, 0 failures). At c = e^{−γ}: w = 0.365866, atoms 0.561459, 0.027588, 1.932053, 3.320650.

**Corollary B1′ (what it rules out).** Let 𝓘_c be the information:
- the three dilates share one law with E u = 1, E u² = 2 and E log u = log c;
- E u_iu_j = 1.

Then min E[u1u2u3] over 𝓘_c equals c³. So no argument whose input about the minor arcs is 𝓘_c can prove m > c³. To pass 0.2194 it must prove c > 0.6031: the task's threshold is exactly sharp for this class.

The free-law LP (lp_freelaw.py, 22-point log grid) independently returns min ≈ c³: 0.0915/0.0911, 0.1305/0.1250, 0.1812/0.1770, 0.2294/0.2194. The Jensen-surface LP is feasible for c from 0.30 to 0.80.

**Other provable statistics B1 respects.**
- The only extra moment facts I can prove on 𝔪 come from integrality at main-term order:
  - E u_i²u_j >= 2 − ρC_{iij}(ν), the local variance of the 2Z-valued count of i x1 + i x2 − j x3;
  - E u³ >= 6 − ρC₃(ν), with C₃ = ∫ g₃² >= 1/3 for the density of X1+X2+X3.
- At ρ ≈ 4 the first is <= 1, which Cauchy–Schwarz (E u_i²u_j >= (E u_iu_j)²/E u_j = 1) already gives for every coupling.
- B1 has E U³ = 5.457 at c = e^{−γ} and 5.739 at c = 0.6031. So it satisfies the second bound whenever ρC₃ >= 0.543 (respectively 0.261), which is guaranteed for ρ >= 1.63 (respectively 0.79).
- Its pair moments E U_i²U_j are 1.66, 1.66 and 2.72 at c = e^{−γ} (b1_extra_output.txt). These lie in the range observed on real valid sets, and are >= 1 as Cauchy–Schwarz requires.
- For p >= 4 the central arc dominates ∫|F|^{2p}, and integrality gives nothing on 𝔪.

**Cyclic realisation (exact dilation structure).**
- Let M be prime and H = ⟨2,3⟩ ≤ Z_M^*. Suppose the map 2^x3^y ↦ ω^{x−y} is well defined on H. If 2 = h^a and 3 = h^b for a generator h of H, this holds iff 3 | |H|, a ≢ 0 and a + b ≡ 0 (mod 3).
- For a prime with index I = [Z_M^*:H] and 1 <= j < 3I/4, take c = 1 − √(j/(3(I−j))), so that w = j/I.
- On I − j cosets set U ≡ c. On j cosets aH set U(ah) = (p,q,r)[ψ(h)].
- Since ψ(2h) = ψ(h)+1 and ψ(3h) = ψ(h)+2, U(x)U(2x)U(3x) = c³ for every x ∈ Z_M^*, and all the averages over x reproduce (ii)–(iv) exactly.
- cyclic_fake_output.txt:
  - M = 160681, |H| = 3090, I = 52, j = 19: c = 0.561914. All identities hold to 1e−15, and max_x |U(x)U(2x)U(3x) − c³| = 3e−17.
  - The same holds for M = 25309 (c = 0.5751) and M = 241 (c = 0.4227).
- So "dilates of one function" do not, in themselves, prevent Jensen equality.

**Lemma E (on T exact equality is impossible).**
- *Statement.* If u > 0, log u ∈ L¹(T) and u(t)u(2t)u(3t) = C a.e., then u is constant a.e.
- *Proof.* Let h = log u − (log C)/3. Then h(t) + h(2t) + h(3t) = 0, so ĥ(0) = 0, and ĥ(n) + ĥ(n/2)[2|n] + ĥ(n/3)[3|n] = 0 for n ≠ 0.
  - Write n = 2^a 3^b n′ with (n′,6) = 1 and induct on a + b.
  - Base case: ĥ(n′) = 0.
  - Inductive step: ĥ(2^a3^bn′) = −ĥ(2^{a−1}3^bn′) − ĥ(2^a3^{b−1}n′) = 0.
  - So ĥ ≡ 0. ∎
- *Why the loophole is probably empty.* Approximate equality would need sets that are approximately invariant under both ×2 and ×3, at scale 1/N, with measure about 0.63. For ×2 alone such sets exist, with error O(1/log N) at that scale. I did not prove a joint construction, and I did not prove a quantitative ergodic gain either. B1 therefore covers every argument that uses the dilates only through 𝓘_c. An argument exploiting the ergodic theory of ×2,×3 on T is not covered.

### 4. Theorem B2 (the exact random law)
- Discretise Exp(1) into n quantile bins, each with its conditional mean as the atom.
- Lifting: draw the bins (i,j,k) from an LP solution p, then draw the values independently from Exp(1) conditioned on each bin. This gives exactly Exp(1) marginals, E[XY] = Σ p x_ix_j and E[XYZ] = Σ p x_ix_jx_k. Every LP value is therefore attained by a genuine coupling.
- The "uncorr" LP (Exp(1) marginals and E u_iu_j = 1) gives E[XYZ] = 0.189604 at n = 24 and 0.185625 at n = 32.
- The n = 32 solution (B2_coupling_n32.npy) was re-checked outside the solver: marginal residual 1.4e−14, pair-correlation residual 1.4e−14, 69 atoms.
- For comparison, marginals alone give 0.1858 at n = 24, against Jensen's 0.1770.
- So at the random law, E u_iu_j = 1 adds about 0.004, and the bound stays below 0.2195. ∎

### 5. Theorem W (weighted Jensen) and the conditional LPs
**Theorem W.** m >= (1 − o(1))·exp(∫_T u(t)u(2t) log u(3t) dt). The same holds for the other two pairs.

**Proof.**
- Let w = u(t)u(2t). Then ∫_T w = 1 (Lemma P), and ∫_{central} w <= 2Kk²/N → 0.
- Jensen for the probability measure w·1_𝔪/∫_𝔪 w gives ∫_𝔪 w·u(3t) >= (∫_𝔪 w)·exp(∫_𝔪 w log u(3t)/∫_𝔪 w).
- Moreover ∫_𝔪 w log u(3t) >= ∫_T w log u(3t) − (2K/N)k² log k, since we drop only the positive part on the central arc. ∎

**Exact form.** Substituting s = 3t, ∫_T u(t)u(2t) log u(3t) dt = ∫_T W(s) log u(s) ds, where W(s) = (1/3)Σ_{j=0}^{2} u((s+j)/3)·u(2(s+j)/3) >= 0 and ∫W = 1. So the bound is c·exp(Cov(W, log u)).
- It beats c³ iff Cov(W, log u) > 2 log c (that is, > −1.15 at c = e^{−γ}).
- Observed values: 0.57–0.68 on all sets with k >= 6, and 0.64–0.82 on the three densest small sets (minor_mass_output.txt).
- In B1 it equals 0.054 < c³: the covariance is the uncontrolled quantity.

**Pairwise independence would suffice.**
- If the minor-arc dilates were pairwise independent Exp(1), then the bin indices are pairwise independent and uniform, and E[XYZ] >= Σ p a_ia_ja_k with a_i the left endpoint of bin i.
- That LP gives a rigorous lower bound of 0.46467 at n = 32 (HiGHS, solver tolerance). The attained upper bound is 0.58947. So m >= 0.4646 > 0.2195.
- The intermediate constraints, as attained upper bounds of the infimum at n = 20 (lp_pairstats_output.txt): E u_i²u_j = 2 → 0.379; mean independence → 0.477; log-mean independence → 0.515.
- With a free law with c = e^{−γ} plus E u_i²u_j = 2, the grid LP gives 0.248 (an upper bound only).
- None of these inputs is provable now. For example, E_𝔪 u²(t)u(2t) = 2 + (N_{3AP}(D) − coarse)/k³, where N_{3AP} counts nontrivial (a1−a2)+(a3−a4) = 2(a5−a6). D may be 3-AP-poor, and nothing in validity forbids it.

## COMPUTATION
All files are in C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\big\crux\cg16x-5\. They were run with Python 3.11 (numpy 1.24, scipy 1.11 HiGHS, sympy 1.12, mpmath 1.3). Each run took under 7 minutes.

- **b1_closed_form.py → b1_closed_form_output.txt.** Theorem B1 at 30 digits on c = i/2000: 0 failures.
- **b1_disc.py → b1_disc_output.txt.** The exact discriminant.
- **b1_extra_output.txt.** For B1: E U³, the weighted-Jensen value and E U_i²U_j.
- **cyclic_primes.py → cyclic_primes_output.txt.** 2975 primes below 3·10^5 admit ψ. The largest indices are 52 (M = 160681) and 37 (M = 25309).
- **cyclic_fake.py → cyclic_fake_output.txt.** The exact Z_M^* realisations of B1.
- **lp_couplings.py, lp_certify.py → lp_couplings_output.txt, lp_certify_output.txt.** B2 (0.1856, verified), and the pairwise-independence bracket [0.4647, 0.5895].
- **lp_pairstats.py → lp_pairstats_output.txt.** Which pair statistics would suffice.
- **lp_freelaw.py → lp_freelaw_output.txt.** Free law: min ≈ c³. The Jensen-surface LP is feasible for c ∈ [0.3, 0.8].
- **minor_mass.py → minor_mass_output.txt.** Actual minor-arc masses. MC uses 2·10^5 samples; c has error about ±0.002.

  | set | k | ρ | m_1 | m_4 | c | c³ | W-bound |
  |---|---|---|---|---|---|---|---|
  | {0,1,7} | 3 | 3.38 | 0.428 | – | 0.645 | 0.268 | 0.82 |
  | {0,1,19,23} | 4 | 2.67 | 0.692 | 0.384 | 0.606 | 0.222 | 0.64–0.70 |
  | {0,1,8,47,53} | 5 | 2.31 | 0.718 | 0.622 | 0.651 | 0.276 | 0.66–0.72 |
  | greedy N=10^3 | 8 | 0.56 | 0.945 | 0.901 | 0.579 | 0.194 | 0.59–0.61 |
  | greedy N=10^5 | 20 | 0.095 | 1.015 | 1.009 | 0.570 | 0.186 | 0.57–0.59 |
  | rgreedy N=2·10^5 | 21 | 0.048 | 1.033 | 1.033 | 0.570 | 0.185 | ≈0.60 |
  | base-14 m=8 | 37 | 1.1e−5 | 1.026 | 1.026 | 0.566 | 0.181 | 0.57–0.58 |
  | quarter p=109 | 12 | 7.6e−8 | 1.076 | 1.076 | 0.578 | 0.193 | ≈0.62 |

  - For tiny N, m_K with K >= N is meaningless (the "arc" exceeds the circle).
  - Empirical pair statistics on all sets: E u_iu_j = 1.00 ± 0.01 and E u_i²u_j between 1.67 and 2.16, i.e. random-like.
- **cyclic_real.py → cyclic_real_output.txt.** Densest cyclic valid sets (k = 2..7, ρ_cyc = 1.14 down to 0.21).
  - The perfect set {0,1} mod 7 has m_cyc = (6/7)c³ = 0.1071: Jensen equality.
  - The others have c_cyc = 0.544–0.633 and m_cyc = 0.49–0.91.

## STILL MISSING
- **An unconditional lower bound on m.** Nothing better than m >= 0 is proved. Any proof needs arithmetic input that validity does not provide in the form used so far. By B1, the currently provable statistics allow every c ∈ (0,1) and m = c³.
- **A lower bound on the Mahler ratio of valid or Sidon sets.** Even c > 0 is open. c > 0.4830 alone would beat 6000/1127 rigorously, but the self-cap shows that such a bound cannot follow from near-extremality.
- **The only routes not covered by B1/B2:**
  - (a) pair statistics beyond correlation, for example 3-AP counts in A − A at their random value. Pairwise independence would give m >= 0.4646.
  - (b) triple-level structure of (u(t), u(2t), u(3t)).
  - (c) a quantitative ergodic improvement of Jensen for the dilates on T. Lemma E gives strictness only. Whether B1 can be approximated on T by functions smooth at scale 1/N is open.
- **Not certified:** x3's min-max V(c), so the step "m0 > 0.2194 ⇒ constant below 1.59" is still numerical. The LP lower bound 0.4647 rests on HiGHS's tolerance, not on an exact rational dual certificate.
- **Not done:** Atlas and harness, because writing was confined to this folder.
