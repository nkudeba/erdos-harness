# Triage D: theoretical CS, Boolean functions, automata and words (30 Dec 2026)

## The landscape in December 2026: read this first

The famous Boolean-function conjectures were picked off during 2026, many with AI involved. That is why this list favours mid-profile problems that have a finite or computational way in.

- **Aaronson–Ambainis.** PSI says its research system, running an unreleased Anthropic model, proved it, with a Lean check (Nov 2026). Papers: arXiv 2611.09773; expositions and shorter proofs in 2611.11626 and 2611.12795.
- **Courtade–Kumar.** At least three proofs appeared in Sep–Nov 2026, one formalised in Lean (2609.24184, 2609.24931, 2609.26444).
- **Weak Gotsman–Linial, O(d√n).** MathWorld reports a proof by OpenAI (Sep 2026, a GitHub preprint). I have not verified it.
- **Rational degree vs degree.** Solved Jan 2026: deg ≤ Õ(rdeg³) (ECCC TR26-005).
- **R(f) ≪ C(f).** Solved by Ben-David–Kothari (Sep 2026, 2609.15063).
- **D vs R.** Kothari improved the exponent to D = O(R^2.943) (2 Dec 2026, 2612.04325).
- **Randomized evasiveness.** A claimed Ω(n^{3/2}) lower bound appeared (Dec 2026, 2612.06110).
- **Planar Weisfeiler–Leman dimension.** Claimed to be 2 (Dec 2026, 2612.02788).
- **Additive-square-free words.** Gabrić–Shallit (Nov 2026, 2611.24441).

OpenAI says it posed about 4,000 problems to its internal model. Assume every item on O'Donnell's 2012 list (arXiv 1204.6447) has been tried by AI labs. Only published results count as crowding below.

## Ranking

| # | Problem | Rating (0–10) |
|---|---|---|
| 1 | Srinivasan: PTF sparsity of inner product mod 2 is 3^n | 3 |
| 2 | Turán: sensitivity of graph properties ≥ n−1 | 3 |
| 3 | Reset threshold ≤ n−1 for strongly connected aperiodic automata | 3 |
| 4 | Gopalan–Servedio: linear Fourier coefficients vs degree | 2 |
| 5 | Sensitivity of transitive functions is Ω(n^{1/3}) | 2 |
| 6 | Benjamini–Kalai–Schramm: W^{≤1}[LTF] ≥ 2/π | 2 |
| 7 | Monotone total functions: D(f) = O(Q(f)²)? | 2 |
| 8 | Kahn–Kalai–Linial coalitions: n/log n vs n/log² n | 1 |
| 9 | Query-measure exponents: D = O(bs²), bs = O(s²) | 1 |
| 10 | The language of primitive words is not context-free | 1 |

---

### 1. Srinivasan's question: the PTF sparsity of IP mod 2

- **Source.** O'Donnell, *Open Problems in Analysis of Boolean Functions*, Problem 23 (Srinivasan 2010). Servedio asked a stronger question: is PTF sparsity multiplicative under products f(x)g(y)?
- **Statement.** Does every polynomial threshold function (PTF) for IP_{2n}: {−1,1}^{2n} → {−1,1} need at least 3^n monomials χ_S?
- **Known results.**
  - Upper bound 3^n. IP_2 has a 3-monomial PTF, sign(1+a+b), and tensoring gives 3^n. I checked by hand that 3 is optimal for n = 1.
  - Lower bound 2^n from Bruck's spectral bound (1990), since IP is bent. I could not see the exact constant; the abstract confirms only a spectral term-count bound.
  - In the {0,1} basis, the 2^n bound is tight (Basu et al., math/0702773).
- **Gap.** 2^n vs 3^n.
- **Wall.** None. This is sparsity of a single explicit PTF, not a threshold-circuit lower bound in general.
- **Ways in.**
  - Minimum sparsity for a fixed n is a mixed-integer program with 4^n binary variables and 4^n constraints. For IP_6 (64 monomials, target 27) it should be easy; IP_8 (256, target 81) is plausible with symmetry reduction.
  - Sezener–Oztop (Neural Computation 2015) computed exact minimum densities in low dimension, so IP_4 = 9 is likely already known.
  - A value below 27 or 81 settles the question negatively. If the minima hold, a pattern in the dual certificates (Gordan/LP duality on fixed supports) might tensorise.
  - The answer could go either way.
- **Crowding.** No paper after 2010 addresses it.
- **Rating: 3.** The chance is mostly on the "false" side.

### 2. Turán's conjecture on the sensitivity of graph properties

- **Source.** Turán 1984. Restated as open by Karpas (arXiv 1609.05320), who is "agnostic about the veracity".
- **Statement.** Every non-trivial graph property f: {0,1}^{C(n,2)} → {0,1} (invariant under relabelling vertices) has s(f) ≥ n−1. "Has a vertex of degree n−1" shows this would be tight.
- **Known results.**
  - Turán: ⌊n/4⌋.
  - Sun 2011: 6n/17.
  - Karpas 2016: ⌊n/2⌋, but only for sufficiently large n, with no explicit threshold.
  - Wegener: n−1 for monotone properties.
  - Karpas also states a weaker Conjecture 2 for minterm properties.
- **Gap.** Constant factor 1/2 vs 1. Small n is not covered at all.
- **Wall.** None.
- **Ways in.**
  - A SAT/ILP search for a counterexample: choose a set P of isomorphism classes so that every graph has fewer than n−1 boundary flips. The number of classes is 156, 1,044 and 12,346 for n = 6, 7, 8. One counterexample refutes a 40-year-old conjecture.
  - Karpas's case analysis around a minimal 1-graph might be sharpened.
  - Huang's s ≥ √deg combined with degree lower bounds for graph properties gives a linear bound, but with a poor constant.
- **Crowding.** No papers since 2016. No AI hits.
- **Rating: 3.**

### 3. Strongly connected aperiodic automata reset in n−1 steps

- **Source.** Volkov, *List of results on the Černý conjecture* (arXiv 2508.15655v4, state of the art at 13 Jan 2026), entry B2.
- **Statement.** A synchronizing automaton is aperiodic if its transition monoid has no nontrivial subgroups. Conjecture: a strongly connected, synchronizing, aperiodic n-state automaton has a reset word of length at most n−1.
- **Known results.**
  - Upper bound n(n−1)/2 (Trahtman), improved to ⌊n(n+1)/6⌋.
  - The conjecture has been checked exhaustively for 2 letters with n ≤ 11 and 3 letters with n ≤ 7.
  - Without strong connectivity, n + ⌊n/2⌋ − 2 is attained.
- **Gap.** Linear vs quadratic.
- **Wall.** None. This is a special case of Černý, but with a much stronger target.
- **Ways in.**
  - Aperiodic monoids have strong structure (star-free languages, Krohn–Rhodes, Green's relations with trivial H-classes). An induction on rank might give "one fresh letter lowers the rank by one".
  - The exhaustive data can supply extremal examples to study.
  - A counterexample at larger n is also conceivable.
- **Crowding.** Low. The new survey by Szykuła (arXiv 2608.24245, Aug 2026) does not even list it.
- **Rating: 3.**

### 4. Gopalan–Servedio: linear Fourier coefficients vs degree

- **Source.** O'Donnell's list, Problem 20. Jha (arXiv 1611.01029) gives reformulations.
- **Statement.**
  - Strong form: for Boolean f of degree d, Σ_i f̂(i) ≤ Σ_i Maĵ_d(i) ≈ √(2d/π).
  - Weak form: Σ_i f̂(i) = O(√d).
- **Known results.**
  - Only the trivial bound Σ f̂(i) ≤ I[f] ≤ d.
  - √d holds for depth-d decision trees (O'Donnell–Servedio) and for parity decision trees (arXiv 1506.01055).
- **Gap.** d vs √d.
- **Wall.** None.
- **Ways in.**
  - Degree-d Boolean functions depend on at most about 6.6·2^d variables (Chiarelli–Hatami–Saks), so the strong form is a finite check for each d. Exhaustive or SAT search at d = 2, 3, 4 could refute it.
  - On the weak side, the hypercontractive and Bernstein–Markov tools developed in 2020–26 may help.
- **Crowding.** No papers 2023–26 found. It is likely in AI labs' problem pools.
- **Rating: 2.** Higher if the strong form is false at small d.

### 5. Sensitivity of transitive functions

- **Source.** Turán's 1984 question, in the line followed by Chakraborty (cs/0501026). Listed as open by Chaubal–Gál (ECCC TR20-134) and by Chakraborty–Kayal–Paraashar (arXiv 2103.12355; DMTCS 2025).
- **Statement.** Every non-constant f that is invariant under a transitive group acting on its n variables has s(f) = Ω(n^{1/3}).
- **Known results.**
  - Chakraborty's cyclically invariant function has s = Θ(n^{1/3}), so n^{1/3} would be tight.
  - Sun proved bs ≥ n^{1/3}. With Huang this gives s = Ω(n^{1/12}), the bound as CKP state it.
  - Ω(n^{1/3}) is proved for minterm-transitive functions, and for the classes treated by Chaubal–Gál.
- **Gap.** Exponent 1/12 vs 1/3.
- **Wall.** None.
- **Ways in.**
  - A Huang-style signed-adjacency argument restricted to orbits.
  - Lift Sun's block argument to sensitivity using the transitivity.
  - Iterated Kushilevitz functions show the route through degree alone cannot reach 1/3, since deg can be about n^{0.61}.
- **Crowding.** Low; the last revision was Jul 2025.
- **Rating: 2.** An improved exponent is plausible; the full statement is harder.

### 6. Benjamini–Kalai–Schramm: level-1 weight of LTFs

- **Source.** Benjamini–Kalai–Schramm 1999; O'Donnell's book.
- **Statement.** For every linear threshold function (LTF), W^{≤1}[f] ≥ 2/π (≈ 0.6366). Majority shows this would be tight.
- **Known results.**
  - Gotsman–Linial: 1/2.
  - De–Diakonikolas–Servedio: 1/2 + c.
  - Fang–Wang: 0.55100929 (arXiv 2608.27908, revised Nov 2026).
  - Majority is Least Stable is false for every odd n ≥ 5, and Kamath–Kumar–Manurangsi (ECCC TR26-063) map where it fails. That does not affect this asymptotic statement.
- **Gap.** 0.551 vs 0.637.
- **Wall.** None.
- **Ways in.**
  - De–Diakonikolas–Servedio give an algorithm that computes the optimal constant to ±ε, so it is effectively a finite computation.
  - Their structural split (regular tail plus a few heavy head weights) suggests a proof that combines interval-arithmetic verification of the head cases with a Berry–Esseen bound for the tail.
- **Crowding.** Medium; there is active 2026 work.
- **Rating: 2.**

### 7. Monotone total functions: D(f) = O(Q(f)²)?

- **Source.** Aaronson–Ben-David–Kothari–Rao–Tal (arXiv 2010.12629), §7 Q6. An earlier note by Aaronson also conjectures O(T²).
- **Statement.** For monotone total f, is the deterministic query complexity at most quadratic in the bounded-error quantum query complexity?
- **Known results.**
  - D = O(Q⁴): Beals et al. for monotone f; ABKRT for all f.
  - AND∘OR gives D = Q².
- **Gap.** Exponent 2 vs 4.
- **Wall.** None.
- **Ways in.**
  - For monotone f, s = bs = C and D ≤ C₀C₁, so it would suffice to show Q = Ω(√(C₀C₁)).
  - That is exactly the certificate barrier (Špalek–Szegedy): adversary methods cannot exceed it. Whether they reach it for monotone f is a crisp sub-question.
- **Crowding.** Experts are active on neighbouring relations (Kothari 2026).
- **Rating: 2.**

### 8. Kahn–Kalai–Linial coalitions

- **Source.** Kahn–Kalai–Linial 1988, Ajtai–Linial 1993, Ben-Or–Linial. Ivanov–Viola (arXiv 2406.19467) still describe the problem as open.
- **Statement.**
  - Kahn–Kalai–Linial: every balanced f has a coalition of size O(n/log n) with influence 1−ε.
  - Ajtai–Linial: some f resists all coalitions of size cn/log² n.
  - Question: which bound is the truth?
- **Gap.** One log factor.
- **Wall.** None.
- **Ways in.** Better random constructions (iterated or tribes-of-tribes variants); a sharpened Kahn–Kalai–Linial argument for coalitions.
- **Crowding.** Medium. Chattopadhyay–Gurumukhani resolved Friedgut's coalition conjecture in Sep 2026 (2609.16401); that is adjacent work.
- **Rating: 1.**

### 9. Query-measure exponents: D = O(bs²) and bs = O(s²)

- **Source.** ABKRT §7, Conjecture 1 and Q2. Called a "major open problem" by several surveys.
- **Known results.**
  - D ≤ bs³, with best separation bs².
  - bs ≤ s⁴ (Huang), with best separation about s² (Rubinstein, Ambainis–Sun).
- **Wall.** No barrier. However, Chugh–Podder–Sanyal (arXiv 2209.08042) show that improving D vs bs is equivalent to bounds for communication under every bipartition. They prove the quadratic bound for graph properties and "zebra" functions.
- **Crowding.** High among experts in Sep–Dec 2026 (Kothari; Ben-David–Kothari). An alphaxiv item dated 20 Dec 2026 claims bs ≤ 19 for degree-6 functions.
- **Rating: 1.** Very significant, but not a one-week problem.

### 10. The language of primitive words is not context-free

- **Source.** Dömösi–Horváth–Ito 1991; Shallit's CoWiki. Restated as open by Amarilli et al. (arXiv 2510.08127, Oct 2025).
- **Statement.** Over {a,b}, the set Q of primitive words (words that are not proper powers) is not context-free.
- **Known results.** Q is not deterministic context-free and not unambiguous context-free.
- **Wall.** No complexity barrier, but there is a concrete obstacle. Kászonyi–Katsura showed that Q ∩ (ab*)^m is context-free for some m, which defeats pumping on simple bounded slices.
- **Ways in.** A new non-context-freeness criterion: interchange-lemma variants, or Parikh-image or density arguments on non-bounded slices.
- **Crowding.** Low, but it is indexed on Emergent Mind's open-problem list.
- **Rating: 1.** Big and meaningful, with few ways in.

---

## Rejected (one line each)

- **Aaronson–Ambainis; Courtade–Kumar; weak Gotsman–Linial:** claimed solved in 2026 (above). The strong form of Gotsman–Linial is false (Chapman 2018).
- **Majority is Least Stable; NICD with erasures; Servedio–Tan–Verbin:** refuted (Jain 2017; Ivanisvili–Xie 2025; Kane 2012).
- **Tomaszewski, PFR, the Bernoulli conjecture, triangle removal in F₂ⁿ:** solved (2020, 2023, 2014, 2017).
- **Rational degree; R ≪ C; planar WL dimension; additive squares:** solved or claimed in 2026. Additive-square follow-ups are crowded (2610.02215, 2611.17999).
- **R vs Q for total functions (exponent 3 vs 4):** hard, expert-crowded.
- **Randomized evasiveness Ω(n²):** active (Ω(n^{3/2}) in Dec 2026) and far from settled.
- **Separating words:** Õ(n^{1/3}) vs Ω(log n), with no route to settling it. 2026 papers 2609.08191 and 2608.30928; an O(log² n) claim from 2025 was withdrawn.
- **Log-rank conjecture (and the XOR version):** decades old; O(√rank) (Sudakov–Tomon). Not a one-week problem.
- **Fourier entropy–influence; Mansour:** famous, probably saturated by AI, no finite way in.
- **Exact minimum max-degree of half-plus-one induced subgraphs of Q_n:** settled at ⌈√n⌉ (Chung–Füredi–Graham–Seymour construction plus Huang).
- **Linear minimum sensitivity of k-uniform hypergraph properties:** done (Li–Sun). The residual exponent questions are minor.
- **Ternary 3-abelian squares:** avoidable (Rao, WORDS 2013). Ternary 2-abelian squares are unavoidable.
- **"Primitive groups synchronize non-uniform maps":** refuted (Araújo et al. 2015).
- **Černý conjecture itself:** best bound about 0.1654n³ (Shitov); no route.
- **Runners-up from the same area:**
  - The Szykuła–Vorel bound for Eulerian automata, ⌊(n²−3)/2⌋. Szykuła improved the upper bound to n² − n log₂ n + O(n) in 2026, so it is active.
  - The 2n−2 avoiding-word conjecture (Szykuła 2026): linear vs quadratic, hard.
- **Hatami–Hatami constant-cost questions (rect ≥ κ(R), BPP₀ ⊆ UPP₀):** fast expert progress in 2024–26 (Göös, Harms et al.); runner-up.
- **QMA vs QCMA relative to a classical oracle:** heavily crowded.
- **Walled:**
  - Hatami's quadratic uncertainty principle and the constant-degree hypothesis (ACC lower bounds).
  - Matrix rigidity (circuit lower bounds).
  - Sakoda–Sipser (L vs NL on short inputs).
  - Asser's spectrum problem (equivalent to NE = coNE).
- **Generalized star height; dot-depth decidability:** no way in; the latter is expert-crowded (Place–Zeitoun).
- **Recursive 3-majority randomized complexity:** the gap is in a constant base (about 2.59 vs 2.65), and no closed form is expected, so there is nothing to "settle".
- **Logic and set-theory lists:** no elementary combinatorial candidate passed. The reverse-mathematics Ramsey questions are not elementary, and the finite-model-theory ones are walled or were just solved (planar WL).
