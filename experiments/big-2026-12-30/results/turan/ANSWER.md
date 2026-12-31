VERDICT: partial
RESULT: (computer-assisted) (1) Turán's conjecture holds for every 2 ≤ n ≤ 10: every non-constant graph property on n ≤ 10 vertices has s(f) ≥ n − 1. This is tight, by "has a vertex of degree n−1". (2) Every non-constant graph property on n ≥ 10 vertices has s(f) ≥ 9. Together: s(f) ≥ min(n − 1, 9) for all n ≥ 2. How this compares with what is known:
 - No computer verification for any n ≥ 4 was published before.
 - For n = 4..10, Sun's ⌈6n/17⌉ gives only 2, 2, 3, 3, 3, 4, 4.
 - For 11 ≤ n ≤ 22, the bound 9 beats every published explicit bound: Sun's ⌈6n/17⌉ ≤ 8 and Turán's ⌊n/4⌋ ≤ 5 there; Karpas's ⌊n/2⌋ has no explicit threshold; Alhamdan's bound needs n ≥ 1952.
 - No general (all-n, asymptotic) improvement: for large n this says nothing new.
KEY IDEA: Treat f as one bit per isomorphism class with the weighted constraints Σ_H w(G,H)[f(H)≠f(G)] ≤ s, where w(G,H) = #pairs e with G△e ≅ H, and refute the low classes one at a time by failed-literal probing (assume positive, unit-propagate, contradiction); a level induction (Lemma R) then gives f ≡ 0. For n ≥ 10 the restriction f⁰(H) = f(H ∪ K₁) has s(f⁰) ≤ s(f), so if σ(n−1) ≥ c, any f on n vertices with s(f) < c and f(∅) = 0 vanishes on every graph with an isolated vertex, and its minimum positive graph is isolated-free with between ⌈n/2⌉ and c−1 edges. This gives σ(n) ≥ min(σ(n−1), ⌈n/2⌉) for free, and the finitely many remaining cases (c = 9, n = 11..16) are killed by the same probing applied to the isolated-free candidate minimal graphs. The engine is lazy: neighbour lists of canonical codes are computed only when a class gets a value, with the reverse weight from double counting, w(G,H)·|Aut H| = w(H,G)·|Aut G|.
PROOF:
 Notation. σ(n) = min s(f) over non-constant properties f on n vertices. WLOG f(∅)=0, since s(1−f)=s(f).
 Lemma 0 (minimal positive graph). If f(∅)=0 and f ≢ 0, a positive G with the fewest edges has all |E(G)| deletions sensitive, so |E(G)| ≤ s(f).
 Lemma R (level induction). If s(f) ≤ s and f(G)=0 for every G with ≤ s edges, then f ≡ 0. This is Lemma 0 restated.
 Propagation rules. Each is a direct consequence of s(f,G) ≤ s and isomorphism invariance, given values already derived:
  (i) if f(G)=v and the derived neighbours with value ≠ v weigh D, then D ≤ s, and every underived H with D + w(G,H) > s has f(H)=v;
  (ii) if f(G) is underived and the derived neighbours with value 1 (resp. 0) weigh more than s, then f(G)=1 (resp. 0); if both, contradiction;
  (iii) (used only in the n ≤ 9 full runs) if the neighbours of G inside a block of classes already shown equal weigh ≥ s+1, that block equals f(G).
  Skipping deductions (level windows, budgets) is always sound.
 Probing. If assuming f(K)=1 and propagating yields a contradiction, then f(K)=0 in every solution. The fact is added and propagated.
 Theorem 1 (n ≤ 10). For n = 4..10 and s = n−2, the classes with ≤ n−2 edges are all forced 0, and Lemma R gives f ≡ 0.
  - n ≤ 9: by probing alone.
  - n = 10: 381 refuted probes leave only K₁,₈ ∪ K₁ and K₁,₇ ∪ K₂ among the 705 classes with ≤ 8 edges. Each of the three non-zero assignments to this pair propagates to a contradiction.
  - n = 2, 3 are trivial or by hand (see brief).
 Lemma 1 (restriction). For f on n vertices, f⁰(H) := f(H ∪ K₁) (H on n−1 vertices) is a graph property, and s(f⁰,H) ≤ s(f,H ∪ K₁). Each pair inside the first n−1 vertices that is sensitive for f⁰ at H is sensitive for f at H ∪ K₁. Hence s(f⁰) ≤ s(f).
 Theorem 2 (reduction). Let H(n,c) be the statement: no non-constant f on n vertices has f(∅)=0, s(f) ≤ c−1, and f = 0 on every graph with an isolated vertex. If σ(n−1) ≥ c and H(n,c) holds, then σ(n) ≥ c.
  Proof. Let f be non-constant with s(f) ≤ c−1 and f(∅)=0. By Lemma 1, s(f⁰) ≤ c−1 < σ(n−1), so f⁰ is constant, equal to f⁰(∅) = f(∅) = 0. Thus f vanishes on all graphs with an isolated vertex, contradicting H(n,c). ∎
 Lemma 3. H(n,c) holds whenever ⌈n/2⌉ ≥ c.
  Proof. In a counterexample, the minimum positive graph G is isolated-free, so |E(G)| ≥ ⌈n/2⌉. Lemma 0 gives |E(G)| ≤ c−1. ∎
  Corollary: σ(n) ≥ min(σ(n−1), ⌈n/2⌉).
 Scenario method for H(n,c).
  - In a counterexample, let m be the least edge count of a positive graph. Then ⌈n/2⌉ ≤ m ≤ c−1 (Lemmas 0, 3).
  - True facts: f = 0 on every class with < m edges and on every m-edge class with an isolated vertex.
  - Propagate these facts with s = c−1, then probe every isolated-free m-edge class K.
  - If every probe ends in a contradiction (or the facts alone contradict), no positive m-edge graph exists, which contradicts the choice of m.
  - If this happens for every m in [⌈n/2⌉, c−1], H(n,c) holds.
 Theorem 3. σ(n) ≥ 9 for all n ≥ 10.
  Proof. σ(10) = 9 by Theorem 1. H(n,9) holds for n = 11..16 by the scenario method (computation below; every scenario m and every candidate refuted). For n ≥ 17 it holds by Lemma 3. Induction on n with Theorem 2. ∎
 No GAP in the logic. Correctness rests on the code, which was cross-checked as described below.
 Side results (proved, minor):
  - Lifting identity: for H on j vertices, t = n−j and f_j(H) := f(H ∪ tK₁),
    s(f, H ∪ tK₁) = s(f_j, H) + t·#{v : f_{j+1}(H + pendant edge at v) ≠ f_j(H)} + C(t,2)·[f_{j+2}(H ∪ K₂) ≠ f_j(H)].
    So in a counterexample with f_j non-constant, j ≤ 10 and t ≥ 3, a witness H with s(f_j,H) ≥ j−1 has all pendant and isolated-K₂ extensions insensitive.
  - The tempting "gain" s(f) ≥ s(f⁰)+1 is false (6 properties at n=4 with s(f) = s(f⁰) = 3; test_gain.py). This is why the chain stops at 9 = σ(10).
  - Barrier notes:
    - Level-truncated relaxations (constraints only up to some edge level) are satisfiable, e.g. by "contains K₄"-like assignments (trunc.py). The probes must climb to dense levels.
    - Constraints on a fixed number of non-isolated vertices cannot exclude monotone-like local behaviour.
COMPUTATION (scripts in this folder; every run < 10 min, < 2 GB, Windows Python only):
 - canon.py: exact canonical form (individualisation–refinement with twin pruning) and canon_aut, which also returns |Aut G| = ∏|T|! over twin classes × the number of best leaves of the pruned tree.
   - test_canon.py: vs brute force (n ≤ 6), random relabellings (n ≤ 10).
   - test_aut.py: |Aut| vs brute force (n ≤ 6); Σ n!/|Aut| = 2^N over all classes for n ≤ 9.
   - verify_iso.py (a): relabelling invariance at n = 11..16.
 - gen.py: classes for n ≤ 9 (counts 4, 11, 34, 156, 1044, 12346, 274668) with multiplicities. verify_weights.py recomputes every weight: 0 discrepancies for n = 4..9.
 - dpll.py (full data, closure + propagation + probing): n = 4..9 forced f ≡ 0 without branching (n = 9: 270640 blocks, 92 s). Probes needed: n=6: 3, n=7: 4, n=8: about 30, n=9: about 45.
   - Sanity check: with bound n−1 the same code finds solutions for n = 4..8, and verify_solution.py re-checks them (max sensitivity exactly n−1).
   - window_sim.py: a second implementation confirms n = 9.
 - n = 10: lazy2.py (engine), lazy_cases.py (case split), verify_lazy.py (clean replay, verify10.log, 22 s). Decision list: certificate_n10.txt.
   - The replay loads 192466 cached neighbour lists and recomputes 1500 at random (0 mismatches).
   - The double-counting identity holds on all 4,057,758 cached pairs.
   - It re-derives the 381 refuted probes, the 703 forced zeros among the 705 low classes, and the 3 refuted cases.
 - n ≥ 11: lazy3.py (same engine, codes as Python ints of any size) and iso_free.py (scenario method). H(n,9) results:
   - n=11: 73 s (iso11.log)
   - n=12: 129 s (iso12.log)
   - n=13: 203 s (iso13.log)
   - n=14: 51 s (iso14.log)
   - n=15: 72 s (iso15.log)
   - n=16: 147 s (iso16.log)
   - All HOLD: every scenario m and every isolated-free candidate is refuted.
   - verify_iso.py: for each n = 11..16, 300 cached neighbour lists recomputed from random relabellings (0 failures). Double counting holds on every cached pair (about 24k–340k pairs per n), weights sum to C(n,2), and |Aut ∅| = n! (verify_iso.log).
 - Soundness (no false conflicts) on instances that have solutions:
   - soundness_test.py and soundness_test2.py: lazy2 vs the star property, the verified n ≤ 8 solutions, and [maxdeg ≥ k] at its exact sensitivity.
   - soundness_iso.py: the full scenario pipeline at s = n−1 (n = 11, and n = 12 with codes > 64 bits), where the star property is a genuine solution. All derived values agree with the star property: 62197 at n = 11 and 16989 at n = 12 (soundness_iso11.log, soundness_iso12.log). The probe K₁,ₙ₋₁ is not refuted.
 - Sanity check of the level enumeration: the class counts by edge number match the number of graphs with k edges, minus those needing more than n vertices (e.g. n=11, k=7: 177 − 5 = 172; n=16, k=8: 497).
STILL MISSING:
 - n = 11 exactly. A counterexample (s ≤ 9) needs either f⁰ ≢ const with s(f⁰) = 9 (a Turán-tight 10-vertex property), or f ≡ 0 on graphs with an isolated vertex. In the second case simple probing refutes all but 3 of the 249 candidate minimal graphs (iso11_c10.log). The survivors are one 7-edge graph with degree sequence 2³1⁸ and two 8-edge graphs with degree sequences 3²2¹1⁸ and 2⁵1⁶. Deeper (nested) probing, and a handle on the Turán-tight 10-vertex properties, would be needed.
 - Raising the uniform bound beyond 9 needs a base σ(n₀) ≥ 10, which needs exactly that.
 - A general proof (n − 1, or any constant above 2/3) remains open. Nothing here bears on large n beyond the explicit small range.
