VERDICT: partial
RESULT: (computer-assisted) (1) Turán's conjecture holds for every 2 ≤ n ≤ 11: every non-constant graph property on n ≤ 11 vertices has s(f) ≥ n − 1. This is tight, by "has a vertex of degree n−1". (n = 11 is new in FOLLOW-UP 2.) (2) Every non-constant graph property on n ≥ 11 vertices has s(f) ≥ 10. Together: s(f) ≥ min(n − 1, 10) for all n ≥ 2. (3) Classification of the tight case: for 5 ≤ n ≤ 9 there are exactly six Turán-tight properties (s = n−1): [Δ = n−1], [δ ≥ 1], [δ ≥ 1 ∧ Δ ≤ n−2] and their negations (n = 9 new in FOLLOW-UP 2; n = 10 open). How this compares with what is known (from memory, no literature search was allowed):
 - No computer verification for any n ≥ 4 was published before, as far as I know.
 - For n = 4..11, Sun's ⌈6n/17⌉ gives only 2, 2, 3, 3, 3, 4, 4, 4.
 - For 11 ≤ n ≤ 25 the bound 10 beats the published explicit bounds I know: Sun's ⌈6n/17⌉ ≤ 9 and Turán's ⌊n/4⌋ ≤ 6 there; Karpas's ⌊n/2⌋ has no explicit threshold; Alhamdan's bound needs n ≥ 1952.
 - No general (all-n, asymptotic) improvement: for large n this says nothing new.
 History of this file: the original run gave n ≤ 10 and min(n−1, 9) (sections below); FOLLOW-UP 1 reduced n = 11 and classified n = 5..8; FOLLOW-UP 2 (end of file) settles n = 11 through a new reduction (only "step (a)" at (11,9) is needed, not the n = 10 classification) and proves the n = 9 classification.
KEY IDEA: Treat f as one bit per isomorphism class with the weighted constraints Σ_H w(G,H)[f(H)≠f(G)] ≤ s, where w(G,H) = #pairs e with G△e ≅ H, and refute the low classes one at a time by failed-literal probing (assume positive, unit-propagate, contradiction); a level induction (Lemma R) then gives f ≡ 0. For n ≥ 10 the restriction f⁰(H) = f(H ∪ K₁) has s(f⁰) ≤ s(f), so if σ(n−1) ≥ c, any f on n vertices with s(f) < c and f(∅) = 0 vanishes on every graph with an isolated vertex, and its minimum positive graph is isolated-free with between ⌈n/2⌉ and c−1 edges. This gives σ(n) ≥ min(σ(n−1), ⌈n/2⌉) for free, and the finitely many remaining cases (c = 9, n = 11..16) are killed by the same probing applied to the isolated-free candidate minimal graphs. The engine is lazy: neighbour lists of canonical codes are computed only when a class gets a value, with the reverse weight from double counting, w(G,H)·|Aut H| = w(H,G)·|Aut G|. For n = 11 (FOLLOW-UP 2) the decisive new step is to split on T, the largest number of isolated vertices of a positive graph: the region of graphs with ≥ r isolated vertices is a full-data problem on k−r ≤ 9 vertices, and for T = 1 the function g(H) = f(H ∪ K₁) obeys the sharper bound s(g,H) ≤ ⌊9/2⌋ = 4 at graphs with one isolated vertex, which (with a short hand argument for the star K₁,₉) kills the last cases.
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
 - n ≥ 12 exactly (Turán's n−1): open. The uniform bound is 10 for n ≥ 11 (FOLLOW-UP 2); raising it to 11 needs σ(12) ≥ 11 (step (a) at (12,10) plus H(12,11)) and H(n,11) for n = 13..20.
 - TC(10) (the six Turán-tight properties at n = 10): step (a) at (10,9) is done except T = 4 (m = 9), T = 5 (m = 9), T = 6 (m = 6), T = 7, T = 8; M(10,9) is not done (FOLLOW-UP 2).
 - TC(n) for all n (the conjectured classification) and any general proof (n − 1, or any constant above 2/3) remain open; nothing here bears on large n beyond the explicit small range.
 - Literature status could not be checked (no web): "new" means new to me.

FOLLOW-UP (2026-12-31): n = 11 and the induction to 10. Outcome at the time: n = 11 NOT settled; reduced as below (SUPERSEDED: n = 11 is settled in FOLLOW-UP 2). Same rules, Windows Python only, every run < 10 min and < 2 GB. Logs are in n11/.
 Setting: f on 11 vertices, f(∅) = 0, s(f) ≤ 9, f non-constant (a hypothetical counterexample). m = least edge number of a positive graph, so 1 ≤ m ≤ 9 (Lemma 0).
 F1. Isolated-free case closed: the minimal positive graphs cannot all be isolated-free.
  - Scenario m (6 ≤ m ≤ 9). True facts: every class with < m edges is 0, and every m-edge class with an isolated vertex is 0. Each of the 249 isolated-free m-edge candidates (1, 7, 39, 202 for m = 6..9) is refuted.
  - 246 candidates fall to plain propagation. The 3 earlier survivors fall to one round of failed-literal lookahead with no branching (lookahead.py): degree sequences 2³1⁸ (m = 7), 3²2¹1⁸ and 2⁵1⁶ (m = 8).
  - Log n11/iso_lookahead.log (n11_iso.py, 104 s). This is exactly H(11,10).
  - Consequence: in every counterexample f⁰ ≢ 0. Since s(f⁰) ≤ 9 = σ(10), f⁰ is a non-constant 10-vertex property with s(f⁰) = 9 (Turán-tight).
  - The same holds for the complement side. If f(K₁₁) = 0, apply it to f̄ (G ↦ f(Ḡ)); if f(K₁₁) = 1, apply it to 1 − f̄. Using (H ∨ K₁)‾ = H̄ ∪ K₁, f¹(H) = f(H ∨ K₁) is also a Turán-tight 10-vertex property.
 F2. Global probing at n = 11 (seq.py, lazy4.py). 1271 refuted probes force 1878 of the 2057 classes with ≤ 9 edges to 0 for every property with f(∅)=0 and s ≤ 9.
  - Decisions: seq_dec_n11_W12.pkl. Logs: n11/seq_c1..c4.log.
  - Clean replay verify_seq.py re-derived every refutation with 0 failures (n11/verify_seq_c1.log, 231 s).
  - The 179 unresolved classes (n11/unresolved_n11.txt; by edge number 6: 2, 7: 8, 8: 34, 9: 135) all contain isolated vertices. Typical members: K₄ + 7K₁, K₂,₃-type + 6K₁, K₄ + K₂ + 5K₁, K₁,₇ + 3K₁, K₁,₈ + 2K₁.
  - Further attempts left these classes unresolved: probe budgets up to 2·10⁵, a larger permanent window (W = 14: 187k permanent facts, n11/seq_w14_*.log), and failed-literal lookahead over the unresolved set (n11/seq_c2.log, seq_la1.log).
  - Their propagations stall at small fixpoints. The barrier is the one already noted: they mimic monotone properties such as "contains K₄", whose large-sensitivity witnesses (e.g. K₁,₁,₉ for K₄, 36 sensitive pairs) are far from the probe.
 F3. Partial reduction, not completed. Hypothesis Z2: f = 0 on every graph with ≥ 2 isolated vertices. It would follow from F4-type knowledge at n = 10, since A, B, C below vanish on graphs with an isolated vertex.
  - Under Z2 (oracle_engine.py, n11_two_iso.py), scenarios m = 5, 6 and 23 of the 24 candidates at m = 7 are refuted. One candidate and m = 8, 9 remain (n11/two_iso.log). Not pursued further.
 F4. Turán-tight properties for small n (new, exhaustive). For 5 ≤ n ≤ 8 the properties with f(∅)=0 and s(f) ≤ n−1 are exactly 0 and the three below. With f(∅) = 1 one gets their negations, so there are exactly six Turán-tight properties.
   A = [some vertex has degree n−1],  B = [no isolated vertex],  C = [no isolated vertex and no vertex of degree n−1].
  - Each has s = n−1, recomputed from the full data.
  - Method: classify_tight.py, a complete DPLL enumeration after sound probing on all classes (n11/tight_classification.log).
  - Complementation maps A ↔ 1−B and fixes C.
  - At n = 7 even s ≤ 7 admits only A, B, C (enum_s.py, n11/enum_s_eq_n.log), so no 7-vertex property has sensitivity exactly 7. By contrast there are 231 and 143 properties with s ≤ n at n = 5, 6, and at n = 4 there are 6 Turán-tight ones with f(∅)=0.
  - If the same classification held at n = 10, F1 would give f⁰ ∈ {A, B, C}, which fixes f on every graph with an isolated vertex. That is the natural route to finish n = 11; it would also give Z2.
 F5. Induction to 10.
  - H(n,10) holds for n = 12..18 (iso_la.py; every isolated-free candidate refuted by plain propagation). Logs n11/H12_10.log … H18_10.log; times 20, 24, 334, 502, 72, 298 and 453 s (n = 18 in two resumable chunks).
  - H(n,10) is automatic for n ≥ 19 (Lemma 3).
  - By Theorem 2 with c = 10: if σ(11) ≥ 10, then σ(n) ≥ 10 for every n ≥ 11, i.e. s(f) ≥ min(n−1, 10) for all n. Note H(11,10) is F1.
  - So the uniform bound 10 is conditional only on the remaining case of n = 11. Unconditionally the bound is still σ(n) ≥ 9 for n ≥ 10.
 Checks for the new code.
  - lazy4.py stores the reverse weight w(g,h) = w(h,g)|Aut g|/|Aut h| directly. verify_cache4.py recomputes random cached infos from relabelled copies and checks rv(g→h) = fw(h→g) on every cached pair. Results: n = 11, 530242 infos and 13,980,244 pairs; n = 12..18, all caches; 0 failures (n11/verify_cache4_*.log).
  - soundness_la.py runs at n = 11 with s = 10, where the star property is a genuine solution. Neither lookahead nor the oracle engine produces a false refutation, and all derived values agree with the star property: 4882 base values, and 271996 values in the K₁,₁₀ = 1 branch with the oracle (n11/soundness_la_*.log).

FOLLOW-UP 2 (2026-12-31): Turán-tight classification, induction on n, and n = 11. Outcome: n = 11 SETTLED (σ(11) = 10), hence s(f) ≥ min(n−1, 10) for every n; TC(9) proved by computation; TC(10) not finished. Same rules (Windows Python only, every run < 10 min and < 2 GB, one heavy run at a time, resumable state files). New code and logs are in tc/.
 Notation. L(k,S) = properties f on k vertices with f(∅) = 0 and s(f) ≤ S. A = [Δ = k−1], B = [δ ≥ 1], C = [δ ≥ 1 ∧ Δ ≤ k−2]. TC(n): L(n, n−1) ⊆ {0, A, B, C} (with negations: exactly six Turán-tight properties). Step (a) at (k,S): every f ∈ L(k,S) vanishes on all graphs with an isolated vertex. M(k,S): every f with s ≤ S, f = 0 on graphs with an isolated vertex and f = b on graphs with a dominating vertex is constant on M = {δ ≥ 1, Δ ≤ k−2}.
 G1 (Lift lemma, by hand). k ≥ 6, s(f) ≤ S < 2(k−2) ⇒ f⁰ ∉ {A_{k−1}, B_{k−1}, C_{k−1}}.
  Proof. Suppose f⁰ = X. For Q on k−2 vertices put W = Q ∪ 2K₁: f(W) = X(Q ∪ K₁) = 0 (X vanishes on graphs with an isolated vertex). Joining either isolated vertex to q ∈ Q gives (Q + pendant at q) ∪ K₁, of value X(Q + pendant at q). Take Q = K_{k−2} for A (q becomes dominating), any isolated-free Q for B, an isolated-free Q with Δ ≤ k−4 for C (perfect matching or P₃ + matching, k ≥ 6). All 2(k−2) joins are sensitive: s(f,W) ≥ 2(k−2) > S. ∎ (tc/lift_witness.py: witnesses checked for k = 6..11.)
 G2 (Reduction, by hand). k ≥ 6, S < 2(k−2). If L(k−1,S) ⊆ {0,A,B,C} and M(k,S) holds, then L(k,S) ⊆ {0,A,B,C}.
  Proof. f⁰ ∈ L(k−1,S), so f⁰ = 0 by G1: step (a). The same for g = f∘(complement) (or 1 − f∘c, so that g(∅) = 0) gives f = b := f(K_k) on graphs with a dominating vertex. M(k,S) makes f constant on M; the combinations are 0, C (b = 0) and A, B (b = 1). ∎
  Why this does not give a proof for all n: the chain needs L(k−1,S) with S = k−1 fixed, i.e. growing slack one level down (L(k−1,k−1) is not {0,A,B,C} in general: 140 extra solutions at k−1 = 6); M(k,S) has no hand proof; and the gain s(f) ≥ s(f⁰)+1 is false.
 G3 (T-decomposition, by hand). Let f ∈ L(k,S) not vanish on graphs with an isolated vertex, T := the largest number of isolated vertices of a positive graph (1 ≤ T ≤ k−2), m := fewest edges of a positive graph with exactly T isolated vertices (⌈(k−T)/2⌉ ≤ m ≤ S, Lemma 0 argument), g(H) := f(H ∪ TK₁) on N = k−T vertices. Then g = 0 on graphs with an isolated vertex and on isolated-free graphs with < m edges, g ≢ 0, s(g,H) ≤ S for all H, s(g,H) ≤ ⌊S/(T+1)⌋ if H has exactly one isolated vertex, ≤ ⌊S/C(T+2,2)⌋ if exactly two.
  Proof. At G = H ∪ TK₁, H with one isolated vertex z: f(G) = 0 (T+1 isolated vertices); a flip of H keeping an isolated vertex has g = 0; the T+1 isolated vertices of G are equivalent, and joining any of them to a non-isolated v gives (H + zv) ∪ TK₁, so s(f,G) ≥ (T+1)·s(g,H). Two isolated vertices: only the joins of two of the T+2 isolated vertices of G reach T isolated vertices. ∎
 G4 (isolated-vertex region, by hand). Classes of k-vertex graphs with ≥ r isolated vertices ↔ classes of (k−r)-vertex graphs Y (G = Y ∪ rK₁). φ(Y) := f(Y ∪ rK₁) satisfies the constraint s(f,G) ≤ S restricted to the flips whose result still has ≥ r isolated vertices (dropping the other flips is sound): flips inside Y; joins of an added vertex to v ∈ Y (weight r, kept iff Y + pendant at v has an isolated vertex; representative: remove one); the join of two added vertices (weight C(r,2), kept iff Y has ≥ 2 isolated vertices). In scenario (T, m), T ≥ r: facts φ = 0 for Y with > T−r isolated vertices or exactly T−r and < m edges; candidates = Y with exactly T−r isolated vertices and m edges, probed := 1. Decided by exhaustive search on the full (k−r)-vertex data (closure blocks, propagation, failed-literal probing, complete branching): tc/rsolve.py (r = 1), tc/rsolve_r.py (any r). For r = T this is exactly G3.
 G5 (component regions, by hand). For a connected Y, classes of graphs with a component ≅ Y ↔ classes of graphs Z on k−|Y| vertices (G = Z ∪ Y; unique decomposition into components). φ(Z) := f(Z ∪ Y) satisfies: Σ over flips of G whose result has a Y-component (value φ(result − Y)) or whose value is known from the scenario facts (a constant) ≤ S; other flips dropped. tc/ysolve.py; the candidate is probed in the region of its smallest component.
 THEOREM N (new). σ(11) = 10: every non-constant graph property on 11 vertices has s(f) ≥ 10 (tight: A). So Turán's conjecture holds for all n ≤ 11, and with F5 (H(n,10) for n = 12..18, Lemma 3 for n ≥ 19, Theorem 2): s(f) ≥ min(n−1, 10) for every n ≥ 2.
  Proof. Let f on 11 vertices be non-constant with s(f) ≤ 9, f(∅) = 0.
  (i) If f vanishes on all graphs with an isolated vertex, its positive graphs with the fewest edges m (m ≤ 9 by Lemma 0) include an isolated-free one, and every m-edge class with an isolated vertex and every class with < m edges is 0. F1 (n11/iso_lookahead.log) refutes every isolated-free m-edge candidate for m = 6..9. Contradiction. (This is H(11,10); TC(10) is NOT needed.)
  (ii) Otherwise take T, m, g as in G3 (k = 11, S = 9).
   - T ≥ 2: G4 with r = 2 (9-vertex data): all 39 scenarios (T, m), T = 2..9, refuted, every candidate (tc/rsolve_r2_11_9_c1.log, 242 s, from an empty state).
   - T = 1: g lives on N = 10 vertices with bounds 9 / 4 (one isolated vertex) / 3 (two). tc/t1_k11.py = lazy engine with per-class bounds (tc/bengine.py) + failed-literal lookahead, scenario m = 5..9 (isolated-free g = 0 below m, candidates := 1). m = 5..8: all candidates refuted. m = 9 (332 candidates): 24 refuted by the engine, then 18 of the 28 survivors by component regions (tc/ysolve.py key g1, using the 304 zeros already derived as facts), then 14 more and all the rest forced 0 by the engine with those facts. Every isolated-free 9-edge class except K₁,₉ is 0 (logs tc/t1_k11_r1..r5.log, tc/ysolve g1 run, state tc/t1_k11_state.pkl).
   - The last candidate K₁,₉, by hand. Suppose g(K₁,₉) = 1.
     Step 1: g(H) = 0 for every H without a dominating vertex. Induction on e(H): if H has an isolated vertex, g = 0; if H is isolated-free with ≤ 9 edges, g = 0 (K₁,₉ has a dominating vertex); if e(H) ≥ 10 and g(H) = 1, every deletion H−e has no dominating vertex and fewer edges, so g(H−e) = 0, giving ≥ 10 > 9 sensitive flips.
     Step 2: if Q (9 vertices) has Δ(Q) ≤ 7 and g(Q ∨ K₁) = 1, then the 9 deletions of edges at the apex give graphs without a dominating vertex (all other degrees ≤ 8), value 0 by Step 1: 9 sensitive flips, so every flip inside Q is insensitive: g((Q △ e) ∨ K₁) = 1.
     Step 3: K₁,₉ = (9K₁) ∨ K₁. Adding the edges of K₈ one by one keeps Δ ≤ 7, so by Step 2 g((K₈ ∪ K₁) ∨ K₁) = 1. But (K₈ ∪ K₁) ∨ K₁ = K₉ + pendant edge.
     Step 4: H₀ = K₉ ∪ K₁ has one isolated vertex z and g(H₀) = 0; all 9 joins z–v give K₉ + pendant (value 1), so s(g,H₀) = 9 > ⌊9/2⌋ = 4. Contradiction. ∎
   So no positive graph with T isolated vertices exists for any T: contradiction with (ii). ∎
 TC(9) (n = 9: the only properties with f(∅) = 0 and s ≤ 8 are 0, A, B, C; hence exactly six Turán-tight properties at n = 9). Proof: the scenario method of tc/scen.py (step (a) scenarios (T, m); step (b) by complementation; step (c) PMneg/PMpos scenarios for M), each scenario refuted. Lazy engine with oracle facts (tc/scen.py 9 8, tc/scen_9_8_r1/r2.log) left 11 (a)/(c) scenarios open and c1pos9..12 unfinished; all of these were refuted on the full 9-vertex data (tc/fsolve.py 9 8 open: 141 s, tc/fsolve_9_8.log; tc/fsolve.py 9 8 all: c1pos9..12 in 201 s, tc/fsolve_9_8_b.log). TC(5..8) were already exhaustive (F4); tc/fenum.py re-confirms n = 7 (S = 6, 7) and n = 8 (S = 7). Clean replay on the full 9-vertex data alone, independent of the lazy runs: FS_TAG=replay python tc/fsolve.py 9 8 all 560 decides all 50 scenarios (30 of step (a), 20 of step (c)), every one refuted, in one run of 539 s, 1.56 GB (tc/fsolve_9_8_replay_c1.log).
 TC(10): NOT finished.
  - Step (a) at (10,9): T = 1 empty (tc/vsolve.py 10 9 1: G3 on full 9-vertex data, 207 s); T = 2, 3 all refuted and T = 4 with m ≤ 8 refuted (G4, r = 1, tc/rsolve_10_9_r1..r4.log); T = 5 with m ≤ 8 and T = 6 with m ≤ 5 refuted (r6, r7). Still open: T = 4 m = 9 (11 of 20 candidates done), T = 5 m = 9, T = 6 m = 6 (K₄ ∪ 6K₁: the "contains K₄" barrier; checkpointed subtrees in tc/rstate_k10_S9.pkl), T = 7, T = 8.
  - M(10,9): not attempted at scale. Component regions (G5) are far too weak for it (at (8,7) they leave genuine region solutions), and the full 10-vertex data (12M classes) is out of reach in 2 GB.
 Checks.
  - Soundness on instances with genuine solutions (k = 6, S = 6: tc/fenum.py finds 140 extra properties): tc/soundness_region.py — every scenario (T, m) realised by a genuine solution is reported SOLUTION by tc/rsolve.py and tc/rsolve_r.py (r = 2), and tc/vsolve.py T = 1 is NONEMPTY: PASSED. tc/soundness_ysolve.py — all 19 genuine witnesses of (a)- and (c)-scenarios are probed and reported 'solution', none refuted: PASSED. tc/soundness_b.py — per-class-bound engine at N = 10 with bounds 9/9/1, where B is a genuine solution: probe 5K₂ := 1 derives 274,679 values, all agreeing with B, no conflicts, lookahead does not refute: PASSED (tc/soundness_b.log).
  - Sanity: every pipeline refutes everything at (8,7) and (9,8) where TC is known; vsolve/rsolve_r with r = 2 correctly report region solutions where they are too weak.
  - Replay of Theorem N from empty states (all from the folder; each run < 10 min, < 2 GB):
    T ≥ 2: python tc/rsolve_r.py 11 9 560 2,3,4,5,6,7,8,9 2 → ALL REFUTED (tc/rsolve_r2_11_9_c1.log, 242 s, 1.4 GB).
    T = 1: TAG=rp python tc/t1_k11.py 560 5,6,7,8,9 (m = 5..8 refuted; m = 9: 24 refuted, 28 open; tc/t1_rp_c1.log) → TAG=rp python tc/t1_open.py → TAG=rp python tc/ysolve.py 10 9 g1 560 (18 refuted, 26 s) → TAG=rp python tc/merge_g1.py → KW=3 TAG=rp python tc/t1_k11.py 560 9 (only K₁,₉ left; tc/t1_rp_c2.log, 562 s, 1.5 GB). tc/cmp_open.py: the replay's open set and region refutations coincide with the original run (tc/t1_k11_r1..r5.log).
    F1 (H(11,10)) and F5: as in FOLLOW-UP 1 (n11/iso_lookahead.log, n11/H12_10.log … H18_10.log).
    KW=3 keeps propagated facts only up to e(K)+3 edges (skipping deductions is sound); per-class bounds are the only change to the lazy engine (tc/bengine.py, 50 lines, a copy of oracle_engine.propagate with s replaced by sb(class)).
