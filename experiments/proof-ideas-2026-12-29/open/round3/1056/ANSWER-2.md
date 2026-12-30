VERDICT: partial

RESULT:
This answers target (d) with a barrier for every number r of relations. It is stated in the "doubling calculus" defined in PROOF §0. That calculus is the closure of the explicit labels used by every known construction under Wilson reflection and the duplication formula: tetrads, Theorem A / C1, B3 / C3, multi-seed hexads and the Theorem C criteria. Known results (C2, Theorem B, Hinojosa's limitative theorem) cover only r = 1, or only value 1 with seed-type relations. Here r = dim W is the number of independent relations.

Let b(u) be the number of constant labels in {1, p-2, p-1, h} whose value is u, with eps = F_h = h! mod p:
- for p = 3 mod 4 (eps = ±1): b(1) = 2 + [eps = 1] and b(-1) = 1 + [eps = -1];
- for p = 1 mod 4 (eps^2 = -1): b(1) = 2, b(-1) = 1, b(eps) = 1 and b(-eps) = 0.

Bounds on the number of labels forced to have value u:
- **T1-A (p = 3 mod 4, u = ±1):** at most b(u) + max(2r, 3r-5).
- **T1-C (p = 1 mod 4, u = ±1):** at most b(u) + max(2r, floor(5(r-1)/2)).
- **T1-B (p = 1 mod 4, u^2 = -1):** at most b(u) + max(2r, 4r-6).
- **T2 (u any other root of unity):** at most max(r, 2r-3).
- **T3 (u a free value, i.e. not forced to be a root of unity; one parameter):** at most r + max(1, floor(r/2)).

T1 and T2 hold for any number of free parameters.

Sharpness:
- T1-A is attained exactly, signs included, for u = 1, eps = +1 and every r:
  - for r <= 5, by independent seeds;
  - for r >= 5, by a duplication chain F_x = F_{2x} = ... = F_{2^{r-2}x} = 1 together with 4^x = 1.
- T1-B is attained exactly for every r >= 3 by a duplication chain at value eps with x even: 4r-5 labels in the class of F_h.
- T3 is attained exactly for r <= 3, for r = 4 when p = 1 mod 4, and modulo roots of unity for every odd r.

Corollaries:
- **(i) What two relations can force.**
  - For p = 3 mod 4: at most 7 at value 1 when eps = +1, at most 6 at value 1 when eps = -1, at most 6 at value -1 when eps = -1, and at most 5 at value -1 when eps = +1.
  - For p = 1 mod 4: at most 6 at value 1, 5 at value -1, 5 at eps, 4 at -eps, and 2 at any other root of unity.
  - At a free value: at most 3.
- **(ii) The "free value escape" costs at least 4 independent relations** in this calculus, since r + max(1, floor(r/2)) >= 5 iff r >= 4. For comparison, the value-1 pentad needs 1 relation when eps = +1 and 2 otherwise.
- **(iii) More than 2 points per relation needs a forced power of 2.** Any configuration that beats 2 points per relation (more than b + 2r) forces a relation 2^{c(a.x)} ≡ (root of unity) mod p for some nonzero linear form a.x and some c >= 1. This ties ord_p(2) to the parameters.
- **(iv) Unboundedness needs many relations at one prime.** In every case a class has size N <= 3 + max(2r, 4r-6), so it needs r >= min((N-3)/2, (N+3)/4) independent relations. For p = 3 mod 4 the bound is r >= min((N-3)/2, (N+2)/3).
  - So any proof of unboundedness inside the calculus must find primes satisfying unboundedly many independent relations at once. That is the "common prime of many seeds" problem.

Status: the bounds are theorems about the calculus, which is a linear-algebra model. Turning them into statements about actual primes is GAP G1. Every bound was also checked by exhaustive search on finite label sets (§8).

KEY IDEA:
The imported tool is matroid theory: graphic and gain-graph matroids, their flats, and the cycle/flow space of a graph. In the log-linear model, Wilson's reflection pairs the labels as ±v, and the duplication formula F_{2m} = 4^m F_m F_{h+m}/F_h gives the h-window vector w_a = e_{2a} - e_a - 2tau(a). So every label vector is the incidence vector of an edge of the "doubling forest" a -> 2a with a ground vertex, carrying a gain in the 2-power space T = <x_i log 2>, and a class forced at a root of unity is a flat of this gain-graph matroid. A relation yields more than 2 points only through a cycle through the ground vertex; each such cycle pins a T-direction, i.e. forces a power of 2, and the parity of a.x along a doubling chain caps a run of length L at 3L-2, 2L+1 or 4L-2 points. A free-value class is an affine flat avoiding 0, whose linear dependencies are flows on S-to-S segments subject to one tau-balance condition and a parity-constrained zero-sum condition, and that gives T3.

PROOF:

§0. The model.
- Parameters x_1, ..., x_n are free positive integers. Write a.x = sum a_i x_i for a in A, a finite subset of Z_{>=0}^n \ {0}.
- The labels are positions in [1, p-1]:
  - the constants 1, p-2, p-1 and h = (p-1)/2;
  - for each a in A: a.x and p-1-a.x;
  - for each a with 2a in A: h + a.x and h - a.x.
- Generic parameters: all labels are distinct integers in [1, p-1], and no linear relation ties x to h (see G4).
- V is the Q-vector space with basis e_a (a in A), the formal log of (a.x)!, and tau_1, ..., tau_n, the formal log of 2^{x_i}. Write T = <tau_i> and tau(a) = sum a_i tau_i. Then tau(a) ≠ 0 for every a in A.
- The vector v(l) of a label is its formal log, modulo roots of unity:
  - v(const) = 0;
  - v(a.x) = e_a and v(p-1-a.x) = -e_a, by Wilson: m!(p-1-m)! ≡ (-1)^{m+1};
  - v(h+a.x) = w_a := e_{2a} - e_a - 2tau(a), because F_{h+m} = F_h (2m)!/(4^m m!);
  - v(h-a.x) = -w_a, by Wilson again.
- The relations form a subspace W' of a larger space V' ⊇ V; V' may contain atoms for any other integers. Put W = W' ∩ V and r = dim W', so dim W <= r. Only W matters, because every label vector lies in V.
- Two labels l and l' can be forced to share a value only if v(l) - v(l') ∈ W.
  - Using Q-spans and ignoring roots of unity only enlarges what counts as forced. So the upper bounds below hold for any finer notion (Z-spans, exact signs).
- Terminology: s_a = e_a is a spoke and w_a is an edge. The members M are the spokes and edges that lie in W.

§1. Torsion classes.
- A label's vector lies in W iff the label is a constant or a position of a member. So a class at a root of unity u consists of constants with value u and member positions with value u.
- Lemma 1. Write eps = F_h, with eps^2 = (-1)^{h+1}.
  - The positions a.x and p-1-a.x of a spoke have values F and (-1)^{a.x+1}/F. Both equal u only if u^2 = (-1)^{a.x+1}.
  - The positions h ± a.x of an edge have values eps*c and eps*(-1)^{a.x}/c. Their product is eps^2 (-1)^{a.x}, so both equal u only if u^2 = eps^2 (-1)^{a.x}.
  - Each member therefore has at most 2 points in the class, with 2 exactly in these cases:
    - (A) p = 3 mod 4 (eps^2 = 1), u = ±1: a spoke iff a.x is odd, an edge iff a.x is even.
    - (C) p = 1 mod 4 (eps^2 = -1), u = ±1: a spoke iff a.x is odd; an edge iff 1 = -(-1)^{a.x}, i.e. a.x is odd.
    - (B) p = 1 mod 4, u^2 = -1: a spoke iff -1 = (-1)^{a.x+1}, i.e. a.x is even; an edge iff -1 = -(-1)^{a.x}, i.e. a.x is even.
    - (T2) If u^2 ≠ ±1, every member has at most 1 point.
- Lemma 2 (runs). A run is a set {a, 2a, ..., 2^{L-1}a}, with L >= 2, of consecutive vertices of one doubling chain. Suppose its L spokes and L-1 edges are all members. Only a.x can be odd, since 2^i a.x is even for i >= 1. Counting gives the number of points of the run:
  - (A): spokes L + [a.x odd], edges (L-1) + (L-1-[a.x odd]); total 3L-2.
  - (C): spokes L + [a.x odd], edges (L-1) + [a.x odd]; total at most 2L+1.
  - (B): spokes 2L - [a.x odd], edges 2(L-1) - [a.x odd]; total at most 4L-2.
  - Each missing spoke loses at least 1 point, so these totals are upper bounds for every run.

§2. Matroid lemmas.
- Let T_W = W ∩ T, let t = dim T_W, and let pi : V -> V/T_W be the quotient map. Then pi(W) ∩ pi(T) = 0 and dim pi(W) <= r - t.
- Let H be the multigraph on A ∪ {g} with an edge g—a for each member spoke s_a and an edge a—2a for each member edge w_a.
- Lemma 3 (cycles).
  - The doubling graph on A is a forest. Its components are the chains {b, 2b, 4b, ...}. So every cycle of H passes through g exactly once, and it consists of spokes at a and a' = 2^m a together with the doubling path between them.
  - From s_{a'} - s_a - sum_{i<m} w_{2^i a} = 2(2^m - 1) tau(a) we get tau(a) ∈ T_W, hence t >= 1.
- Lemma 4 (rank). Let rho_H = sum over components C of H of (|V(C)| - 1), counting g in its component. Then rho_H <= r - t.
  - Proof: take a spanning forest F of H. The e-coordinates of the vectors pi(f), f ∈ F, are the incidence vectors of F with the ground vertex deleted. These are linearly independent, and pi does not change e-coordinates. So rho_H = |F| <= dim pi(W) <= r - t.

§3. Proof of T1 and T2.
- Components of H without g are paths inside chains. They have no cycle, so they have rho_C members, with at most 2 points each.
- Split the ground component into runs R, maximal sets of chain vertices joined by member edges. Each run has s_R >= 1 spokes and L_R - 1 edges, and it adds L_R to rho_H.
  - If s_R = 1, the run has L_R members and at most 2L_R points.
  - If s_R >= 2, the run contains a cycle, so t >= 1 by Lemma 3, and L_R >= 2.
- Let c' be the number of runs with s_R >= 2. If c' = 0, the total is at most 2 rho_H <= 2r. If c' >= 1, then t >= 1, and the sum of L_R over cyclic runs is at most rho_H <= r - 1.
  - (A): total <= 2rho_H + sum over cyclic runs of (L_R - 2) <= 3(r-1) - 2c' <= 3r-5.
  - (C): total <= 2rho_H + c', and c' <= rho_H/2. So the total is at most 2(r-1) + floor((r-1)/2) = floor(5(r-1)/2).
  - (B): total <= 2rho_H + sum over cyclic runs of (2L_R - 2) <= 4(r-1) - 2c' <= 4r-6.
- Adding the b(u) constants proves T1.
- T2: each member has at most 1 point.
  - A cyclic run has at most 2L_R - 1 members, so |M| <= rho_H + sum over cyclic runs of (L_R - 1).
  - This gives |M| <= r if c' = 0, and |M| <= 2(r-1) - 1 = 2r-3 otherwise.
- Corollary (iii): exceeding b + 2r forces c' >= 1, hence a cycle, hence 2(2^m - 1) tau(a) ∈ W. That is a relation 2^{2(2^m-1)a.x} ≡ (root of unity).

§4. Proof of T3 (one parameter; chain vertices are positive integers k).
- A free class C is a set of signed label vectors inside v0 + W, with v0 ∉ W.
  - Constants are excluded, since their vector is 0.
  - C contains at most one label of each ± pair: if y and -y were both in C, then 2y ∈ W, so v0 ∈ W.
- Equivalently, 0 ∉ aff(C) and dim aff(C) <= r. So rank(C) <= r + 1, and every linear dependency among points of C has coefficient sum 0.
- Let S be the set of spokes in C and E the set of edges in C, so N = |C| = |S| + |E|.
- Write a dependency as sum alpha_j e_j + sum beta_k w_k = 0.
  - The e_j-coordinate gives alpha_j = beta_j - beta_{j/2}. So alpha_j = 0 outside S, and beta is a flow on the forest with sources and sinks in S.
  - Hence beta is constant on each S-to-S segment, meaning a path of E-edges from a ∈ S to 2^m a ∈ S whose interior lies outside S, and beta is 0 elsewhere.
  - The tau-coordinate adds one condition: theta(beta) = sum_seg beta_seg t_seg = 0, where t_seg = a(2^m - 1) > 0.
- With g segments, the dependency space has dimension (g-1)_+. So N = rank(C) + (g-1)_+ <= r + max(g, 1).
- Zero-sum condition. Let sigma be the label signs. Segment seg adds beta_seg z_seg to the coefficient sum, where z_seg = sigma_a - sigma_{2^m a} + sum over edges of the segment of sigma'_k.
  - z_seg ≡ m (mod 2) and |z_seg| <= m + 2.
  - If g >= 2, the zero-sum functional must vanish on ker theta. That forces z_seg = c t_seg for every segment, for one constant c.
- Counting.
  - The segments in one chain need at least (number of segments + 1) vertices of S. So |S| >= g + c_ch, where c_ch is the number of chains containing segments.
  - Also |E| >= sum of m_seg.
  - So r + 1 >= rank(C) = |S| + |E| - (g-1) >= c_ch + sum of m_seg + 1.
- Case c = 0: every z_seg = 0, so every m_seg is even, hence >= 2. Then 2g <= r - 1.
- Case c ≠ 0: a segment with m = 1 has odd z, so |z| ∈ {1, 3}, and its start is a = t = |z/c| ∈ {T, 3T} with T = |1/c|.
  - Distinct segments start at distinct vertices, so there are at most 2 such segments.
  - If there are 2, they start at T and 3T, which lie in different chains, so c_ch >= 2.
  - Either way sum of m_seg >= 2g - g_1, where g_1 <= 2 is the number of m = 1 segments, and this gives g <= floor(r/2).
- Hence N <= r + max(1, floor(r/2)).

§5. Sharpness.
- T1-A, first regime: take x odd and the relations F_{jx} = 1 for odd j <= 2r-1. W contains no tau-direction, so it contains no edge and no further spoke. With eps = 1 the class is {1, p-2, h} ∪ {jx, p-1-jx}, of size 3 + 2r.
- T1-A, second regime: take the relations F_{2^i x} = 1 for i <= r-2, and 4^x = 1.
  - Then c_{2^i x} = F_{2^{i+1}x}/(4^{2^i x} F_{2^i x}) = 1 exactly.
  - The class has 3 + (r-1+[x odd]) + (r-2) + (r-3+[x even]) = 3 + (3r-5) labels.
- T1-B: take p = 1 mod 4, x even, F_{2^j x} = eps for j < L, and 4^x = 1 (so r = L+1).
  - Then F_{p-1-m} = -1/eps = eps, c_m = 1 and F_{h±m} = eps for every m = 2^j x.
  - The class of eps has 1 + 2L + 2(L-1) = 4r-5 labels.
- T1-C: in the Q-span model, cyclic runs of length 2 in chains 1, 3, 5, ... (x odd) sharing one tau give floor(5(r-1)/2) for odd r. The search below finds 15 at r = 7.
- T3:
  - r <= 3: {x, 2x, ..., (r+1)x} with F_{jx} = F_x.
  - r = 4: {x, 2x, 3x, p-1-6x, h+x, h+3x}. The relations F_x = F_{2x} = F_{3x} = F_{h+x} = F_{h+3x} = u give 4^x = eps/u and F_{6x} = eps^2/u. So F_{p-1-6x} = -u/eps^2, which equals u exactly when p = 1 mod 4.
  - Odd r = 2g+1: the chain 1, 2, ..., 4^g with spokes at 4^i, all edges, and z = 0 on each segment attains r + g modulo roots of unity.

§6. Corollaries. (i) is T1 to T3 at r = 2. (ii) is T3, which gives at most 4 for r <= 3. (iii) is in §3. (iv) follows by solving b + bound >= N with b <= 3.

§7. Scope and GAPs.
- G1 (formal to real). The theorems bound the coincidences that are forced, i.e. those that follow from the relations through Wilson, Mordell and duplication. Real primes also have random extra coincidences.
  - To read this as a theorem about all constructions, one needs an independence statement: for a configuration beyond the bound, the relations do not imply the extra coincidence for infinitely many p.
  - That requires multiplicative independence of factorial values mod p. Its integer analogue already fails sporadically: 5·6·7 = 14·15 and 2·3·4 = 4!.
  - GAP: not proved. The barrier is rigorous as a statement about the calculus.
- G2 (constant offsets). Labels such as kx + c, h + kx + c, 2, h-1, h+1, p-3 bring in polynomial atoms log(kx + j) and constants such as log 2.
  - They add free base coincidences, for example {2, h-1} at value 2 and {h+1, p-3} at value -1/2 when eps = -1.
  - I expect T1 to T3 to persist with the base enlarged by these points. GAP: not proved.
- G3. T3 is proved for one parameter only. With n >= 2 the tau-balance becomes n conditions and segment directions can combine. GAP.
- G4 (outside the calculus). Labels tied to p, the skeleton j(p-1)/k (for example x = ord_p(4) = h/H), make spoke and edge positions merge. Duplication then becomes the hypergraph {k, H-k, 2k} on [0, H].
  - amplifier.py finds 16 positions with F = ±1 from 3 assumptions there, for H = 9, 15, 21 and 27.
  - Those assumptions are Gauss/Jacobi-sum conditions (for example F_{(p-1)/6} = ±1) that no divisibility forces. This is a limit of the scope, not a counterexample.

§8. Computational audit. All scripts are in this folder, use exact arithmetic mod 2^31 - 1, and each runs in under 40 s.
- calculus_check.py: n = 1, every span of r <= 6 relations among 3K vectors with K <= 8, case (A). No violations; the maxima equal 3 + max(2r, 3r-5).
- multi_check.py: cases A, C and B for n = 1 (r <= 7) and n = 2 (r <= 5), all parities of x. No violations. B reaches 4r-6 at r = 4 and 5. C reaches floor(5(r-1)/2) at r = 7.
- free_check.py: n = 1, K = 4, r <= 5. The maximal free classes have sizes 1, 2, 3, 4, 6, 7, which equals r + max(1, floor(r/2)).
- Exploratory scripts:
  - blocks.py: there is no common factor between P_L(X) - 1 and P_M(X+L) - 1 for L, M <= 9, consistent with Abelli.
  - quarter.py: F_{(p-3)/4} shows no Mordell-type evaluation, and h(-p) mod 4 is not determined by p mod 8.

STILL MISSING:
- G1: an independence theorem saying that coincidences outside the calculus are not forced for infinitely many p. With it the barrier would become an unconditional statement about constructions.
- G2 and G3: extend the bounds to constant-offset labels, and T3 to several parameters.
- For targets (a) to (c) the barrier shows what any construction inside the calculus needs:
  - a prime satisfying unboundedly many independent relations at once (about N/4 relations for a class of size N);
  - at least 2 relations for any pentad other than at value 1 with eps = +1, and at least 4 at a free value;
  - or, for (a), control of the Mordell sign eps = (-1)^{(h(-p)+1)/2} on prime factors of (2d-1)!! - 2^d. quarter.py finds no congruence pattern for it.
- Neither is within reach of current sieve or Chebotarev methods.
