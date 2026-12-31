VERDICT: partial

RESULT:
Notation. f is non-constant and invariant under a transitive group Γ on [n], with f(0^n)=0 (negate f otherwise).
m0 = min{|T| : f(1_T)=1}. H = the set of minimum 1-sets (all of size m0). s0, s1 are the maximum sensitivities
over 0-inputs and over 1-inputs, and s = max(s0,s1). P_c (resp. Q_c) is the maximum, over inputs x with f(x)=c, of
the number of sensitive coordinates i with x_i=0 (resp. x_i=1). So P_c+Q_c <= s_c. m1 is m0 of f(1-x).
Fix T in H, t in T and N = T\{t}. For an input u, Phi_u is the largest total weight of a fractional packing (load at
most 1 at every point) of the images σN that are sensitive at u, meaning f(u OR 1_{σN}) != f(u). Phi = max_u Phi_u.
Then Phi <= fbs(f), and for m0 = 2, Phi_u is the number of sensitive 0-positions of u.

(A) Tensorization (exact reformulations).
  (A1) The following are equivalent:
       (a) the route statement fbs(f,0^n) = O(s(f)^2) for all transitive f;
       (b) the constant-free inequality n <= m0(f)·s(f)^2 for every transitive f;
       (c) lambda(f)^2 >= n/m0(f) for every transitive f, where lambda(f) = lim_k s(f∘f∘...∘f [k times])^{1/k};
       (d) fbs(h,0^n) <= 2·s0(h)·s(h) for every transitive h.
       If one transitive f has n > m0·s^2, then its iterated compositions F_k are transitive on n^k points and
       satisfy fbs(F_k,0) >= s(F_k)^{2+δ}, with δ = log(n/m0)/log s - 2 > 0.
       More generally, it is enough that rho(M_f)^2 < n/m0, where M_f = [[P0,Q0],[P1,Q1]] and rho is the spectral
       radius. This is a finite certificate for refuting the route.
  (A2) Every exponent bound for transitive functions removes its own constant. If s(f) >= c·n^α holds for all
       transitive f, then s(f) >= n^α for all of them; the same holds for deg. So the Ω(n^{1/3}) conjecture is
       equivalent to s(f)^3 >= n for every transitive f, and the known Ω(n^{1/5}) gives s(f)^5 >= n exactly.
(B) Fixed-point packing lemma: n <= (16(m0-1)·Phi + 4)·P0 <= (16(m0-1)·Phi + 4)·s0.
    Together with a self-contained Kenyon–Kutin-type bound β_l(f) <= 32^{l-1}·s^l on disjoint minimal sensitive
    blocks of size <= l at any input (so Phi <= (m0-1)·β_{m0-1}), this gives:
      - m0 = 2: n <= 8·P0(P0+P1) + 4·P0 <= 20·s0·s. So fbs(f,0^n) = n/2 <= 10·s0·s, and the route statement holds when m0 = 2.
      - m0 = 3: n <= 2052·s0·s^2, so s >= (n/2052)^{1/3}.
      - m0 = m constant: s >= c_m·n^{1/m}.
      - Applying the same to f(1-x): if min(m0,m1) <= 3 then s(f) >= (n/2052)^{1/3}.
    The route statement in general reduces to Phi = O(s), and m0·s^3 = Ω(n) (hence n^{1/4}) reduces to Phi = O(s^2).
(C) If s0(f) = 1, then n <= m0 + (2/3)·m0·(s1 - m0) < m0·s1. The 1-set is then a union of subcubes at pairwise
    distance >= 3. This is the route inequality with constant < 1; the bound is attained at n = 9 (m0 = 3, s1 = 6).
(D) Computation. No function invariant under Z_n (n <= 20), Z_2×Z_k (n <= 20), Z_3×Z_k (n <= 18) or Z_4×Z_4,
    Z_4×Z_5 violates n <= m0·s0·s1 (exhaustive, with a validated solver). The largest ratio n/(m0·s0·s1) seen in
    the full frontier for n <= 12 is 1/2, the value Rubinstein's function attains.
How this compares with what is known: the listed results give s >= m0 and n <= C·m0·s^4, hence n^{1/5}.
  - (B) proves the route inequality when m0 = 2, and the n^{1/3} conjecture whenever min(m0,m1) <= 3. Its
    small-m0 corollaries are close to what Kenyon–Kutin's l-block bound plus greedy packing would give (I could not
    check their constants). The new part is the fixed-point lemma with Phi, which isolates exactly what the general
    case needs.
  - (C) and (A) are new as far as I know.
  - The general exponent 1/5 is NOT improved, and the route question (fbs(f,0^n) = O(s^2)?) is NOT decided.
(E) Follow-up (see the ADDENDUM at the end). Computationally, s(f) <= 3 occurs only at n <= 7 and n = 9 for
    Z_n with n <= 55 and for all regular groups of order <= 28. So N_G(3) = 9 is far below 27. The
    extremal functions are block compositions such as OR3∘AND3 and AND3∘NAE3, and they have exponent
    log n / log s <= 2. Proved:
      - Lemma P: the partition case forces OR∘AND;
      - Lemma L: the structure of the class s1 = m0;
      - N(3) = 9 whenever f or its dual has m0 = 3 without an exceptional fan, or has m0 = 2 with degree >= 2.
    Two cases remain open, so no explicit N(3) <= C better than Simon's (about 200) is obtained.

KEY IDEA: Composition multiplies n, m0 and fbs(·,0) exactly, while sensitivity is at most multiplicative (and is
controlled by the 2×2 profile matrix). So every statement of the form "fbs(f,0)=O(s^2)" or "s = Ω(n^α)" over
transitive f is equivalent to its constant-1 version, and one finite counterexample would be amplified to a
polynomial one. On the positive side, put down k random images of T\t, one point removed from each. A hybrid
argument shows that, for each image, the edge (Y, Y+p_i) keeps its values f = (0,1) from the empty background,
unless some later random image hits a sensitive block of an intermediate input. Transitivity makes each image's
points uniform, so that probability is at most (m0-1)·Phi/n. This yields k ≈ n/(m0·Phi) sensitive 0-positions of
one 0-input. For m0 = 2, Phi is just sensitivity. For m0 = 3, Phi <= O(s^2) by a Kenyon–Kutin-type induction proved
in the same way. When s0 = 1 the 1-set is a union of far-apart subcubes, and averaging the conflicts between a
subcube's certificate and its random images gives (C).

PROOF:

§0. Preliminaries.
 (P1) f = 0 on all inputs of weight < m0 (definition), f(1_T) = 1 for T in H, and 1_T is sensitive at every point of
     T. So s1 >= Q1 >= m0. 1_{T\t} is a 0-input sensitive at t, so P0 >= 1. For n >= 2 we have s >= 2: if m0 = 1
     then s(0^n) = n, and otherwise s >= m0 >= 2.
 (P2) fbs(f,0^n) = n/m0 (brief, (ii)). Upper bound: weight 1/m0 on every coordinate is a fractional cover, since
     every sensitive block at 0^n has size >= m0. Lower bound: every point lies in exactly |orb(T)|·m0/n images of
     T, so weight n/(m0|orb(T)|) on each image is a packing of total weight n/m0.

§1. Composition. Let f on [a] (group Γ_f) and g on [b] (group Γ_g) be transitive with f(0)=g(0)=0, and let
 F = f∘g on [a]×[b], F(x) = f(g(x^(1)),...,g(x^(a))).
 (i) The wreath product Γ_g wr Γ_f (independent Γ_g-moves inside blocks, Γ_f permuting the blocks) is transitive
     on [a]×[b] and fixes F. Also F(0) = 0.
 (ii) m0(F) = m0(f)·m0(g). If F(x)=1, then w = (g(x^(i)))_i has f(w)=1, so |w| >= m0(f), and every block with
      w_i = 1 has weight >= m0(g) because g(0)=0. Conversely, place a minimum 1-set of g in each block of a minimum
      1-set of f. By (P2), fbs(F,0) = fbs(f,0)·fbs(g,0).
 (iii) Let w = w(x), let S(f,w) be the set of sensitive coordinates of f at w, p_w = |{i in S(f,w): w_i=0}| and
       q_w = |{i in S(f,w): w_i=1}|. Flipping a bit of block i changes F only if it changes g(x^(i)) and i is in
       S(f,w). Hence s(F,x) <= p_w·s0(g) + q_w·s1(g), and
         s_c(F) <= max_{w: f(w)=c} [p_w s0(g) + q_w s1(g)] <= P_c(f)·s0(g) + Q_c(f)·s1(g),   s(F) <= s(f)s(g).
       (Checked by computer on 300 random pairs: check_compose.py.)
 Iterated compositions f^{∘k}: transitive on n^k points, m0 = m0^k, fbs(·,0) = (n/m0)^k, s <= s^k.
 Also (s0,s1)(f^{∘k}) <= M_f·(s0,s1)(f^{∘(k-1)}) entrywise, by (iii) with outer function f, so s(f^{∘k}) <= C·rho(M_f)^k.

§2. Proof of (A1).
 (b)=>(a) is trivial.
 (a)=>(b): if n > m0·s^2 for some f, then fbs(f^{∘k},0) = (n/m0)^k = s^{(2+δ)k} >= s(f^{∘k})^{2+δ}, so
   fbs/s^2 is unbounded.
 (c)<=>(b): s(f^{∘(j+k)}) <= s(f^{∘j})·s(f^{∘k}), so lambda = inf_k s(f^{∘k})^{1/k} exists by Fekete and lambda <= s.
   (c)=>(b) since s^2 >= lambda^2. If lambda(f)^2 < n/m0, then some k has s(f^{∘k})^2 < (n/m0)^k = n^k/m0(f^{∘k}),
   so f^{∘k} violates (b).
 The rho criterion: rho(M_f) >= lambda(f) by §1, so rho(M_f)^2 < n/m0 violates (c).
 (b)=>(d): if s0 >= s1, then fbs(h,0) <= s^2 = s0·s. If s1 > s0, put k = floor(s1/s0) >= 1 and g = OR_k∘h. OR_k is
   transitive with OR_k(0)=0, its profile is {(k,0)} on 0-inputs and (0,1) or (0,0) on 1-inputs. So by §1,
   s(g) <= max(k s0, s1) = s1 and fbs(g,0) = k·fbs(h,0). Then (b) gives fbs(h,0) <= s1^2/k <= 2·s0·s1.
 (d)=>(a) is trivial.
 (A2): if s(f) < n^α for one f, then s(f^{∘k}) <= s^k = (n^k)^{α'} with α' < α, which contradicts s >= c·N^α for
   large k. deg is multiplicative under composition, so the same works for deg.

§3. Kenyon–Kutin-type lemma. Call B a sensitive block at q if f(q⊕1_B) != f(q), and minimal if no nonempty proper
 subset is sensitive. Let β_l(f) = max_q of the largest number of pairwise disjoint minimal sensitive blocks of
 size <= l at q. Then β_1 = s, and β_l <= 32·s·β_{l-1}, so β_l <= 32^{l-1}·s^l.
 Proof. Fix q and disjoint minimal blocks B_1..B_ν of sizes <= l. Replacing f by f(q⊕y)⊕f(q) we may take q = 0 and
 f(0) = 0. Then f(1_{B_j}) = 1 and f(1_{B'}) = 0 for B' strictly inside B_j.
 Choose t <= ν/2 distinct indices in uniformly random order, and independently a uniform p_j in each chosen B_j.
 Put N_j = B_j\{p_j} and Y = ∪ N_j over the chosen indices. For a chosen j, add the other chosen N_l one at a time
 to the empty background Z, and follow the pair (f(Z∪N_j), f(Z∪B_j)), which starts at (0,1).
 A step that adds N_l changes the value at a point u only if (B_l\p_l)\u is a sensitive block at u. Such a block
 lies inside B_l and contains a minimal sensitive block of size <= l-1. These are disjoint for different l, so at
 most β_{l-1} indices l can do this. Given the past, the next l is uniform among at least ν-t+1 unused indices, so
 each step changes the pair with probability <= 2β_{l-1}/(ν-t+1).
 Hence the pair ends at (f(Y), f(Y∪{p_j})) = (0,1) with probability >= 1 - 4tβ_{l-1}/ν. The p_j are distinct and
 lie outside Y, so s >= s(Y) >= t(1 - 4tβ_{l-1}/ν). If ν >= 8β_{l-1}, taking t = floor(ν/(8β_{l-1})) gives
 s >= t/2 >= ν/(32β_{l-1}). Otherwise ν < 8β_{l-1} <= 32·s·β_{l-1} trivially.

§4. Fixed-point packing lemma: n <= (16(m0-1)Phi + 4)·P0.
 (1) For every fixed u, P_σ[σN sensitive at u] <= (m0-1)·Phi_u/n. Each point v lies in σN for exactly
   (m0-1)|Γ|/n elements σ (transitivity). Weight n/((m0-1)|Γ|) on σN, for each σ with σN sensitive at u, is
   therefore a fractional packing, and its total weight is P[...]·n/(m0-1) <= Phi_u.
 (2) Take k independent uniform σ_1..σ_k in Γ, with T_i = σ_iT, p_i = σ_i t, N_i = σ_iN and Y = ∪N_i.
   Fix i and add the N_l (l != i) one at a time to the background Z = ∅, following (a,b) = (f(Z∪N_i), f(Z∪T_i)).
   At the start (a,b) = (0,1), because |N_i| = m0-1 < m0.
   σ_l is independent of everything already fixed, so by (1) a step changes a or b with probability
   <= 2(m0-1)Phi/n. So P[final (f(Y), f(Y∪{p_i})) != (0,1)] <= 2(k-1)(m0-1)Phi/n.
   On the good event, p_i is not in Y and p_i is a sensitive 0-position of the 0-input 1_Y.
 (3) Distinct good indices give distinct p_i except for collisions, and E[#collisions] <= C(k,2)/n. So
   P0 >= E[#good] - E[#collisions] >= k - k^2·A/n, with A = 2(m0-1)Phi + 1/2.
   If n >= 2A, take k = floor(n/(2A)) to get P0 >= k/2 >= n/(8A). Otherwise n < 2A <= 8A·P0. In both cases
   n <= 8A·P0 = (16(m0-1)Phi + 4)·P0.
 Refinement used for m0 = 2. Before the first change, Z∪N_i is a 0-input and Z∪T_i is a 1-input, and an added point
   changes a value only if it is a sensitive 0-position. Bounding the probability of the first change therefore
   replaces 2(m0-1)Phi by P0 + P1, which gives n <= 8P0(P0+P1) + 4P0.
 Corollaries.
   Phi_u <= (m0-1)β_{m0-1}: the union V of a maximal disjoint family of minimal sensitive blocks of size <= m0-1
   at u has |V| <= (m0-1)β_{m0-1}. Every sensitive σN contains such a block, so it meets V, and the packing weight
   is at most the total load on V, which is <= |V|.
   m0 = 2: n <= 8P0(P0+P1) + 4P0 <= 16·s0·s + 4·s0 <= 20·s0·s.
   m0 = 3: Phi <= 2·32·s^2, so n <= (2048 s^2 + 4)·s0 <= 2052·s0·s^2.
   General m0: n <= (16(m0-1)^2·32^{m0-2}·s^{m0-1} + 4)·s0.
   Complement: f~(x) = f(1-x) ⊕ f(1^n) is Γ-invariant, f~(0) = 0, m0(f~) = m1(f) and s(f~) = s(f).

§5. s0 = 1, proof of (C).
 (a) Structure. Let A = f^{-1}(1). Every point outside A has at most one neighbour in A.
   - Two components of A cannot be at distance 2: a midpoint outside A would have two neighbours in A.
   - Within a component K, if a, a' in K are at distance 2, both midpoints lie in K, by the same reason.
   - A connected set closed under this completion is a subcube. Fix a in K and let D = {i : a⊕e_i in K}. Then
     a⊕e_S is in K for every S ⊆ D, by induction on |S| using a⊕e_{S-i} and a⊕e_{S-j}. If an edge left
     a⊕span(D) at y = a⊕e_S towards a⊕e_S⊕e_k with k not in D, then completion with a⊕e_{S-i}, followed by
     induction on |S|, would put a⊕e_k in K, a contradiction.
   So A is a union of subcubes at pairwise distance >= 3. At a point of a subcube Q exactly the codim(Q) fixed
   coordinates are sensitive, so codim(Q) <= s1.
 (b) Averaging. Take a subcube Q containing some 1_T with T in H. Its partial assignment ρ fixes T to 1 (if t in T
   were free, 1_{T\t} would lie in Q) and z = codim(Q) - m0 coordinates to 0. Γ permutes the subcubes. Distinct
   subcubes conflict (opposite fixed values) on at least 3 coordinates. For uniform σ,
   E[#conflicts(ρ, σρ)] = 2·m0·z/n, since each pair (one-position, zero-position) maps onto each other with
   probability 1/n.
   P[σρ = ρ] <= 1/|orb(T)| <= m0/n, because σρ = ρ forces σT = T and the images of T cover [n].
   So 2m0z/n >= 3(1 - m0/n), that is n <= m0 + (2/3)·m0·z <= m0 + (2/3)·m0·(s1 - m0).

§6. Remark (a barrier for one natural shortcut). Statement (iii) of the brief (deg·FC(f,x) >= n) combined with
 Huang gives s^2·FC(f,x) >= n at every input. So a general inequality min_x FC(f,x) <= C·s would give n^{1/3}.
 But min_x C(f,x) <= s fails in general: the 4-variable function with truth table 7128 has C_min = 3,
 s = deg = 2 (cmin_deg.py). C_min is supermultiplicative under composition (a monochromatic subcube of f∘g needs
 C_min(f) blocks, each fixed to a g-monochromatic subcube), so its iterated compositions have C_min >= s^{log2 3}.
 Any such argument must therefore use transitivity. (This was checked for the integral C_min only, not for FC.)

GAP / not proved: nothing in (A)–(C) is conditional. The general route inequality, and any exponent beyond 1/5, are
not proved.

COMPUTATION (scripts in this folder; Python only, fixed seeds):
- orbits.py, pbsolver.py, search.py: orbit reduction for a permutation group, plus a CDCL solver whose native
  constraints are "sensitivity at a 0-orbit <= S0 and at a 1-orbit <= S1", with lazy reason clauses. Every SAT answer
  is re-checked by brute force over all 2^n inputs.
- validate.py: the solver agrees with brute-force enumeration of all cyclic functions for n = 5, 6, 7, on every
  (m0, S0, S1).
- frontier.py (frontier_cyc_8..12.json; summarize with summ.py): minimum s1 for each m0 and s0-bound.
  max n/(m0·s0·s1) = 1/2, attained for example by (n=12, m0=2, s0=3, s1=4) and by (n=9, m0=3, s0=1, s1=6).
  Some entries timed out and are only upper bounds.
- targeted.py (targeted_cyc_8_16.log, targeted_cyc_17_20.log, targeted_prod.log): every maximal triple with
  m0·S0·S1 < n is UNSAT, for Z_n with n = 8..20, Z_2×Z_k (n even, 8..20), Z_3×Z_k (n = 9..18), Z_4×Z_4 and Z_4×Z_5.
  So n <= m0·s0·s1 holds there, and hence fbs(f,0^n) <= s0·s1 <= s^2.
- s = m0 = k: the largest n found is 4 for k = 2 and 9 for k = 3 (UNSAT for n = 10..20 on the groups above);
  for k = 4, n = 16 (OR4∘AND4, and (x0x2∨x1x3)∘(x0x2∨x1x3)). This suggests that s = m0 forces n <= m0^2.
- check_compose.py: the composition facts of §1 hold on 300 random pairs. (x0x2∨x1x3)∘(itself) has
  s0 = s1 = m0 = 4 on n = 16 and is Z4 wr Z4-invariant.
- cmin.py, cmin_deg.py: C_min vs s and deg (the counterexample in §6).

STILL MISSING:
- Deciding the route: by (B), fbs(f,0^n) = O(s^2) follows from Phi = O(s), that is, from a bound on fractional
  block sensitivity restricted to the images of one fixed (m0-1)-set, at every input. A bound Phi = O(s^2) would
  give m0·s^3 = Ω(n) and s = Ω(n^{1/4}). The danger is that OpenAI/Kang-type bs-vs-s gadgets make Phi large at
  intermediate inputs.
- Refuting the route: by (A) it suffices to exhibit ONE transitive f with n > m0·s^2, or with
  rho([[P0,Q0],[P1,Q1]])^2 < n/m0. Searches up to n = 20 found none (worst ratio 1/2). A refutation would need a
  profile with P0, Q1, Q0·P1 all << n/m0. By the m0 = 2 lemma this forces P0·P1 >~ n/8, which pushes such a
  profile towards Q0 << P0, and no candidate construction was found.
- The general exponent remains 1/5. The extremal regime for that bound (s ≈ m0 ≈ n^{1/5}) is not excluded.

==========================================================================================================
ADDENDUM (follow-up task): small sensitivity. N_G(s) = the largest n such that some non-constant f invariant
under the transitive group G on n points has s(f) <= s. By (A2), the n^{1/3} conjecture is equivalent to
"N_G(s) <= s^3 for every transitive G and every s", so one f with n > s(f)^3 would refute it.

RESULT (follow-up):
(F1) Computation, s <= 3. A non-constant f with s(f) <= 3 exists only for n <= 7 and n = 9, for every group in
     the following list:
       - Z_n for every n <= 55. For prime n this covers every transitive group, because a transitive
         group of prime degree p contains a p-cycle;
       - all regular groups of order 4, 6, 8, 9, 10, 12, 14, 15, 16 (all 14), 18 (all 5), 20 (all 5), 21, 22,
         24 (all 15), 25, 26, 27 (all 5) and 28 (all 4);
       - A4 acting on 6 points (minimal transitive, not regular).
     So N_G(3) = 9 and N_G(2) = 4 on all of these groups. This is not a theorem for all transitive groups of
     these degrees: minimal transitive groups that are not regular were not enumerated, except A4 on 6 points.
     Dihedral groups (natural action) contain Z_n, and affine groups contain their translation subgroup (Z_n, or
     Z_p^k over F_{p^k}, which is in the list), so these searches already cover them.
(F2) Extremal functions.
     - n = 9, s = 3: exactly 3 functions for Z_9 (f(0) = 0): OR3∘AND3, AND3∘OR3 and AND3∘NAE3. For Z_3^2 there are
       12: the same three types on each of its 4 block systems. All of them are 3-block compositions.
     - n = 7, s = 3: "contains a line of the Fano plane" (difference set {0,2,3} mod 7), its dual, and
       non-monotone functions with m0 = m1 = 2.
     - s <= 4 exists for n = 8..12, 14 and 16 (cyclic):
       - n = 12: OR3∘AND4 and OR4∘AND3, among others;
       - n = 14: g∘AND2, where g = "contains an edge of the 7-cycle {i, i+3}" on Z_7 (monotone, 7 minterms
         {i, i+3, i+7, i+10});
       - n = 16: OR4∘AND4 and (x0x2∨x1x3)∘(x0x2∨x1x3).
       For n = 13, 15, 17–20 (cyclic) the solver timed out, so these are undecided.
     - Do they generalize? Every example has log n / log s <= 2 (n = 9 at s = 3 gives exactly 2; n = 14 and 16 at
       s = 4 give 1.90 and 2; n = 7 at s = 3 gives 1.77), and composition preserves this exponent. Their families (OR_a∘AND_b, iterated compositions) give
       n <= s^2, which is worse than Chakraborty's family: that one has n ≈ s^3/36, which overtakes s^2 only for
       s > 36. So nothing here beats Chakraborty's constant, and no family with s^3 < n appears. In this range
       N(s) is about s^2, far below s^3. This is consistent with the conjecture but says nothing about the cubic
       regime, which starts only near s ≈ 36.
(F3) Lemma P (partition lemma), proved. Suppose s(f) <= m, f = 0 on all inputs of weight < m, and the weight-m
     1-inputs are exactly the blocks of a partition of [n] into m-sets. Then f = OR∘AND_m, so n <= m^2.
     This lemma removes the only branch that needed truncation depth 9 in the computation.
(F4) Lemma L (the class s1 = m0), proved. If f(0) = 0 and s1(f) = m0(f) = m, let H be the minimum 1-sets. Then:
       - f(X) = 0 for every X that contains no member of H;
       - f(X) = 1 for every X that contains exactly one member of H, and also for all X + y with such X;
       - f(X + y) = 1 whenever X is H-free and X + y contains exactly two members.
     Consequently s0 >= #{y : X + y contains 1 or 2 members} for every H-free X. This is the kind of structure
     that Chakraborty's minterm-transitive argument uses (as the brief summarizes it), here under the different
     hypothesis s1 = m0. I did not turn it into a packing bound: cross-members are not controlled.
(F5) Proposition M, proved. If s(f) <= 3 and m0 = 3, and no pair lies in 3 members of H, then f = OR over H.
     So f is monotone and n <= 9. The same holds with m1 in place of m0.
     Proposition M' (same proof): if s <= 3, m0 = 3 and n >= 10, then some 5-set that contains a member has
     f = 0, and every such 5-set is a "full fan" I ∪ N(I) with |N(I)| = 3.
(F6) Proposition D, proved. If m0 = 2 and the graph of minimum 1-pairs has degree d with 2d > s0, then
     (n-1-d)(2d-s0) <= d(d-1) + 2d(s1-2). For s <= 3 this gives n <= 9 (d = 2) and n <= 8 (d = 3).
(F7) An explicit bound for N(3) (task 2): only partial.
     - Simon's theorem (a known general result; I quote it from memory: a function of n relevant variables has
       s >= (1/2)log2 n - O(log log n)) already gives N(3) <= about 200-256.
     - (B) gives n <= 8·3·6 + 12 = 156 when m0 = 2.
     - With (F3)-(F6), N(3) = 9 holds for every transitive f except when BOTH f and its dual f(1-x) are of one of
       two types:
         (i) m0 = 2 and the minimum 1-pairs form a perfect matching;
         (ii) m0 = 3 and some pair I has codegree 3 and its "full fan" F = I ∪ N(I) has f(F) = 0.
       AND3∘NAE3 at n = 9 is of type (ii), so type (ii) is not empty. I did not close (i) or (ii). So I have no
       explicit C better than Simon's.

PROOFS (follow-up). Throughout, f(∅) = 0, sets stand for inputs, and s <= S.
 Basic rule (R). If f(X) = v and at least S+1 neighbours of X have value ≠ v, then s(f,X) > S. So if |X| >= S+1
   and all down-neighbours X−x have the same value v, then f(X) = v. And if some neighbours already account for
   S sensitive positions of X, all other neighbours have value f(X).
 Lemma P. Let P be the partition into blocks.
   (i) If X contains no block, then f(X) = 0. Induction on |X|: this holds for |X| <= m by hypothesis. For
       |X| >= m+1 all down-neighbours contain no block, so they are 0, and (R) gives f(X) = 0.
   (ii) If X contains exactly one block B, then f(X) = 1 and every t in B is sensitive at X. Induction on
       |X \ B|. The base case is f(B) = 1, with B−t of weight m−1, so f(B−t) = 0. For the step, X = X' + e,
       where X' ⊇ B contains exactly one block. The m points of B are sensitive at X', so e is not, and
       f(X) = 1. Then X−t contains no block, so f(X−t) = 0 by (i).
   (iii) If X contains at least two blocks, then f(X) = 1. Every down-neighbour still contains a block, so by
       (ii) and induction it is 1. If f(X) were 0, then s(f,X) >= |X| >= 2m > m.
   So f = OR∘AND_m. The input with m−1 points of every block is a 0-input sensitive at n/m points, so
   n/m <= m. ∎
 Lemma L. (a) H-free sets: induction as in P(i). A set of size <= m that is not in H is 0, and a set of size
   >= m+1 whose down-neighbours are all 0 would have s1 >= m+1 > s1.
   (b) Let X contain exactly one member T. Then the points of T are sensitive at X, because X−t is H-free, and
   these m positions exhaust s1 = m. So every other neighbour of X equals f(X). Induction on |X \ T|, starting
   from f(T) = 1, gives f(X) = 1 and f(X+y) = 1.
   (c) Let X + y have exactly two members M1, M2, both containing y. Pick z in M1 \ M2. Then X + y − z contains
   exactly one member (M2), so by (b) its up-neighbour X + y is 1. ∎
 Proposition M. Here s1 = m0 = 3, so Lemma L applies, and every 4-set containing a member is 1.
   Let Z be a 5-set containing members, and let I be the intersection of all members in Z.
     - One member: f(Z) = 1 by L(b).
     - |I| <= 1: at least 4 down-neighbours contain a member, so they are 1, and (R) gives f(Z) = 1.
     - |I| = 2 and Z contains exactly 2 members I+w1, I+w2: Z − w1 has exactly one member, so f(Z) = 1 by L(b).
     - |I| = 2 and Z contains 3 members I+w: then N(I) = Z \ I is a full fan, which needs codegree 3.
   So without codegree-3 pairs, every 5-set containing a member is 1. More generally this holds whenever
   every full fan is a 1-input. For |Z| >= 6, at least |Z| − 2 >= 4 down-neighbours contain a member, and by
   induction f(Z) = 1. So f = OR over H. This also proves M': if every 5-set containing a member were 1, f
   would be OR over H, and the argument below would give n <= 9.
   Let X be a maximal H-free set. Then f(X) = 0 and f(X+y) = 1 for every y outside X, so n − |X| <= s0 <= 3.
   The complement D of X meets every member. Count incidences of members with points: each point lies in the
   same number r of members, by transitivity. Then n·r/3 = |H| <= |D|·r, so n <= 9. ∎
 Proposition D. Let G2 be the graph of minimum 1-pairs; it is d-regular by transitivity.
   - At an edge ab (a 1-input), a and b are sensitive, so f(ab+c) = 0 for at most s1−2 points c (the
     exceptions of ab).
   - At a non-edge {a,c} (a 0-input), every b in N(a) ∪ N(c) is sensitive unless c is an exception of ab or a is
     an exception of cb. So 2d − |N(a)∩N(c)| − e(a,c) <= s0.
   - Summing over the n−1−d non-neighbours c of a: Σ_c |N(a)∩N(c)| <= d(d−1). By transitivity, each point is an
     exception of the same number of edges, at most d(s1−2)/2, so Σ_c e(a,c) <= 2d(s1−2). ∎

COMPUTATION (follow-up; new scripts in this folder):
- groups.py: regular actions of cyclic, abelian, dihedral, dicyclic, semidihedral, modular, Pauli, Heisenberg and
  semidirect-product groups, plus S4, SL(2,3), A4 (regular and on 6 points) and Z3⋊D4. The group axioms and
  element-order statistics are checked.
- lazy.py: lazy orbit generation, level by level up to weight W, with byte-table canonical forms over all group
  elements.
  - Constraints are complete below weight W and use only down-neighbours at weight W, so UNSAT at any W is a
    proof.
  - It adds the clause "some orbit of weight <= S is 1" (m0 <= s1 <= S). For n > S^2, the clause excl_part3
    removes the branch of Lemma P.
  - Option propm encodes Proposition M' as a clause, using auxiliary variables z_F: "some weight-2 orbit is 1,
    or some 5-orbit F containing a member has f(F) = 0".
  - test_propm.py checks that encoding at n = 9, with the n >= 10 guard lowered. Of the three Z_9 solutions,
    exactly AND3∘NAE3 survives, the one with exceptional fans, as it should.
  - validate_lazy.py: it agrees with brute force over all invariant functions (cyc 4-7, Z2^2, S3, A4 on 6)
    for S = 1..4.
- sweep.py, with logs in sweep_cyc_s3.log, sweep_other_s3.log and sweep_cyc_s4.log, raw output in sweep.jsonl:
  - every s <= 3 instance with n >= 10 is UNSAT at W = 5 or 6, with the partition branch removed by Lemma P;
  - without Lemma P, multiples of 3 need W = 9: verified directly for n = 12, 15, 18, 21, 24, 27;
  - Z_42 and Z_49 also needed Proposition M'. Their surviving W = 5 branch was a linear 3-uniform H, namely
    {i, i+12, i+18} and {i, i+14, i+21}, which Proposition M excludes;
  - n = 8 and n = 10 were checked by full search (W = n);
  - cover.py prints the per-group summary of all of this.
- enum_sol.py, summ_enum.py, enum_*.json: all solutions for n = 5, 6, 7 and 9. show_sol.py: the n = 14, s = 4
  example.
- s <= 4, n = 13 (full search, 160k conflicts, 560 s) is UNKNOWN; n = 18 and 20 are also UNKNOWN. The CDCL
  solver is too weak for these.

STILL MISSING (follow-up):
- Close types (i) and (ii) of (F7). That would give N(3) = 9 for all transitive groups.
  - For (ii) I derived (not written out in full): if f(F) = 0, then every pair inside N(I) has codegree 0, and
    every outside completion w of a pair {u,v} with u in I and v in N(I) has N(uw) = N(I).
  - Type (i) looks amenable to the counting of Proposition D, extended to weight 4.
- Decide s <= 4 for n = 13, 15 and 17–20, using a stronger solver or the analogue of Lemma P for m0 = 3 with
  slack 1.
- None of this reaches the asymptotic question. Small s cannot distinguish s^2 from s^3/36.
