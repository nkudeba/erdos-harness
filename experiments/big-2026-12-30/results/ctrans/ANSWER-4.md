# ctrans-4: towards s(f) = Omega(n^{1/3}) for transitive f

## VERDICT
failed on the main goal: the exponent 1/5 is NOT improved.
Partial side results: two exact reductions, one new general inequality (proved and machine-tested), and route (c) refuted. One candidate lemma was refuted and one stays open.

## RESULT
Notation. Gamma is a transitive group on [n]. f is Gamma-invariant and non-constant, with f(0^n) = 0 (WLOG).
m0 = min weight of a 1-input; T is such a minimum 1-set. m1 is the same for x -> f(complement x).
s_v = max sensitivity over inputs of value v. fbs(f,x) = FC(f,x) (LP duality).
K denotes absolute constants.

R1 (exact identity). n = m0 * fbs(f,0^n). Hence, if fbs(g) <= K s(g)^beta for every Boolean g
(or only at 0^n for transitive g), then n <= K s(f)^{1+beta}.
  - beta = 4 is known (Kulkarni-Tal fbs <= K deg~^2, plus Huang). It gives exactly the known n^{1/5}.
  - beta = 3 would give n^{1/4}.
  - The quadratic bound fbs = O(s^2) would give the full conjecture n <= K s^3. Chakraborty's function has fbs(f,0) ~ s^2, so beta = 2 is the only exponent consistent with the conjecture.
  So beating 1/5 for transitive f follows from any general improvement fbs <= s^{4-delta}, which is open as far as we know.
  A transitive-only proof must use more than this identity.

R2 (shape of a counterexample). Suppose n >= s^{5-delta}. Then:
  (a) m0, m1 >= s^{1-delta}/K.
  (b) fbs(f,0^n) >= s^{4-delta}. This is a quartic fbs-vs-s gap. The best known separation is quadratic.
  (c) FC(f,x) = fbs(f,x) >= n/deg(f) >= s^{3-delta} at EVERY input x.
  (d) At 1_T the fractional packing of killers is >= s^{3-delta}/6 - s, and every killer has size <= s_0.
  Likewise, if n >= s^{4+gamma}, then fbs(f,x) >= s^{2+gamma} at every x.
  So refuting n^{1/4} requires a super-quadratic fbs-vs-s separation at every point.

R3 (revival inequality; holds for every f, not only transitive ones).
  Setting: z is any input with v = f(z), and y is any fractional packing of value kappa of the minimal sensitive blocks at z.
  For a block B, let rho(B) be the fractional transversal number of the minimal "revivers" R ⊆ [n]\B, i.e. those with f(z ⊕ B ⊕ R) = v.
  Then
      kappa < 2(2 s_v + 1) (s_{1-v} + rho_bar),   where rho_bar = sum_B y_B rho(B) / kappa.
  Corollary: fbs(f,z) <= 12 s_v(f) C_{1-v}(f), because rho(B) <= C(f, z⊕B).
  At z = 0^n for transitive f it reduces to ANSWER-3 Theorem 2 (n < 6 s_0 m FC(f,1_T)).
  We could not check the literature (no web), so the corollary may already be known.

R4 (route (c) is false as stated). Rubinstein's function R is transitive, with s(R) = Theta(sqrt n) and bs(R,0^n) = n/2.
  Hence C(R) >= n/2 = Theta(s^2), so "C(f) <= s^{3/2} polylog for transitive f" fails.
  The correct certificate facts are:
  - n <= C_min,0 * C_min,1.
  - n <= deg(f) * FC(f,x) for every x.
  Consequently FC_min(f) <= s^{3-delta} would give s >= n^{1/(5-delta)}, and FC_min <= s would give n^{1/3}.

R5 (lambda reformulation). lambda(f) = lim s(f^{∘k})^{1/k} equals the max, over pairs (0-input row, 1-input row), of the spectral radius of
  [[p0,q0],[p1,q1]]. Here p = number of sensitive positions currently 0 and q = number currently 1.
  Since lambda(f) is within a factor 2 of max(P0, Q1, sqrt(Q0 P1)), the conjecture holds for all transitive f if and only if,
  for some fixed c > 0 and every transitive f, max(P0, Q1, sqrt(Q0 P1)) >= c n^{1/3}.
  The reformulation proves nothing new by itself.

R6 (candidate lemmas).
  LMH: "no sensitive block smaller than m at x, and k disjoint sensitive m-blocks at x, imply k m <= K s^2".
    It would have implied the conjecture. It is REFUTED by Chakraborty's function at 0^n: k ~ n/m and m ~ s, so k m ~ n ~ s^3.
    Small MILP cases cannot see this.
  DFH (OPEN): "if f has k pairwise disjoint monomials of degree deg(f) = d, then s(f)^2 >= k d".
    DFH gives n^{1/4} for transitive f. Even s >= c k^alpha sqrt(d) with alpha > 1/10 beats n^{1/5}.
    The ratio s^2/(kd) is submultiplicative under composition, so DFH is either exactly true or polynomially false.
    Tests: no violation among all 65534 non-constant f on 4 variables, and no counterexample in the small MILP cases.

## KEY IDEA
Every known route to the n^{1/5} bound goes through the identity n = m0 * fbs(f,0^n).
A counterexample to any improvement must have fbs ≈ s^4 at 0^n and fbs ≥ s^{3-o(1)} at every input, a far larger fbs-vs-s gap than any known.
So the missing ingredient is an fbs-vs-s bound (general, or at the points 0^n and 1_T of transitive functions) beating s^4 and s^3 respectively.
The revival inequality is a step in that direction: it bounds fbs at any point by s_v times (s_{1-v} + average fractional reviver cover).
Iterating it only gives n ≲ s^3 (s + rho), which does not close the gap.

## PROOF
Proof of R1. The minimal sensitive blocks at 0^n are the minimal 1-sets, each of size >= m0.
  Any fractional packing y satisfies sum_B y_B |B| <= n, hence total <= n/m0.
  Conversely, put weight n/(m0 |O|) on each set of the Gamma-orbit O of T. By transitivity every point lies in exactly m0|O|/n of these sets, so this is a packing of value n/m0.
  Hence fbs(f,0) = n/m0. Since m0 <= s_1 (all of T is sensitive at 1_T), n <= s * fbs(f,0) <= K s^{1+beta}.

Proof of R2. By Kulkarni-Tal, n/m0 = fbs(f,0) <= K deg~^2 <= K deg^2 <= K s^4. This gives (a) for m0; apply it to f(complement x) for m1.
  (b): fbs(f,0) = n/m0 >= n/s.
  (c): Let M be a max-degree monomial. Restrict f to the subcube x ⊕ 2^M. Its coefficient on M is still c_M != 0, so f is non-constant there, and some sensitive block at x lies inside M.
    Hence w(sigma(M)) >= 1 for every fractional certificate w of x and every sigma in Gamma.
    Averaging over sigma gives d|w|/n >= 1, so FC(f,x) >= n/d >= n/s^2.
  (d): ANSWER-3 gives FC(f,1_T) > n/(6 s_0 m0). Also FC(f,1_T) = m0 + (fractional cover of the killers), and killers have size <= s_0 (ANSWER-3 Lemma 1'(a)).

Proof of R3.
  Lemma (base-point form of ANSWER-3 Lemma 1'). Let P ⊆ [n] contain pairwise disjoint B_1..B_q with f(z⊕B_j⊕W) != v for all W ⊆ P\B_j. Then s_v(f) >= q.
    Proof: take W* ⊆ P of maximum size with f(z⊕W*) = v (W* = ∅ qualifies). W* contains no B_j, so P\W* meets every B_j.
    Each e in P\W* gives f(z⊕W*⊕e) != v by maximality, so e is sensitive at the v-input z⊕W*.
  Main argument. Sample B_1..B_q iid from y/kappa. Then Pr[p ∈ B_l] <= 1/kappa for every point p.
    Every minimal block has |B| <= s_{1-v}, since all of B is sensitive at z⊕B.
    Call i isolated if B_i is disjoint from all other B_l: Pr[not isolated] <= (q-1) s_{1-v}/kappa.
    Let w^i be an optimal fractional transversal of the revivers of B_i (supported on [n]\B_i, total rho(B_i)).
    Call i safe if sum_{l≠i} w^i(B_l) < 1. Then E[w^i(B_l) | B_i] <= rho(B_i)/kappa, so by Markov Pr[unsafe] <= (q-1) rho_bar/kappa.
    Let I be the set of isolated and safe indices and P = ∪_{i∈I} B_i. Each B_i with i in I is protected:
      a W ⊆ P\B_i with f(z⊕B_i⊕W) = v would contain a minimal reviver, so w^i(W) >= 1.
      But w^i(W) <= sum_{l≠i} w^i(B_l) < 1, a contradiction.
    By the Lemma, s_v >= E|I| >= q - q(q-1)A/kappa, with A = s_{1-v} + rho_bar.
    Take q = floor(kappa/(2A)). This gives s_v > q/2 > kappa/(4A) - 1/2, i.e. kappa < 2A(2 s_v + 1).
    If kappa < 2A the claim is trivial.
  Corollary: a certificate S of z⊕B hits every reviver, and the revivers avoid B, so S\B is a transversal. Hence rho(B) <= C(f,z⊕B) <= C_{1-v}; also s_{1-v} <= C_{1-v}.

Proof of R4. R = OR over k blocks of k bits. A block is valid iff it equals e_{2l-1} + e_{2l}.
  Gamma = S_k on the blocks × (S_{k/2} wr S_2) inside each block is transitive.
  Sensitivity: a 1-input with one valid block has <= k + (k-1) sensitive bits; a 0-input has <= k (at most one repair per block). So s <= 2k.
  The k/2 pairs in each block are disjoint sensitive blocks at 0^n, so bs = n/2 <= C(R).
  For n <= C_min,0 C_min,1: some sigma with E|sigma(S0) ∩ S1| = |S0||S1|/n < 1 would make a 0-certificate and a 1-certificate compatible.
  For n <= deg * FC: see R2(c).

Proof of R5. s_v(f∘g) = max over y with f(y) = v of p(y) s_0(g) + q(y) s_1(g).
  Inside each sensitive block take an inner input of value y_i with maximum sensitivity. Flips in insensitive blocks change nothing.
  So the vector (s_0, s_1)(f^{∘k}) evolves by a max over rows chosen independently for each value.
  Its growth rate is the joint spectral radius of a family with independent row uncertainty, which equals the max spectral radius over row selections (Blondel-Nesterov).
  For a non-negative 2x2 matrix, max(a, d, sqrt(bc)) <= rho <= 2 max(a, d, sqrt(bc)).
  f^{∘k} is transitive on n^k points (wreath product), and lambda(f^{∘k}) = lambda(f)^k, so constants disappear: lambda >= c n^{1/3} for all transitive f implies lambda >= n^{1/3}.

Proof of R6.
  LMH: Chakraborty's cyclic function (n ~ k^3, s = Theta(k)) has minimal 1-sets at 0^n equal to the runs of k consecutive ones.
    These are minimal: a shorter run gives no pattern. There are about n/k pairwise disjoint runs, and no smaller sensitive block exists.
    So k_pack * m0 ~ n ~ s^3, which is not O(s^2).
  DFH implications: the Gamma-images of a top monomial M (|M| = d) are again top monomials. Greedily, j disjoint images leave expected overlap j d^2/n < 1, so k >= n/d^2.
    DFH then gives s^2 >= n/d >= n/s^2. With s >= c k^alpha sqrt(d), d >= n^{1/3} (ANSWER) and d <= s^2, we get s >= c n^{1/6 + alpha/3}.
    Composition: the top part of f∘g is the top part of f applied to the top parts of g, with no cancellation. So k(f∘g) >= k_f k_g, d multiplies, and s(f∘g) <= s_f s_g.

## COMPUTATION
All runs are in this folder, under 10 minutes each (py -3.12, numpy + scipy HiGHS).
- blib.py: measures (s, deg, minimal blocks, bs, C, FC). g_check.py: the 4-variable g with bs = C = FC = 3, s = deg = 2 has an automorphism group of size 2, so it is NOT transitive.
- trans_scan.py: exhaustive over Z_n-invariant f for n = 4, 5, 6. FC_min <= s always, so small n says nothing.
- dir_dfs.py: directional-sensitivity orbit DFS (P0, Q0, P1, Q1 bounds), adapted from ctrans/sens_dfs.py.
  validate_dir.py checks it against brute force for all cyclic n = 3..7 and all 256 bound vectors each: 0 mismatches.
- revival_test.py / revival_struct.py / revival_trans.py test R3 with the stronger constant 4 s_v(...).
  No violations on 1440 random (f,z) pairs (n = 6, 7), on structured functions at all inputs (OR(Rubinstein), OR(AND), g, AND(g), OR(g), ...), or on 440 (f,z) pairs of random Z_8, Z_2xZ_4, Z_9, Z_3xZ_3-invariant f.
  Worst ratios: 0.15, 0.10 and 0.04 respectively.
- ident_check.py: n = m0 fbs(f,0) and deg * FC_min >= n hold on 36 random transitive f (n = 8, 9): 0 failures.
- dfh_scan.py: all 65534 non-constant f on 4 variables; worst s^2/(kd) = 1.0 (no DFH violation).
  dfh_milp.py (functions on exactly kd variables): (k,d,S) = (2,2,1), (2,3,2), (3,2,1), (4,2,2), (2,4,2), (3,3,2) are all INFEASIBLE, consistent with DFH.
- chak.py: Chakraborty-type cyclic functions, n <= 20: deg, top monomials, disjoint top count. DFH holds; there is only 1 disjoint top monomial there.
- lmh_milp.py: (n,m,k,S) = (6,2,3,2), (8,2,4,2), (7,2,3,2) INFEASIBLE; (10,2,5,3) hit the time limit.
  These sizes are too small to show the asymptotic refutation in R6.

## STILL MISSING
- Any exponent > 1/5. By R1 and R2, the cleanest sufficient statements are fbs(f,0^n) <= s^{4-delta} for transitive f with m0 ≈ s, or FC(f,1_T) <= s^{3-delta}, or FC_min <= s^{3-delta}.
- A proof (or refutation) of DFH, or of its weak form s >= c k^alpha sqrt(d) with alpha > 1/10.
- A literature check of the R3 corollary fbs_v <= 12 s_v C_{1-v}.
- A converse to R1: does a general function with fbs >> s^2 yield a transitive one with n >> s^3? If so, the transitive problem is equivalent to the general fbs-vs-s problem.
- Barrier recalled from memory, not re-verified: transitive functions with small approximate degree exist, so deg~-based arguments cannot by themselves go past the KT-tight case m ≈ sqrt n.
