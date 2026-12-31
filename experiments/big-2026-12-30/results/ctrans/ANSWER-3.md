VERDICT: partial

RESULT:
Notation. Gamma is a transitive group on [n] and f is non-constant and Gamma-invariant.
For b in {0,1}, s_b(f) = max of s(f,x) over inputs with f(x) = b.
A b-certificate is a partial assignment rho on a set S with f = b on every extension.
WLOG f(0^n) = 0 (otherwise negate f). Let T be a minimum-weight 1-set, m = |T|. Then m <= s_1(f).

(1) Packing theorem (Theorem 1). Let rho be a b-certificate on S, and w any input with f(w) = 1-b.
    Suppose sigma_1, ..., sigma_r in Gamma satisfy
        D_i ∩ sigma_l(S) = ∅ for all i != l,
    where D_i = { p in sigma_i(S) : (sigma_i rho)(p) != w_p }.
    Then some input z with f(z) = 1-b has s(f,z) >= r. Consequences:
    (a) s_{1-b}(f) >= ceil(n/|S|^2) for every b-certificate.
    (b) If rho is a 1-certificate with c1 ones and c0 zeros, then s_0(f) >= ceil( n / (c1(c1+2c0)) ).
        This uses base point 0^n, and the dual statement holds at 1^n.
    This bound is tight up to constants on Chakraborty's cyclic example (c1, c0 = Theta(k), s_0 = Theta(n/k^2)).

(2) Fractional version (Theorem 2). Let y = 1_D be a 1-input with |D| = a.
    Let w >= 0 be a weight on [n] \ D with w(B) >= 1 whenever B ⊆ [n] \ D and f(1_{D ∪ B}) = 0.
    Then s_0(f) >= ceil(r/2), where r = floor( n / (2a(a+|w|)) ).
    Corollary (Huang-free):
        n < 6 * s_0(f) * m * FC(f, 1_T),   hence   s_0(f)*s_1(f) > n / (6 FC(f,1_T)).

(3) Consequences for the conjecture. Let c0 be the number of zeros in any certificate of 1_T.
    (i)  s(f) >= ( n / (1 + 2 c0/m) )^{1/3}.
         So s = Omega(n^{1/3}) whenever 1_T has a certificate with O(m) zeros.
         In particular this holds when all minimal 1-certificates fix only ones (c0 = 0).
         It also contains the packing half of Chakraborty's minterm-transitive theorem, now for every transitive f.
    (ii) If c0 <= s(f)^alpha (alpha >= 1), then s(f) >= (n/3)^{1/(2+alpha)}.
         This beats n^{1/5} exactly when alpha < 3.
         The fractional form: n^{1/(2+alpha)} whenever FC(f,1_T) <= s^{1+alpha}.
    (iii) s_0(f) * s_1(f) >= n / (2 C(f,1_T)).
         So s_0 s_1 = Omega(sqrt n) whenever C(f,1_T) = O(sqrt n).

(4) Barrier (Theorem 3). R' is "exactly one valid block" on n = k^2 bits.
    A block of k bits is valid iff it equals e_{2l-1} + e_{2l} for some l.
    R' is transitive and s(R') = 2k = 2 sqrt(n).
    At both constant inputs, Theorems 1 and 2 give only s_0 >= 1 for R'. The fractional base-1^n case needs k >= 8.
    So single-level certificate packing alone cannot prove any polynomial lower bound for all transitive f.

Comparison with the frontier. This does NOT improve the unconditional exponent; n^{1/5} from the previous attempt remains the best known to us.
What is new:
  - Chakraborty's packing argument now works for every transitive f. The obstacles "several shapes" and "packed near-copies already contain another certificate" disappear.
  - The conjecture reduces to one quantity: the zero-part c0 of a certificate of a minimum-weight 1-input (or FC(f,1_T)), which must be O(s).
  - The Huang-free inequality n < 6 s_0 m FC(f,1_T) bounds the product s_0 s_1. The listed tools (n <= deg*FC with deg <= s^2) bound only max(s_0, s_1)^2.
  - Theorem 3 is a barrier for the lens.

KEY IDEA: Do not use the naive input "every packed copy minus one bit". That input may contain another certificate.
Instead work in the subcube where every coordinate outside the packed disagreement sets equals the base point. In it, take a (1-b)-input z* that maximizes the number of packed positions that disagree with the base point.
Every packed certificate is incomplete at z*. Restoring any missing position either completes a certificate (value b) or raises the potential (value b by maximality). So every packed copy contributes its own sensitive bit, and interference between copies is irrelevant.
Only the packing density matters. By transitivity (E_sigma|sigma(A) ∩ B| = |A||B|/n) the density is n/(c1(c1+2c0)).
For the fractional version, place the copies at random. Markov's inequality on the fractional certificate weight that other copies put on a copy shows most copies are "protected".

PROOF.

Lemma 0 (averaging). For A, B ⊆ [n] and sigma uniform in Gamma: E|sigma(A) ∩ B| = |A||B|/n.
  Proof: Pr[sigma(a) = p] = 1/n for all a, p, by transitivity. Sum over a in A and p in B.

Theorem 1. Write rho_i = sigma_i rho; this is a b-certificate on S_i = sigma_i(S), by invariance.
  Since f(w) = 1-b, w does not extend rho_i, so D_i is nonempty.
  The sets D_i are pairwise disjoint, because D_i ∩ D_l ⊆ D_i ∩ S_l = ∅.
  Let U = ∪ D_i and Q = { z : z_p = w_p for all p not in U }.
  Claim: if z in Q agrees with rho_i on D_i, then f(z) = b.
    For p in S_i \ D_i: p is not in D_l for l != i (as D_l ∩ S_i = ∅), and p is not in D_i, so p is not in U.
    Hence z_p = w_p = rho_i(p). So z extends rho_i.
  Potential: Phi(z) = #{ p in U : z_p != w_p }.
  Let z* maximize Phi over { z in Q : f(z) = 1-b }. This set is nonempty: it contains w.
  For each i, z* does not agree with rho_i on all of D_i (else f(z*) = b).
    On D_i, "agree with rho_i" means "differ from w". So there is p_i in D_i with z*_{p_i} = w_{p_i}.
  Then z' = z* xor e_{p_i} lies in Q and Phi(z') = Phi(z*) + 1. By maximality f(z') = b, so p_i is sensitive at z*.
  The p_i are distinct, so s(f,z*) >= r.

  (a) Greedy packing. Take images with pairwise disjoint supports sigma_i(S); this implies the hypothesis.
      If j images are chosen and jc^2 < n (c = |S|), Lemma 0 gives a sigma with E|sigma(S) ∩ union| = jc^2/n < 1, so one more image fits.
      Hence r >= ceil(n/c^2).
  (b) Take w = 0^n. Then D_i = sigma_i(C1), where C1 is the set of ones of rho and C0 its set of zeros (|C1| = c1, |C0| = c0).
      The hypothesis says: a new sigma needs sigma(C1) disjoint from all earlier sigma_l(S), and sigma(C0) disjoint from all earlier sigma_l(C1).
      Given j earlier images, Lemma 0 gives expected overlap c1*j(c1+c0)/n + c0*j*c1/n = j c1(c1+2c0)/n.
      This is < 1 while j < n/(c1(c1+2c0)). Hence r >= ceil(n/(c1(c1+2c0))).
      The dual statement at 1^n follows by applying this to x -> f(complement of x), which is still Gamma-invariant.

Lemma 1 (general maximal-point form; used for Theorem 2). Let f(0^n) = 0, P ⊆ [n], and D_1, ..., D_r ⊆ P pairwise disjoint and "good":
  f(1_{D_i ∪ W}) = 1 for every W ⊆ P \ D_i. Then s_0(f) >= r.
  Proof: let z* ⊆ P be a maximum-size set with f(1_{z*}) = 0 (the empty set qualifies).
    z* contains no D_i, since z* = D_i ∪ (z* \ D_i) would give value 1.
    So P \ z* contains a point of every D_i and |P \ z*| >= r.
    For e in P \ z*, the set z* + e ⊆ P is larger, so f(1_{z*+e}) = 1 and e is sensitive at 1_{z*}.
  More generally s_0(f) >= the transversal number of the good subsets of P.

Theorem 2. Pick sigma_1, ..., sigma_r independently and uniformly from Gamma. Let D_i = sigma_i(D) and w_i = w ∘ sigma_i^{-1}.
  By invariance, w_i(B) >= 1 whenever B ⊆ [n] \ D_i and f(1_{D_i ∪ B}) = 0.
  Call i isolated if D_i ∩ D_l = ∅ for all l != i. Call i safe if sum over l != i of w_i(D_l \ D_i) < 1.
  Let I be the set of indices that are isolated and safe, and P = ∪_{i in I} D_i.
  Each i in I is good for P. If W ⊆ P \ D_i had f(1_{D_i ∪ W}) = 0, then w_i(W) >= 1.
    But W ⊆ ∪_{l in I, l != i} D_l, so w_i(W) <= sum_{l != i} w_i(D_l \ D_i) < 1. Contradiction.
  By Lemma 1, s_0(f) >= |I|.
  Lemma 0 gives E|D_i ∩ D_l| = a^2/n and E w_i(D_l) = a|w|/n for l != i.
    So E#(non-isolated) <= r(r-1)a^2/n, and by Markov E#(unsafe) <= r(r-1)a|w|/n.
  Hence E|I| >= r - r(r-1)a(a+|w|)/n > r/2 for r = floor(n/(2a(a+|w|))).
  Corollary: take y = 1_T and let w be an optimal fractional certificate of 1_T, restricted to [n] \ T.
    It carries weight >= 1 on each t in T, since singletons of T are sensitive. So a + |w| <= FC(f,1_T).
    Then s_0 > (n/(2m FC) - 1)/2, i.e. n < 2m FC(2 s_0 + 1) <= 6 s_0 m FC (as s_0 >= 1). Finally m <= s_1.

Corollaries (3).
  Every certificate of 1_T contains T, because every t in T is sensitive at 1_T. So c1 = m.
  (i)  With lambda = c0/m: s >= max(m, n/(m^2(1+2 lambda))) >= (n/(1+2 lambda))^{1/3}.
  (ii) s >= n/(m(m+2c0)) >= n/(s(s+2s^alpha)) >= n/(3 s^{1+alpha}).
       The fractional form uses n < 6 s m FC.
  (iii) m(m+2c0) <= 2m C(f,1_T), so s_0 s_1 >= s_0 m >= n/(2C(f,1_T)).

Theorem 3 (barrier). R' on k blocks of k bits (k even >= 4); R'(x) = 1 iff exactly one block is valid.
  Transitivity. Gamma = S_k on blocks × (S_{k/2} wr S_2) inside each block is transitive.
  Sensitivity. One flip changes the validity of at most one block. Let v be the number of valid blocks.
    v = 1: the k bits of the valid block, plus at most one bit per other block (a block at distance 1 from a valid pattern has a unique repair), giving <= 2k-1.
    v = 0: at most k.  v = 2: exactly 2k.  v >= 3: 0.
    So s(R') = 2k.
  Certificates. A 1-certificate must fix one block completely to a valid pattern and force every other block invalid.
    If no block were forced valid, all free blocks could be made invalid, giving v = 0.
    A block is forced invalid iff, for every pair l, the block has a fixed 1 outside pair l or a fixed 0 inside pair l.
    So each other block costs at least one of: (1 one + 1 zero), (2 ones), or (k/2 zeros).
    Relative to 0^n: c1(c1+2c0) is minimised at an endpoint of a concave function, giving
        min c1(c1+2c0) = 2(k-1)(k+2) > n.
    So Theorem 1(b) gives s_0 >= 1, and 1(a) gives n/c^2 < 1 (every certificate has c >= 2k).
    Relative to 1^n (where R'(1^n) = 0): c1 >= k-2 and c1+2c0 >= 4k-1, so the product is >= n.
  Fractional, base 0^n. Let u0 (u1, u2) count the other blocks of y with 0 (1, >= 2) ones.
    Then a >= 2 + u1 + 2u2 and |w| >= (k-2) + u1 + (k/2)u0.
    Minimising over u0 in [0, k-1] (concave) gives a(a+|w|) >= k^2 + k > n, so r = 0.
  Fractional, base 1^n. GAP: a hand count suggests a(a+|w|) >= n for k >= 8. It is not machine-checked, so do not rely on it.
    The integral statements and the fractional base-0^n statement do not depend on it.
  Remark. In R', the second-level "killers" are pairs completing another block. Relative to base set S = the valid block, they are pairwise disjoint and protected.
    Lemma 1' below then gives s_1 >= k-1 directly. A multi-level version with dense, group-driven packing is what is missing.

Lemma 1' (base-set form, any f; no symmetry used). Let S ⊆ [n] and v = f(1_S).
  Call B ⊆ [n] \ S a killer if f(1_{S ∪ B}) != v, and minimal if no proper subset is a killer. Then:
  (a) Every minimal killer has |B| <= s_{1-v}(f).
      At 1_{S ∪ B}, every element of B is sensitive, by minimality.
  (b) If P ⊆ [n] \ S contains pairwise disjoint killers B_1, ..., B_q, each protected (f(1_{S ∪ B_j ∪ W}) != v for all W ⊆ P \ B_j), then s_v(f) >= q.
      Apply Lemma 1 to x -> f(1_S ∪ x) on the coordinates [n] \ S, negated if v = 1.

GAP: none in the statements above. The unconditional improvement over n^{1/5} is NOT obtained (see STILL MISSING).

COMPUTATION: The scripts are in this folder; boolib.py holds the measure code.
- verify_thmA.py: 37,004 checks of Theorem 1 (pairs of a random cyclic f with n = 5..8 and a certificate). The exact maximum packings were found by clique search over shifts. 0 violations. Equality s_0 = packing bound occurred 12 times.
- verify_lemmaG.py: 8,430 checks of Lemma 1 and its transversal form on random cyclic f, n = 5..9, with random P. 0 violations.
- verify_levelL.py: 3,643 checks of Lemma 1' (a) and (b) on random (non-symmetric) f with n = 4..8, random base sets S, and random P. 0 violations; 430 cases had q >= 2.
- rprime.py: R' with k = 4 (n = 16) has s = 8 = 2k. The minimum of c1(c1+2c0) over 1-certificates is 36 = 2(k-1)(k+2) > n, so Theorem 1 gives 1.
- exp1.py, exp2.py, search_s2.py (side question, general f): "some input has C(f,x) <= s(f)" and "some input has bs(f,x) <= s(f)" are both false.
    The 24 degree-2 functions on 4 variables with s = 2 have C = bs = 3 at every input.
    Composing them gives min_x FC(f,x) >= s^{log2 3}.
    An exhaustive search of all s <= 2 functions on up to 6 variables found min_x bs <= 3.
- exp3.py: all cyclic functions with n = 6, 7 (basic measures). This is too small to see asymptotics.

STILL MISSING:
- An upper bound on the zero-part of a certificate of a minimum-weight 1-input, or on FC(f,1_T), in terms of s.
    O(s) would give the conjecture; s^{3-delta} would beat n^{1/5}.
    More generally one needs a 1-input y with |y| * FC(f,y) <= s^{4-delta}.
- This route has a hard ceiling. FC(f,x) >= n/deg(f) everywhere (previous result (iii)), so Theorem 2 can never give more than s_0 >~ deg/m.
    It therefore improves the exponent only if low-weight 1-inputs have fractional certificates within poly(s) of this minimum.
    For general (non-transitive) f, min-over-inputs certificates can be s^{1.58}, so transitivity must be used.
- Theorem 3 shows that a multi-level packing is needed. Copies are protected at level 1, killers at level 2, and so on; the base points are the protected configurations of the previous level.
    Level 2 already handles R'. What is missing is a group action at levels >= 2 to make the packing dense.
