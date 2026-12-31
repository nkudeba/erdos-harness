VERDICT: partial

RESULT: For every non-constant transitive f on n variables:
  (1) s(f)·deg(f) ≥ √n, so s(f) ≥ n^{1/6}. The proof uses only Huang's theorem and a two-line Markov-inequality argument.
  (2) s(f)·fbs(f,0^n) ≥ n. In fact m_0·fbs(f,0^n) = n exactly, where m_0 is the size of a smallest sensitive block at 0^n. Adding Kulkarni–Tal's fbs = O(deg~^2) and Huang gives s(f)·deg~(f)^2 = Ω(n), so s(f) = Ω(n^{1/5}).
  (3) deg(f)·FC(f,x) ≥ n for every input x. With Kulkarni–Tal this gives deg(f) = Ω(n^{1/3}), up from deg ≥ deg~ = Ω(n^{1/4}). It also gives s(f) = Ω(n^{1/3}) whenever deg(f) ≤ s(f), and elementarily n ≤ s·deg^3.
  (4) A general lemma: s_0(f) is at least the largest number of 1-certificates with pairwise disjoint supports (and s_1 likewise for 0-certificates). For transitive f this gives s(f) ≥ n/C_min(f)^2, where C_min(f) = min_x C(f,x). So the conjecture holds whenever C_min(f) = O(s(f)), which includes Chakraborty's minterm-transitive case.
 Comparison: the brief lists s = Ω(n^{1/8}) as the best unconditional bound. (1) and (2) improve the exponent to 1/6 and 1/5. The conjecture (1/3) remains open.
 Honesty note: these are short combinations of classical ingredients (Sun-type packing at 0^n, Nisan–Szegedy, Huang, Kulkarni–Tal). The inequality in (2) is very probably the one behind Kulkarni–Tal's conditional statement. With no literature access I cannot rule out that (1)–(3) are recorded somewhere. They are not in the frontier listed in the brief.

KEY IDEA: Look at the Γ-fixed input 0^n. A smallest sensitive block B there (|B| = m_0) is fully sensitive at the input 1_B, so s ≥ m_0. Its Γ-images are all sensitive blocks at 0^n. Greedy packing gives at least n/m_0^2 disjoint ones, and putting weight 1/r on each image gives a fractional packing of value exactly n/m_0. Block sensitivity is at most deg^2 (Markov), fractional block sensitivity is O(deg~^2) (Kulkarni–Tal), and deg ≤ s^2 (Huang). So the size m_0 that Sun's argument only charged to bs is in fact charged to s, and the exponent improves. Separately, every certificate meets every maximum-degree monomial; averaging over the Γ-orbit of such a monomial gives deg·FC ≥ n.

PROOF.
Notation. Γ ≤ S_n is transitive and f is Γ-invariant and non-constant. For T ⊆ [n], 1_T is the indicator vector of T. A sensitive block at x is a set D with f(x⊕1_D) ≠ f(x). bs, fbs, C and FC denote block sensitivity, fractional block sensitivity, certificate complexity and fractional certificate complexity; FC(f,x) = fbs(f,x) by LP duality. Write f = Σ_T c_T x^T for the multilinear expansion, and d = deg f.

Fact 0 (invariance). The brief's invariance f(x_{σ(1)},…,x_{σ(n)}) = f(x), applied to x = 1_T, gives f(1_{σ^{-1}T}) = f(1_T). Since Γ is a group, f(1_{σT}) = f(1_T) for all σ ∈ Γ. Uniqueness of the multilinear expansion gives c_{σT} = c_T. For uniform σ ∈ Γ and fixed i, σ(i) is uniform on [n], because the fibres of σ ↦ σ(i) are cosets of the stabiliser. Hence for A, D ⊆ [n]: E_σ|σ(A) ∩ D| = |A||D|/n, and Pr[i ∈ σ(A)] = |A|/n.

Lemma 1 (Markov form of Nisan–Szegedy). bs(f,x) ≤ d^2 for every x.
Proof. Take disjoint sensitive blocks B_1..B_k at x and set G(z) = f(x ⊕ ⋃_{z_i=1} 1_{B_i}) for z ∈ {0,1}^k. Each coordinate of x⊕… is affine in a single z_i, so the multilinear polynomial P_G has degree ≤ d. Let R(u) = P_G(u,…,u) = E[G(Z)] with Z_i ~ Bernoulli(u) i.i.d. Then R maps [0,1] into [0,1] and has degree ≤ d, and R'(0) = Σ_i (G(e_i) − G(0)) = ±k. Apply Markov's inequality to t ↦ 2R((1+t)/2) − 1 on [−1,1]: |R'(u)| ≤ d^2, so k ≤ d^2. □

Theorem 1. Let m_0 = min{|T| : f(1_T) ≠ f(0^n)}. Then m_0 ≤ s(f), bs(f,0^n) ≥ n/m_0^2 and n ≤ m_0^2·deg(f)^2. Hence s(f)·deg(f) ≥ √n, and by Huang (deg ≤ s^2) s(f) ≥ n^{1/6}.
Proof.
- m_0 exists because f is non-constant. Let |B| = m_0 attain it.
- For j ∈ B, |B∖{j}| < m_0, so f(1_{B∖j}) = f(0^n) ≠ f(1_B). Thus every j ∈ B is sensitive at 1_B, and s(f) ≥ m_0.
- By Fact 0 every image σ(B) is a sensitive block at 0^n.
- Greedy packing: suppose t disjoint images with union U are placed and t·m_0^2 < n. Then E_σ|σ(B) ∩ U| = m_0·t·m_0/n < 1, so some σ(B) misses U and can be added. Hence there are at least n/m_0^2 disjoint sensitive blocks, so bs(f,0^n) ≥ n/m_0^2.
- Lemma 1 gives n/m_0^2 ≤ d^2, i.e. n ≤ m_0^2 d^2 ≤ s^2 d^2 ≤ s^6. □

Theorem 2. fbs(f,0^n) = n/m_0, so s(f)·fbs(f,0^n) ≥ n. With fbs(f) = O(deg~(f)^2) and deg~ ≤ deg ≤ s^2: s(f)·deg~(f)^2 = Ω(n) and s(f) = Ω(n^{1/5}).
Proof.
- Upper bound: the uniform vector v_i = 1/m_0 is a fractional certificate at 0^n, since every sensitive block there has ≥ m_0 elements. So fbs(f,0^n) = FC(f,0^n) ≤ n/m_0.
- Lower bound: let O be the set of distinct images of B. Γ preserves O and acts transitively on [n], so every point lies in the same number r = |O|m_0/n of members of O. Weight 1/r on each member is a fractional packing of sensitive blocks of value |O|/r = n/m_0.
- So n = m_0·fbs(f,0^n) ≤ s·fbs(f,0^n).
- The bound fbs(f) = O(deg~(f)^2) is Kulkarni–Tal's deg~ = Ω(√RC), with RC = Θ(fbs) (Aaronson). One proof: lift f to f∘OR_M, where rational weights become disjoint blocks; then apply bs = O(deg~^2) (Nisan–Szegedy), deg~(OR_M) = O(√M), and Sherstov's deg~(f∘g) = O(deg~ f · deg~ g).
- Hence n ≤ O(s·deg~^2) ≤ O(s^5). □

Lemma 3. If c_M ≠ 0 and |M| = d, then for every x some sensitive block at x lies inside M.
Proof. Fix the coordinates outside M to their values in x. In the restricted polynomial, the coefficient of x^M is Σ_{T ⊇ M} c_T·(…) = c_M ≠ 0, because no T ⊋ M has c_T ≠ 0. So the restriction is non-constant on {0,1}^M, and some y differing from x only inside M has f(y) ≠ f(x). □

Theorem 3. deg(f)·FC(f,x) ≥ n for every x. Hence d·C(f,x) ≥ n and n ≤ s·d^3 (elementary), and with Kulkarni–Tal d^3 = Ω(n), so deg(f) = Ω(n^{1/3}). In particular s = Ω(n^{1/3}) whenever deg(f) ≤ s(f).
Proof.
- Let v be any fractional certificate at x. By Lemma 3, v(σM) ≥ 1 for every σ ∈ Γ, because σM is again a maximum monomial by Fact 0.
- Averaging over σ: |v|·d/n = E_σ v(σM) ≥ 1, so |v| ≥ n/d.
- Elementary consequence: C(f,x) ≤ s·bs(f,x) (Nisan) ≤ s·d^2, which gives n ≤ s d^3.
- With Kulkarni–Tal: FC ≤ O(deg~^2) ≤ O(d^2), which gives n ≤ O(d^3). □

Lemma 4 (packing ⇒ sensitivity; holds for any f). Let (B_1,π_1),…,(B_m,π_m) be 1-certificates with pairwise disjoint supports. Then s_0(f) ≥ m.
Proof.
- Let y be a 0-input minimising Φ(y) = Σ_i #{j ∈ B_i : y_j ≠ π_i(j)}.
- Each term is ≥ 1, otherwise y satisfies π_i and f(y) = 1.
- Flipping any disagreeing bit lowers Φ by exactly 1, because the supports are disjoint. By minimality the result is a 1-input.
- So all Φ(y) ≥ m disagreeing bits are sensitive at y. □
 Corollary (transitive). Packing Γ-images of a minimum 1-certificate (size b) as in Theorem 1 gives s_0 ≥ n/b^2. Likewise s_1 ≥ n/a^2 for a minimum 0-certificate of size a. Hence s(f) ≥ n/C_min(f)^2, and s = Ω(n^{1/3}) whenever C_min = O(s). This covers Chakraborty's minterm-transitive case, where C_min ≤ s_1.

All steps were audited. The only results used without proof are Huang's deg ≤ s^2, Markov's inequality, Nisan's C ≤ s·bs, and, for the Ω(n^{1/5}) and Ω(n^{1/3}) degree statements only, Kulkarni–Tal's fbs = O(deg~^2).

COMPUTATION (Python scripts in this folder):
- cmin_vs_s.py, minbs_vs_s.py, cmin_vs_deg4.py, decode4.py. These are exhaustive over all 2^16 functions on 4 variables. The function g = x0x1 + x2 + x3 − x0x2 − x1x3 − x2x3 has s = 2, deg = 2, block sensitivity 3 at every input, and C_min = 3. C_min is supermultiplicative under composition: in an (f∘h)-certificate, the blocks where it certifies the inner value form an f-certificate. Since s is submultiplicative, iterates of g give C_min ≥ s^{log2 3}. So Lemma 4 alone cannot prove n^{1/3}; it needs a C_min-vs-s bound that is false in general.
- cyclic_check.py (output in cyclic_check.out). On random cyclic functions with n = 4..12 and on window-pattern functions with n ≤ 16, it checks m_0 ≤ s, the packing ≥ n/m_0^2, packing ≤ deg^2, n ≤ s^2 deg^2, deg·C(f,x) ≥ n, and Lemma 4 for rotations of a minimum certificate. All checks pass.
- lp_check.py (exact rational simplex, output in lp_check.out). For n ≤ 8 it confirms fbs(f,0^n) = n/m_0 exactly and deg·fbs(f,x) ≥ n at every input x. All checks pass.
- search_cmin.py is a local search on 5 variables; it was inconclusive.

STILL MISSING: The exponent 1/3. The route here gives n^{1/(1+β)}, where fbs(f,0^n) ≤ s^β for transitive f; Huang plus Kulkarni–Tal give β ≤ 4. A transitive f with s = o(n^{1/3}) must have fbs(f,0^n) ≥ n/s = ω(s^2), so the conjecture for f follows once fbs(f,0^n) = O(s^2). The coordinator relayed, unverified, that M. Kang builds transitive f with bs(f,0) ≥ s^α for some α > 2. If that holds, β > 2 and this route alone caps below 1/3. Closing the gap needs either a better fbs-versus-s bound at Γ-fixed points (for example using that the minimal blocks there have size ≈ s), deg(f) = Ω(√n) for transitive f (which would give n^{1/4} via Huang), or a counterexample in which large, fully sensitive minimal blocks at 0^n coexist with fbs(f,0^n) ≫ s^2.
