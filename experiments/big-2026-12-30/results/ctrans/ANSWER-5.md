# ctrans-5: is fbs(f,0^n) <= s^{4-delta} for transitive f?

## VERDICT
**failed** on the main goal: fbs(f,0^n) <= s^{4-δ} is not proved, either for transitive f or for all f.
Partial results: the identity is verified, three no-go results, an amplified counterexample to one natural route, a
new tight conjecture that would give n^{1/3}, and three small structural lemmas. Everything is tested.

## RESULT
1. **The identity is correct.** For transitive f with f(0^n) = 0: fbs(f,0^n) = FC(f,0^n) = n/m0, where m0 is the
   smallest weight of a 1-input. Since m0 <= s1, fbs(f,0^n) <= s^{4-δ} implies n <= s^{5-δ}. So the reduction is
   valid. But it is a pure **reformulation**: "fbs(f,0^n) <= s^{4-δ}" is literally "n <= m0·s^{4-δ}". It is not an
   easier statement.
2. **"All f" version.** fbs = O(s^4) is already known (Kulkarni–Tal fbs = O(deg~^2), with deg~ <= deg <= s^2 by
   Huang). fbs <= s^{4-δ} for all f would imply bs <= s^{4-δ}. As far as I know that is open since Huang (2019);
   no literature check was possible. What is missing is an argument that Huang-tightness (deg ≈ s^2) and
   Kulkarni–Tal-tightness (fbs ≈ deg~^2) cannot hold together.
3. **The three suggested lines collapse at 0^n.**
   - (a) Reviver cover: ρ is constant on the orbit of T, so group averaging is vacuous. R' has
     ρ(T) = (k-2) + k(k-1)/2 = Θ(s^2), so even the best possible bound ρ = O(s^2) gives only n^{1/4}. Beating
     n^{1/5} needs ρ <= s^{3-δ}, which is the same as FC(f,1_T) <= s^{3-δ}.
   - (b) A Γ-invariant LP dual is a constant vector. Its optimum is exactly n/m0, i.e. the identity again.
   - (c) Equivariant Huang: the Z_p barrier. For prime n only cyclic symmetry is guaranteed, and the signing
     argument gives nothing beyond Huang.
4. **What a counterexample needs, at every input.** For transitive f and every x:
   - n <= deg·FC(f,x) (monomial averaging);
   - FC(f,x) <= s_{1-f(x)}·bs(f,x) (Nisan, pointwise).

   So **bs(f,x) >= n/s^3 at every x**. A transitive f with n >= s^{5-δ} would need bs(f,x) >= s^{2-δ} and
   FC(f,x) >= s^{3-δ} at **every** input, together with deg >= s^{2-δ}. The best known every-input bs-vs-s
   separation is s^{log2 3} ≈ s^{1.585} (iterates of a 4-variable g, which is not transitive).
5. **New counterexample: FC_min <= s is FALSE for transitive f.**
   - A Z7-invariant f has s = 3, deg = 4, FC_min = 7/2.
   - A Z10-invariant f has s = 4, deg = 10, FC_min = 5.
   - I prove FC_min and bs_min are supermultiplicative under composition. Wreath composition keeps transitivity.
     So there is a transitive family with **FC_min >= s^{log 5/log 4} = s^{1.16}**.
   - Hence the shortcut "n <= deg·FC_min <= s^2·O(s)" is dead.
6. **New conjecture DF:** deg(f)·FC_min(f) <= s(f)^3 for every Boolean f.
   - For transitive f it implies **n <= s^3**, the full conjecture, with constant 1.
   - It is tight for AND_k∘OR_k (FC ≡ k, deg = k^2, s = k).
   - It is closed under composition in the strong sense: a single violation would give a power violation.
   - It holds on 1522 enumerated transitive functions (equality only at a 4-variable Z4 function) and on every
     function with s <= 2.
   - A transitive version of DF is exactly what the monomial-averaging route needs.
7. **New target Q1:** bs_min(f) <= s(f)^{1+γ} for transitive f gives n <= s^{4+γ}. bs_min <= s held on all 1774
   tested transitive/invariant functions. It fails for non-transitive f (g^{∘k} has bs_min = s^{1.585}), so
   transitivity must be used in an essential way.
8. **Lemmas, proved and tested.**
   - Pair-block lemma: #minimal 2-blocks <= s_v(s_{1-v}-1)/2 at saturated inputs. Tight.
   - Defect lemma: n <= m0(s0 + min_X |D(X)|).
   - Regime m0 = s1: D(X) consists only of "crowded" points, and μ = 3 configurations are sunflowers with kernel
     >= m0 - s0/3.

## KEY IDEA
At 0^n every quantity in play (minimal 1-sets, the dual LP, the reviver covers) is constant on Γ-orbits. So any
symmetrisation at 0^n just returns the identity n = m0·fbs(f,0^n). Progress has to come from inputs other than
0^n.

The useful tool is monomial averaging, n <= deg·FC(f,x). It holds at **every** x, so a counterexample must be hard
(bs >= n/s^3) at all inputs simultaneously.

That turns the problem into an input-uniform inequality. The weak version, FC_min = O(s), is refuted by a computed
Z7 example and its compositions. The strong version, **deg·FC_min <= s^3 (DF)**, survives every test. It is tight for
AND∘OR, Chakraborty-type patterns and a Z4 function, and it would give n^{1/3}.

## PROOF
**P1 (identity).** Let f be Γ-invariant with Γ transitive, and f(0^n) = 0 (otherwise negate f; s and fbs do not
change). Let T be a 1-set of minimum size m0.
- The sensitive blocks at 0^n are the 1-sets W (f(1_W) = 1), so every block has size >= m0. Hence the uniform
  weight 1/m0 is a fractional certificate, and FC(f,0^n) <= n/m0.
- Let O be the Γ-orbit of T. By transitivity, each coordinate lies in exactly |O|·m0/n members of O. Putting weight
  n/(|O|·m0) on each member is a packing with load 1 everywhere and value n/m0.
- LP duality gives fbs = FC = n/m0.
- m0 <= s1: every i ∈ T is sensitive at 1_T, because T - i has f = 0 by minimality.
- So fbs(f,0^n) <= s^{4-δ} implies n <= m0·s^{4-δ} <= s^{5-δ}. Conversely, n <= m0·s^{4-δ} is the same statement.
  It is an equivalence, not a reduction.

**P2 (all-f status).**
- fbs <= O(deg~^2) (Kulkarni–Tal) together with deg~ <= deg <= s^2 (Huang) gives fbs = O(s^4).
- Elementary chain: fbs <= C <= s·bs <= s·deg^2 <= s^5.
- bs <= fbs, so fbs <= s^{4-δ} for all f would give bs <= s^{4-δ}, beyond the Huang + Tal bound bs <= s^4 (no
  literature check).
- Consequence for transitive f: n = m0·fbs(f,0^n) = O(m0·s^4). Hence a transitive f with n >= s^{5-δ} has
  m0 >= s^{1-δ}/O(1), and the same for m1. Also KT and Huang must both be tight at 0^n.

**P3 (monomial averaging, every x).** Let S be a monomial of maximum degree, so |S| = deg. For g ∈ Γ, fix all
coordinates outside gS to their values in x.
- The restricted polynomial keeps the top monomial gS with nonzero coefficient. No larger monomial can contribute,
  because gS already has maximum degree.
- So the restriction is non-constant, and some sensitive block B at x satisfies B ⊆ gS.
- Any fractional certificate w at x therefore has w(gS) >= 1.
- Average over Γ: Σ_g w(gS) = |w|·|Γ|·deg/n >= |Γ|, so **FC(f,x) >= n/deg**.

Nisan pointwise: take a maximal disjoint family of minimal blocks at x. Their union is a certificate, and every
minimal block B has |B| <= s(f, x^B) <= s_{1-f(x)}. So FC <= C <= s_{1-f(x)}·bs(f,x).

Combined: **bs(f,x) >= n/(deg·s_{1-f(x)}) >= n/s^3 at every x.**

**P4 (no-go, details).**
- (a) Generalised revival over any minimal 1-set B gives n < 2|B|(2s0+1)(s1 + ρ(B)). P3 at 1_B gives
  n <= deg·(|B| + ρ(B)), because FC(f,1_B) = |B| + ρ(B). In the regime a counterexample must be in
  (m0 >= s^{1-δ}, deg >= s^{2-δ}, by P2/P3), both bounds are s^2·(s + ρ) up to s^{O(δ)}, so revival adds nothing
  there. It is stronger only when m0 is small, and those cases are already harmless. R' has ρ = (k-2) + k(k-1)/2 with s = 2k (computed for k = 4, 6). So
  ρ = O(s^2) is the best possible, and with it the line gives n^{1/4} at most. With only the general bound
  ρ <= fbs(g_T) = O(s^4), it gives n ≲ s^6.
- (b) Γ-invariant feasible duals are the vectors c·1 with c >= 1/m0. The optimum is n/m0.
- (c) For prime n, Γ ⊇ Z_n is all that can be used. The Z_p-equivariant signing gives Huang's bound and nothing more.
- (d) Bounds on FC_min in terms of deg alone cannot work. g^{∘k} has FC_min = deg^{log2 3}, so FC_min <= deg^{3/2}
  is false, and such a bound gives at best about n^{1/5.17}.

**P5 (supermultiplicativity).** Let h = f∘g, with w the vector of inner outputs at x.
- Take an optimal packing y of minimal blocks of f at w. For each i, take an optimal packing z^i of g at x^(i),
  with value Z_i. Let Zmin = min_i Z_i.
- Give the block ∪_{i∈B} C_i weight y_B · Π_{i∈B} (z^i_{C_i}/Z_i) · Zmin.
- Each such union is a sensitive block of h: it flips w exactly on B.
- The load on coordinate (i,j) is <= Σ_{B∋i} y_B · Zmin/Z_i <= 1.
- The total value is fbs(f,w)·Zmin. So **FC_min(f∘g) >= FC_min(f)·FC_min(g)**.
- The same argument with integral packings (use the j-th disjoint g-block in every i ∈ B) gives
  bs_min(f∘g) >= bs_min(f)·bs_min(g).
- Also deg(f∘g) = deg(f)·deg(g) and s(f∘g) <= s(f)·s(g). If f and g are transitive, f∘g is transitive under the
  wreath product.
- Hence f^{∘k} for the Z10 example is transitive with FC_min >= 5^k and s <= 4^k. Likewise, any violation of DF
  would amplify to deg·FC_min >= s^{3+ε}.

**P6 (DF implies the conjecture).** For transitive f, P3 at an x minimising FC gives n <= deg·FC_min. DF then gives
n <= s^3. Tightness for AND_k∘OR_k: FC(f,x) = k at every x (k disjoint blocks or transversals give the packing;
one coordinate per block, or a whole block, gives the cover). Also deg = k^2 and s = k, so equality holds.

**P7 (pair-block lemma).** f arbitrary, input z, v = f(z), S = Sens(z).
- For an insensitive y, let z' = z ⊕ e_y. Then f(z') = v. Every partner t of a minimal 2-block {y,t} is sensitive at
  z', and so is every t ∈ S with f(z' ⊕ e_t) ≠ v. Hence deg2(y) <= s_v - |S| + a(y), where
  a(y) = #{t ∈ S : f(z ⊕ e_y ⊕ e_t) = v}.
- For t ∈ S, a y counted in a(y) is sensitive at z ⊕ e_t and differs from t. So Σ_y a(y) <= |S|(s_{1-v} - 1).
- Summing: #minimal 2-blocks <= [(n - |S|)(s_v - |S|) + |S|(s_{1-v} - 1)]/2, which is s_v(s_{1-v} - 1)/2 when
  |S| = s_v.

**P8 (defect lemma).** Let f(0) = 0, let X be a maximal hereditary-0 set, Z = [n]∖X, and
D(X) = {y ∈ Z : f(X+y) = 0}.
- Z is a 0-certificate for 0^n, so n/m0 = FC(f,0^n) <= C(f,0^n) <= |Z|.
- Every y ∈ Z∖D(X) is sensitive at the 0-input 1_X, so |Z| <= s0 + |D(X)|. Hence **n <= m0(s0 + min_X |D(X)|)**.
- For y ∈ D(X), maximality of X gives a minimal E_y ⊆ X with f(X+y-E_y) = 1. At that 1-input, E_y and y are all
  sensitive, so 1 <= |E_y| <= s1 - 1.

**P9 (regime m0 = s1).** Let H be the family of minimum 1-sets, and μ(W) the number of members of H inside W.
- H-free sets have f = 0: a down-minimal 1-subset has size <= s1 = m0, so it would be a member of H.
- If μ(W) = 1, or μ(W - p) = 1 for some p, then f(W) = 1. Reason: at a set containing exactly one member T, all
  m0 = s1 points of T are sensitive, so sensitivity is saturated and adding any point keeps f = 1.
- So y ∈ D(X) forces μ(X+y) >= 3, and no point of X+y lies in exactly μ-1 members.
- Points lying in exactly μ-2 members are sensitive at X+y.
- μ = 3: no point lies in exactly 2 members, so the three members form a sunflower. Its private parts are sensitive,
  so 3(m0 - |K|) <= s0, i.e. the kernel has |K| >= m0 - s0/3.
- At 1_T there are no singleton killers (saturation), and pair killers number <= s1(s0 - 1)/2 (by P7).
- Corollary: if some maximal H-free X has <= s^β crowded points, then n <= m0(s0 + s^β).

## COMPUTATION
All files are in this folder. Library: blib5.py. Enumerator: enum_lowsens.py (orbit DFS, same propagation as
sens_dfs.py).

| Run | What it checked | Result |
|---|---|---|
| c1_identity | Identity, FC(1_T) = m0 + ρ, and the revival inequality on 313 random invariant f (Z4–Z10, D6, D8, D9, Z2xZ4, Z3xZ3, Z2xZ5) | 0 violations |
| c2_pairs | Pair-block lemma on 1,211,688 inputs (exhaustive n <= 4, random n = 5..9, transitive Z8–Z10) | 0 violations; 817 equality cases |
| c3_rprime | R' at k = 4 by brute force (n = 16): ρ = 8 = formula, fbs(0) = 8 = n/m0. At k = 6: ρ = 19 with s = 12 | matches formula |
| c4_lowsens | 2461 enumerated low-sensitivity transitive f (s <= 3 complete for Z6, Z7, Z8, Z9, Z3xZ3; s = 4 capped samples for Z6–Z12, Z2xZ4): identity; n <= deg·FC(x) at every orbit representative; n <= deg·s·bs(x); defect lemma; Lemma L, crowdedness and kernel (231 functions with m0 = s1); pair killers | 0 violations; max n/(deg·FC) = 2/3; max n/(deg·s·bs) = 1/3 |
| c5_general | The 4-variable g; g∘g (16 variables, 300 sampled inputs); W on all 65,804 nonconstant f with n <= 4 | g: s = deg = 2, bs ≡ FC ≡ 3. g∘g: s = deg = 4, FC_min = bs_min = 9, wfbs = 16 = s·deg (W tight). W: 0 violations |
| c6_W | W: wfbs(f,x) <= s·deg on all f with s <= 2 (these are 4-juntas), plus 612 transitive f | 0 violations |
| c7_pattern | Chakraborty-type cyclic pattern functions, n <= 20 | max n/(s·deg) = 0.3125 |
| c8_fcmin | FC_min/s and bs_min/s on 1774 invariant f | max FC_min/s = 7/6 (six Z7 functions); max bs_min/s = 1 |
| c9_z7 | The Z7 example: invariance; s0 = s1 = 3; deg = 4; m0 = 2; FC_min = 7/2 at 0^7 and 1^7 (both LP forms); FC_max = 4. Also f∘XOR2 (14 variables, transitive) | s = 6, sampled FC_min = 7 = 2·3.5 (as predicted) |
| c10_fcmin_search | Z10 example | s = 4, FC_min = 5 (deg 10, from c11) |
| c11_route | max deg·FC_min/s^3 over 1522 transitive f | exactly 1 (Z4, n = 4, s = 2, deg = 4, FC_min = 2); never exceeded |
| c12_DF | DF on all f with s <= 2 (4-juntas; n = 4..7, complete) | 0 violations; equality only for 48 four-variable functions |

## STILL MISSING
- The main goal: a proof of fbs(f,0^n) <= s^{4-δ}, equivalently n <= m0·s^{4-δ}. Nothing here reaches it.
- **DF** (deg·FC_min <= s^3, or for transitive f only): no proof. It is the exact strength the monomial-averaging
  route needs. Even deg·FC_min <= s^{5-δ} would beat n^{1/5}.
- **Q1** (bs_min <= s^{2-δ} for transitive f): no proof. The data say bs_min <= s. It must use transitivity, because
  of g^{∘k}.
- **W** (wfbs <= s·deg): at 0^n for transitive f this is n <= s·deg. No proof; tested only on small cases.
- Defect route: no bound yet on the number of crowded points of a maximal H-free set.
- Tests of DF and W for s >= 3 cover only transitive functions with n <= 10.
- Literature status of bs <= s^{4-δ} and of the Kulkarni–Tal bound is from memory (no web access).
- The claim that M. Kang builds transitive f with bs(f,0) >= s^α for some α > 2 was not verified.
