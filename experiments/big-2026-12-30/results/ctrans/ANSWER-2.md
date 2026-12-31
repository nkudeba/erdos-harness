VERDICT: partial

RESULT:
No exponent above 1/5 for all transitive f. What is proved (all new to us; nothing below is in the brief):

Theorem 1 (equivariant Huang). Let f:{0,1}^n->{0,1} and let sigma be a permutation of [n] with f(sigma x)=f(x).
Let f_sigma:{0,1}^c->{0,1} be f restricted to inputs that are constant on each of the c cycles of sigma (one variable
per cycle). If deg(f_sigma) = c, then s(f) >= sqrt(n).
(This is Huang's theorem when sigma = id. Its full form says: s(f) < sqrt(n) forces the span of V+ to be isomorphic to
the span of V- as Gamma-modules. Here V+- = {x : (-1)^{f(x)+|x|} = +-1}, inside the exterior-algebra model of Huang's matrix.)

Theorem 2 (weighted form). Let rho be any restriction of f, with free coordinates K, and let tau be any permutation of K
with f|rho∘tau = f|rho. For every monomial prod_{C in M} y_C with nonzero coefficient in the multilinear polynomial
of (f|rho)_tau (M a set of tau-cycles), s(f)^2 >= sum_{C in M} |C|.
In particular s(f)^2 >= wdeg(f_sigma) for every sigma in Aut(f), where wdeg is the largest total cycle length of a
monomial of f_sigma. Hence s(f)^2 >= l_min(sigma)*deg(f_sigma).
 - sigma = id gives deg(f) <= s(f)^2 (Huang).
 - wdeg(f_sigma) can exceed deg(f). It can be up to (longest cycle)*deg(f). Exhaustive search finds D5- and
   D6-invariant f (sigma a reflection) where Theorem 2 certifies a strictly larger s than Huang does.

Corollaries.
 (a) If x, y are sigma-fixed (sigma in Aut f) and f(x) != f(y), then s(f)^2 >= the minimum length of a sigma-cycle on
     which x and y differ.
 (b) If Gamma contains an n-cycle (for example cyclic or dihedral f) and f(0^n) != f(1^n), then s(f) >= sqrt(n), for
     every n. This is tight up to a constant: "contains a cyclic run of about sqrt(n) ones" has s = O(sqrt n).
     For prime-power n it also follows from Rivest–Vuillemin plus Huang (deg f = n). It does not always: for n = 30
     there are cyclic f with f(0) != f(1) and deg f < n, by an orbit count. However, deg f may still be close to n there.
 (c) Abelian transitive Gamma (for example cyclic). Let sigma in Gamma have order l, and suppose f is non-constant on the
     sigma-fixed inputs. Then s(f) >= c*n^{1/6}*l^{1/3}. Proof: f_sigma is invariant under the regular action of
     Gamma/<sigma> on the n/l cycles, so by (iv) of the brief deg f_sigma = Omega((n/l)^{1/3}); now apply Theorem 2.
     For cyclic f: if f is non-constant on d-periodic strings, then s(f) >= c*sqrt(n)*d^{-1/3}.
     So a cyclic f with s(f) = o(n^{1/3}) is constant on all d-periodic strings with d <= c*sqrt(n).
     More generally, any transitive f is constant on Fix(sigma) whenever every cycle of sigma is longer than s(f)^2.
     Theorem 2 is tight for Chakraborty's family already at sigma = id, where deg = Theta(s^2); see (d).

Barriers (the lens's stated aim is impossible as stated).
 (d) "s >= deg^c with c > 1/2 for transitive f" is false. AND_k∘OR_k is transitive (S_k wr S_k) with s = k and
     deg = k^2 = n. Chakraborty's family also has s = Theta(deg^{1/2}): by (iii) of the brief deg >= n/FC = Omega(n^{2/3})
     at a single-occurrence input, and Huang gives deg <= s^2 = O(n^{2/3}). So both extremal known families sit exactly on
     Huang's line, and any improvement must involve n. For example s*deg = Omega(n) would give n^{1/3}, and it is tight
     for Chakraborty.
 (e) For Gamma = Z_p (p prime), Theorems 1-2 with symmetries taken from Gamma give exactly Huang's s^2 >= deg(f) and
     nothing more. A nontrivial rotation preserves only the trivial restrictions, and f(0) != f(1) already forces
     deg = p by Rivest–Vuillemin. Equivalently, the twisted characters of V+ and V- agree on all of Z_p iff deg f < p.
     So the equivariant spectral method cannot beat n^{1/5} for prime cyclic groups. It does not even reach n^{1/5}
     unless deg >= n^{2/5}; new symmetric configurations, which need not exist, would be required.

Remark (not claimed as new). A second-moment / random-chain argument (test_tv.py) gives s(f) >= (2n/m)^{1/m}/33
for transitive f with min-weight m: Omega(sqrt n) for m=2 (tight, Rubinstein's function is transitive) and
Omega(n^{1/3}) for m=3. This appears to follow from Kenyon–Kutin's bound bs_l(f) <= c_l s(f)^l applied to the
>= n/m^2 disjoint images at 0^n, so we do not count it.

KEY IDEA:
Identify R^{{0,1}^n} with the exterior algebra Lambda(R^n), via 1_S <-> e_S. Then Huang's signed adjacency matrix is
L = w∧ + iota_w with w = e_1+...+e_n. L squares to n (Clifford relation). It commutes with the natural action of every
coordinate permutation on Lambda(R^n), which is a signed permutation e_S -> +-e_{sigma S}.
For Gamma = Aut(f), the coordinate spans of V+ and V- are Gamma-submodules. The +-sqrt(n) eigenspaces of L are
isomorphic Gamma-modules (each g maps weight k to weight k, while L changes weight by 1, so tr(gL) = 0).
So if V+ and V- have different multiplicities of some irreducible, an isotypic dimension count forces span(V+) or
span(V-) to meet an eigenspace. That gives an exact eigenvalue sqrt(n) of the induced signed subgraph, and hence a
vertex of sensitivity >= sqrt(n).
The character difference at sigma equals sum over sigma-invariant S of sgn(sigma|_S)(-1)^{f(S)+|S|}, which collapses
to sum_y (-1)^{f_sigma(y)+|y|}, i.e. 2^c times the top Fourier coefficient of f_sigma.
Restrictions then turn "full degree" into "any monomial, weighted by cycle lengths".

PROOF:
Notation. f(S) := f(1_S). Lambda = Lambda(R^n) has orthonormal basis e_S = e_{s1}∧...∧e_{sk} (s1<...<sk), e_emptyset = 1;
identify 1_S <-> e_S. For i not in S: e_i∧e_S = (-1)^{|S ∩ [1,i)|} e_{S+i}; for i in S, iota_{e_i} e_S = (-1)^{|S∩[1,i)|} e_{S-i}.

Lemma 1. L := w∧(.) + iota_w(.) (w = sum e_i) is symmetric, has entries +-1 exactly on hypercube edges and 0
elsewhere, and L^2 = n I.
Proof. The formulas above give the entries. iota_w is the adjoint of w∧, so L is symmetric. (w∧)^2 = 0 and
(iota_w)^2 = 0. The identity iota_w(w∧a) + w∧(iota_w a) = <w,w> a gives L^2 = n I. []

Lemma 2. For a permutation sigma of [n] let rho(sigma) be the algebra automorphism of Lambda with e_i -> e_{sigma(i)}.
Then rho(sigma) e_S = sgn(sigma|S) e_{sigma S}, where sgn is the sign of the permutation that sorts
(sigma(s1),...,sigma(sk)). rho is an orthogonal representation, and rho(sigma) L = L rho(sigma).
If sigma S = S then sgn(sigma|S) = (-1)^{|S| - #cycles of sigma on S}.
Proof. rho(sigma)(w∧a) = (sigma w)∧rho(sigma)a = w∧rho(sigma)a. Since sigma is orthogonal on R^n and fixes w,
rho(sigma) iota_w a = iota_{sigma w} rho(sigma) a = iota_w rho(sigma) a. []

Lemma 3. Let G be a group of permutations and E+- = ker(L -+ sqrt(n)). Then E+- are G-invariant with equal characters.
Proof. The projections P+- = (I +- L/sqrt n)/2 commute with rho(g), and chi_{E+-}(g) = tr(rho(g)P+-) =
tr(rho(g))/2 +- tr(rho(g)L)/(2 sqrt n). A diagonal entry (rho(g)L)_{S,S} = sum_T rho(g)_{S,T} L_{T,S} needs both
S = gT (so |T| = |S|) and |T xor S| = 1. That is impossible, so tr(rho(g)L) = 0. []

Theorem A. Let G <= Aut(f) and V+- = {S : (-1)^{f(S)+|S|} = +-1}. If span(V+) and span(V-) are non-isomorphic
G-modules, then s(f) >= sqrt(n).
Proof. Each rho(g) maps e_S to +-e_{gS}, and g preserves f and |S|, so span(V+-) are G-invariant. As G-modules,
Lambda = span(V+) (+) span(V-) = E+ (+) E-.
Take a complex irreducible pi with a+ = mult_pi(V+) != a- = mult_pi(V-); say a+ > a- (otherwise swap the signs).
By Lemma 3, mult_pi(E+) = (a+ + a-)/2 < a+. So mult_pi(V+) + mult_pi(E+) > mult_pi(Lambda), and the pi-isotypic
parts of span(V+) and E+ meet. Both spaces are defined over R, so there is a real 0 != v in span(V+) ∩ E+.
Then L_{V+} v = (Lv)|_{V+} = sqrt(n) v. Hence sqrt(n) <= spectral radius of L_{V+} <= max_{S in V+} #{T in V+ : |T xor S| = 1}.
If S, T are in V+ and |T xor S| = 1, then |T| = |S| +- 1 forces f(T) != f(S). So that count is the sensitivity of
f at 1_S, and s(f) >= sqrt(n). []

Lemma 4. For g in G with cycles C1..Cc:
chi_{V+}(g) - chi_{V-}(g) = sum_{y in {0,1}^c} (-1)^{f_g(y)+|y|}, where f_g(y) = f(union_{y_j=1} C_j).
This is nonzero iff deg f_g = c.
Proof. chi_{V+-}(g) = sum_{S in V+-, gS=S} sgn(g|S). The fixed S are the unions of cycles. Since
sgn(g|S)(-1)^{|S|} = prod_{C_j subset S} (-1)^{2|C_j|-1} = (-1)^{|y|}, the difference is the stated sum, which is
2^c times the top (+-1-basis) Fourier coefficient of (-1)^{f_g}. []

Theorem 1 = Theorem A + Lemma 4 (G = <sigma>).

Theorem 2. Let g := f|rho and K be as in the statement, so g∘tau = g and the monomial y^M has coefficient c_M != 0 in
g_tau.
Fix the tau-cycles of K that are not in M to constants b (constant on each cycle). The coefficient of y^M in the
result is P(b) = sum_{N ⊇ M} c_N prod_{C in N\M} b_C. This multilinear polynomial in b has constant term c_M != 0,
so P(b) != 0 for some b in {0,1}.
The resulting function g' on K' = union M is tau|_{K'}-invariant, because the fixed part is tau-invariant.
Its collapsed function g'_tau has full degree |M|, so by Theorem 1, s(g') >= sqrt|K'|.
Finally s(f) >= s(g) >= s(g'). []

Weighted version (same proof). For any sigma-invariant weight vector w >= 0 (constant on cycles), replace L by
L_w = w∧ + iota_w, which satisfies L_w^2 = |w|^2 I and commutes with rho(sigma); Lemma 3 holds verbatim.
If deg f_sigma = c, then some input x has sum_{i sensitive at x} w_i >= |w|_2. Lemma 4 does not involve w.

Remarks used below:
 - Each monomial of f_sigma comes from a monomial of f touching each of its cycles. Hence it has <= deg f cycles, and
   wdeg(f_sigma) <= (max cycle length)*deg f.
 - Every monomial of f_sigma has weight >= l_min * (number of its cycles), so wdeg(f_sigma) >= l_min*deg f_sigma.

Corollary (a). Restrict f to K = union of the cycles D on which x and y differ, fixing the rest to the common
(sigma-invariant) values. The collapsed function on D takes different values at the images of x and y, so it is
non-constant and has a nonzero monomial on some nonempty M ⊆ D. Theorem 2 gives s^2 >= sum_{C in M}|C| >= min_{C in D}|C|. []

Corollary (b). Apply (a) with x = 0^n, y = 1^n and sigma the n-cycle (one cycle of length n).
Orbit count for n = 30: the orbits of proper period contribute |O|(-1)^{w(O)} each, and
1 (f(1^n)) + 15 + 10 + 6 - 2 = 30 is achievable, using primitive words of length 15, 10 (even weight), 6 (even weight)
and "01". Cancelling with one full orbit of odd weight gives sum_x (-1)^{|x|} f(x) = 0, i.e. deg f < 30. []

Corollary (c). Gamma is abelian and transitive, hence regular. sigma of order l is semiregular with n/l cycles of length l.
Gamma permutes those cycles transitively and f_sigma is invariant, so f_sigma is a non-constant transitive function on
n/l variables. By (iv) of the brief, deg f_sigma >= c0 (n/l)^{1/3}, so s^2 >= wdeg(f_sigma) = l*deg f_sigma >= c0 n^{1/3} l^{2/3}.
For cyclic Gamma and d-periodic strings, l = n/d. []

Barrier (d). s(AND_k∘OR_k) = k: one 1 per block gives a 1-input sensitive at its k ones; one zero block gives a
0-input sensitive at those k bits; no input does better. deg = deg(AND_k)*deg(OR_k) = k^2, and the function is
invariant under S_k wr S_k. For Chakraborty's f, a 1-input with a single occurrence has a certificate of size O(k),
so (iii) gives deg >= n/O(k) = Omega(n^{2/3}) = Omega(s^2). []

Barrier (e). For p prime, a nontrivial rotation tau maps K to K only if K is empty or [p]. Then the only extra
instance is the full cube with tau a p-cycle, i.e. wdeg = p*[f(0) != f(1)]. Rivest–Vuillemin with the Sylow subgroup
Z_p gives sum_x (-1)^{|x|} f(x) = f(0) + (-1)^p f(1) mod p, so f(0) != f(1) implies deg f = p, and Huang already gives sqrt(p). []

GAP: none in Theorems 1-2 and corollaries (a), (b), (d), (e).
(c) depends on item (iv) of the brief: a previous result, refereed sound, which in turn uses Kulkarni–Tal.

COMPUTATION (Python scripts in this folder; JSON results next to each):
 - test_linalg.py: L symmetric, L^2 = nI and rho(sigma)L = L rho(sigma) for random sigma, n = 2..7. The character
   identity of Lemma 4 holds for every group element on random Z6, D6, Z8, Z9, Z10-invariant f (9,320 checks).
   Whenever the characters differed (1,039 functions), L_{V+} or L_{V-} had an eigenvalue of absolute value exactly sqrt(n).
 - test_thmB.py, test_exhaustive_D7.py, test_exhaustive_more.py: Theorem 2 (s^2 >= max_sigma wdeg(f_sigma)) had
   0 violations. Coverage:
    - exhaustive over all Z_n-invariant f for n <= 7 (Z7: 1,048,574 functions), all D4..D7-invariant f (D7: 262,142)
      and all S2 wr S4-invariant f on 8 points;
    - exhaustive over all S3 wr S3-invariant f on 9 points (1,048,574 functions; test_S3wrS3.py, one sigma per
      conjugacy class, 22 classes);
    - random samples for Z8..Z11, D8, regular Z2^3, Z2xZ4, Z3^2 and Z2^2xZ3 (n = 12).
   The minimum slack s^2 - wdeg was 2 for Z7 and D7, and 0 for S3 wr S3. Equality is attained, e.g. by AND_3∘OR_3:
   s = 3, and a 9-cycle in Z3 wr Z3 gives wdeg = 9. So Theorem 2 is sharp.
 - test_beats_huang.py: 16 D5- and 40 D6-invariant functions where ceil(sqrt(wdeg)) > ceil(sqrt(deg)), i.e.
   Theorem 2 beats Huang. Example: a D5-invariant f with deg 4 and wdeg 5 under a reflection.
 - test_cyclic01.py: every Z6-invariant f with f(0) != f(1) has s >= 3 > sqrt(6) (in fact deg 6). Local search on
   Z8..Z12 found no such f with s < sqrt(n). test_runs.py: the cyclic run functions, n = 8..20, have s^2/n >= 1.33.
 - test_cmin.py, test_minbs.py: explored the route n <= deg*C_min (from (iii)). C_min <= deg and C_min <= s both fail
   already at n = 4 (s = deg = 2, C_min = 3, min_x bs = 3), so that route needs a genuinely new inequality.
 - test_tv.py: exact check of every inequality in the remark's second-moment argument on Rubinstein (n = 16) and on
   cyclic pattern functions with m = 2, 3.

STILL MISSING:
 - An exponent > 1/5 for all transitive f. Theorems 1-2 convert symmetric configurations (sigma-fixed inputs on long
   cycles, with f non-constant) into sensitivity. But a transitive f need not have any: Chakraborty-type and all
   Z_p-invariant functions are constant on every Fix(sigma) with long cycles. So the equivariant method has to be
   combined with an argument for "aperiodic" f. By (d), such an argument must use n, not deg alone.
   Natural targets:
    - s*deg = Omega(n^{3/5+eps}) (gives > 1/5);
    - an input with FC(f,x) <= s^{3-eps} (with (iii) and Huang gives > 1/5);
    - fbs(f,0^n) <= s^{4-eps}.
 - Whether fbs(f,0^n) = O(s^2) for transitive f remains open. A counterexample with constant m would need a
   superquadratic bs_m-vs-s separation at 0^n.
