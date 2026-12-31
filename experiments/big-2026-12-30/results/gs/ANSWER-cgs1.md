VERDICT: unsure
RESULT: No explicit gamma0 > 1/2 found. Exact searches (G-invariant MILPs for PSL(2,q), PGL(2,11), AGL(3,2), M12, wreath
products; block-symmetric MILPs; cyclic groups) gave nothing with Sigma > sqrt(deg). The best was log Sigma/log deg < 0.44,
e.g. PSL(2,13)-invariant, n=14, deg 9, Sigma=21/8. Proved instead:
(A) a partition of {-1,1}^n into cells of degree <= n-1 keeps at most n-1 of Var(S) = n.
(T) an explicit, exactly verified degree-doubling "cyclic tournament" rule on 3 sparse ternary letters. It keeps
3p(1-p) > 2p = d*Var when p < 1/3, it is self-similar (a sparse letter maps to a sparse letter), and its transfer
criterion is a two-sided reduction: explicit gamma0 > 1/2 by this route holds iff explicit "sparse heavy cells" with
a^2 p^{log_3 2 + o(1)} >= D^{1+eps} exist.
KEY IDEA: In the observation framework, amplification needs a rule on r letters whose cells have Efron-Stein degree d
and that keeps more than d times the letter variance. For uniform bits this never happens for r <= 5 (exhaustive) or
when r = d+1 (Lemma A, a mod-4 pairing argument). It does happen for sparse ternary letters, through the cyclic
tournament partition {X_i = s, X_{i+1} = 0}. That rule maps a sparse letter (a, p, D) to (a, 3p(1-p), 2D), and the
Boolean readout gives Sigma = a*p_K at degree <= 2^K D. So an explicit gamma0 > 1/2 by this route is equivalent to an
explicit sparse heavy cell. No candidate tested meets the condition: subcubes, thresholds, and ANDs of dense gadgets all
fail it. The amplification is real but has to be paid for at entry.

PROOF:
Notation. S = x_1+...+x_n on uniform {-1,1}^n. A "cell" is an event, identified with its 0/1 indicator. For a partition
F into cells, the retained variance is R(F) = E[(E[S|F])^2] = n - E[Var(S|F)]. For Boolean f, Sigma(f) = sum_i f^(i) =
E[fS] <= sqrt(R({f=1},{f=-1})) by Cauchy-Schwarz.

Lemma A (one spare coordinate). If every cell of F has degree <= n-1, then R(F) <= n-1. Equality holds, e.g., for
F = {{x, x xor e_n}}.
Proof. deg(1_C) <= n-1 iff the top Fourier coefficient of 1_C vanishes, iff C has equally many points with
prod x_i = +1 ("even": an even number of -1's) and with prod x_i = -1 ("odd"). An even point with k minus-signs has
S = n-2k with k even, so S = n (mod 4). An odd point has S = n-2 (mod 4). Pair the even and odd points of C
bijectively. Two paired values u, w differ by 2 (mod 4), so |u-w| >= 2, and for any m, (u-m)^2+(w-m)^2 >=
(u-w)^2/2 >= 2. Summing over the pairs, sum_{x in C}(S(x)-m_C)^2 >= |C|. Summing over the cells gives
E[Var(S|F)] >= 1, so R(F) <= n-1. QED.
(Remark: as a bound on Sigma this gives only sqrt(n-1), weaker than the majority bound. Its content is structural:
an observation of degree r-1 on r bit-letters cannot amplify. Exhaustive search shows the same for all d when r <= 5.
The pairing idea does not extend to degree n-k with k >= 4; see vmin.py below.)

Lemma B (heavy cells cost degree). If c is a 0/1 function of degree <= D with mean q > 0, then
E[S | c=1] <= 2D(1-q).
Proof. Let D_i c = (c(x^{i->1}) - c(x^{i->-1}))/2, with values in {0, +-1/2}. Then c^(i) = E[D_i c], so
|c^(i)| <= (1/2)P(D_i c != 0) = 2E[(D_i c)^2] = 2 sum_{S contains i} c^(S)^2. Summing over i gives
sum_i c^(i) <= 2 sum_S |S| c^(S)^2 <= 2D Var(c) = 2D q(1-q). Divide by q. QED.

Proposition T (cyclic tournament). Call (a, p, D) a sparse letter on a block of Boolean variables if the block has a
partition C_+, C_-, C_0 with indicators of degree <= D, P(C_+) = P(C_-) = p/2, E[S_block | C_+-] = +-a, and
E[S_block | C_0] = 0. The letter is T = +-a on C_+-, 0 on C_0.
(i) Take three independent copies T^(1), T^(2), T^(3) on disjoint blocks. Define cells E_{i,s} = {T^(i) = s*a,
T^(i+1) = 0} for i in Z_3 and s = +-1, and L = {all T^(j) = 0} union {all T^(j) != 0}. These 7 cells partition the
space. Each E_{i,s} is a product of two letter-cell indicators on disjoint variables, so it has degree <= 2D.
1_L = 1 - sum 1_{E_{i,s}} has degree <= 2D. As functions of the letters, all 7 cells have Efron-Stein degree <= 2.
(ii) E[S_total | E_{i,s}] = s*a, because T^(i+2) is independent with mean 0 and, by the tower property, the conditional
mean of S_total on a cell coarser than the product of letter partitions equals that of T^(1)+T^(2)+T^(3).
E[S_total | L] = 0 by global sign symmetry. So the new score is a sparse letter with parameters (a, 3p(1-p), 2D).
(iii) Retained variance is 3p(1-p)a^2. With d = 2 and letter variance a^2 p, d*Var is 2pa^2, so the ratio is
(3/2)(1-p) > 1 for p < 1/3. As p -> 0 it tends to r/d = 3/2.
(iv) Iterate K times, starting from (a, p_0, D) with p_{k+1} = 3p_k(1-p_k). Read out with f = +1 on
{T_K = +a} union {T_K = 0} and f = -1 on {T_K = -a}. This gives an explicit Boolean f with deg f <= 2^K D and
Sigma(f) = a p_K: f is measurable with respect to the level-K partition, so E[fS] = E[f T_K] = a p_K/2 + a p_K/2.
QED.

Corollary T' (exact criterion for this route).
(a) Upper bound. p_K <= min(3/4, 3^K p_0), so
Sigma^2/(2^K D) <= min( (3/4)(a^2 p_0/D)(3/2)^K , (9/16)(a^2/D) 2^{-K} ) <= C (a^2/D) p_0^{log_3 2}.
So with the degree bound 2^K D, the route beats sqrt(deg) by a power only if a^2 p_0^{log_3 2} >= D^{1+eps}.
(b) Converse. Fix beta > log_3 2. Choose eta > 0 with beta_eta := log 2/log(3(1-eta)) <= beta. Let K be the first k
with p_k > eta. For k < K we have p_{k+1} >= 3(1-eta)p_k, so 2^K <= 2(eta/p_0)^{beta_eta}. Also Sigma = a p_K > a*eta.
Hence Sigma^2/deg f >= (eta^{2-beta}/2) a^2 p_0^{beta}/D. Suppose an explicit family of sparse letters has
a^2 p_0^{beta} >= D^{1+eps} and p_0 >= D^{-O(1)}. Then deg f <= D^{O(1)} and Sigma >= (deg f)^{1/2+delta'} for some
explicit delta' > 0. Balancing costs +1 degree (frontier fact (ii)), and composition then gives an explicit
gamma0 > 1/2.
(c) Known gadgets fail (a) by Lemma B and direct calculation. Lemma B gives a <= 2D, so (a) forces
D >~ p_0^{-log_3 2}. Subcube letters (a = D, p_0 = 2^{1-D}) give a^2 p_0^{log_3 2} = D^2 2^{-0.631(D-1)}, which
is exponentially small. Threshold letters (a ~ sqrt(2D ln(1/p_0)), deg D = block size) give
2 ln(1/p_0) p_0^{log_3 2} D = O(D), never D^{1+eps}. ANDing k independent copies of a
dense gadget (q = 1/2, a = D^{1/2+delta}) gives (ka, 2^{-k}, kD). Then the required inequality reads
k 2^{-0.631k} D^{2 delta} >= D^{eps}, and max_k k 2^{-0.631k} < 1. So bounded k changes only constants, p_0 never
becomes polynomially small, and there is no gain in the exponent over the dense gadget.
GAP: There is no proof that every sparse gadget fails (a). The natural "entry cost" bound a^2 p/D <~ p log(1/p) is
itself a sparse form of the sqrt(deg) conjecture, which is false in the dense case, so it is only a heuristic barrier.

COMPUTATION (all scripts in this folder, run with C:\Python312\python.exe; fixed seeds where random):
- verify_tournament.py: exact check of Proposition T. The 7 cells form a partition, and the cube criterion gives every
  cell ES degree <= 2. Retained variance equals 3p(1-p) exactly for p = 1/2, 1/3, 1/10, 1/100 (ratios to d*Var: 0.75,
  1, 1.35, 1.485). Boolean instances with m = 2, 3, 4 bits per block (subcube letters) give exact Sigma = 3/2, 27/16,
  21/16 at deg 4, 5, 8, matching a*3p(1-p). None beats sqrt(deg), as (c) predicts.
- ginv.py, groups.py, run_ginv.py -> ginv_results.txt: G-invariant MILP (orbit Fourier matrix, degree constraints,
  exact Fraction re-verification of the optimum found) for PSL(2,7), AGL(3,2), PSL(2,11), PGL(2,11), M12, PSL(2,13),
  and the wreath products S2wrS4, S2wrS6, S3wrS4. Nothing has Sigma > sqrt(deg). Example: PSL(2,11) deg 8,
  Sigma = 39/16. Optimality is as certified by HiGHS in floating point. test_k.py recovers Kushilevitz (PSL(2,5),
  deg 3, Sigma 3/2; deg 5, Sigma 15/8).
- blocksym.py -> blocksym_results.txt: block-symmetric MILP with exact Krawtchouk degree constraints. Nothing above
  3/2 at degree <= 4. run_cyc.py: cyclic C8/C10 likewise.
- bitpart.py: exhaustive search over partitions of {-1,1}^r into degree-<=d cells. Max retained = d for
  (r,d) = (3,2), (4,2), (5,2), (4,3), (5,3); with Lemma A (d = r-1) and the trivial cases this covers all r <= 5.
  cg_bitsr.py: column-generation LP for r = 6, 7 (d = 2..5) also reaches only d. Its pricing is heuristic (lambda
  grid), so these values are not certified upper bounds.
- tern.py, cg_tern.py, multilevel.py: other letter types. Ternary letters (r=3, d=2) give ratio max(1, 1.5(1-p)),
  achieved by the tournament. Symmetric stationary ternary rules give at best lambda^2/d = 0.94. Multilevel {+-1,+-a}
  letters give 0.78. es3*.py: ES-degree-2 0/1 functions on [3]^3 (15913 nonzero, 207 minimal).
- lab_ilp.py, lab_tail.py, colgen.py, cg_test.py, cg_show.py, cg_bits.py: binned-Gaussian letters. Equiprobable
  bins give exactly d*Var. Tail-heavy 4-bin letters gain only 1-1.5% (r=3, d=2: 1.0155). The gain comes from bulk
  discreteness, with cells made of lines plus antipodal box pairs.
- rg.py, rg2.py: renormalisation attempts. The small gains disappear after re-merging (0.91-0.98 per step), so they
  do not sustain themselves.
- finelines.py, finelines_r.py, mixed.py: fine-precision Gaussian letters (pinned letters exact, others at class
  level) give gain exactly 1.000000 for r = 3, 4, 5 with d = r-1, and for r = 4 with d = 2.
- vmin.py: moment-matching lower bound for Var(S | cell) when deg <= n-k. It is 3 at k = 3, but only about 3.05-3.70
  for k = 4..16, so Lemma A's argument does not extend.
- es3.py and check_var.py were stopped early (too slow) and are not relied on.

STILL MISSING: an explicit gamma0 > 1/2. By Corollary T'(b) it would be enough to give explicit sparse heavy cells: a
degree-D partition C_+, C_-, C_0 of a block, with mass p each side and conditional means +-a, satisfying
a^2 p^{beta} >= D^{1+eps} for some beta > log_3 2 and p >= D^{-O(1)}. Equivalently, a sparse, polynomially strong
violation of the sqrt(deg) bound. Alternatively, an amplifying rule on bit or near-Gaussian letters with r >= 6
letters (none exists for r <= 5). The heuristic entry-cost barrier for sparse routes is not proven.
