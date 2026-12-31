VERDICT: false
RESULT: Srinivasan's question has a negative answer: s_3 = 26 < 27, so beta < 3. Per the coordinator, s_3 <= 26
and beta <= 26^{1/3} were already known, so they are not new here. New in this work:
(1) s_3 = spar(IP_6) = 26 EXACTLY. The lower bound s_3 >= 26 is a computer-assisted proof with exact certificates;
the frontier had s_3 >= 18.
(2) s_4 = spar(IP_8) <= 77, by an explicit, exactly verified 77-monomial PTF. Hence
beta <= 77^{1/4} = 2.962257 < 26^{1/3} = 2.962496 (26^{4/3} = 77.025).
(2') NEW (follow-up 3): s_6 = spar(IP_12) <= 675 = 26^2 - 1, by an explicit 675-monomial integer PTF checked exactly
at all 4096 points. Since 675^4 = 207,594,140,625 < 77^6 = 208,422,380,089, this gives
beta <= 675^{1/6} = 2.961765 < 77^{1/4} = 2.962257, the new best upper bound (see section FOLLOW-UP 3).
(3) A strengthened induction, s_n >= 2 s_{n-1} + t_n with t_n roughly sqrt(2 s_{n-1}) (Theorem B). With
s_3 = 26 it gives s_4 >= 59, s_5 >= 129, s_6 >= 275, s_7 >= 575, s_8 >= 1185, s_9 >= 2419, s_10 >= 4909,
s_11 >= 9919, s_12 >= 19980, s_13 >= 40161, s_14 >= 80607. So s_n >= 80607 * 2^{n-14} > 4.91 * 2^n for n >= 14,
against the frontier's 9 * 2^{n-2} = 2.25 * 2^n. By hand, without the computer search, it already gives s_3 >= 23.
(4) Structure. Validity is ASp(2n,2)-invariant (36 times more symmetry than AGO^+ at n = 3), and there is a
human-readable 26-term PTF with coefficients in {±2, ±3, ±4} that lifts to the 77-term one (see the PTF section).
NOT achieved: any base beta > 2. A barrier is included below.

KEY IDEA: Use the "translate" form. A set T of translates of the bent function f = (-1)^{x.y} is valid (comes from
a PTF) iff some c on T has c*f > 0 everywhere. Every symplectic map L sends f to a signed translate of f, so
validity is invariant under ASp(2n,2). Hence the brief's pair lemma, |T_e u T_e'| >= s_{n-1} for the fibres of a
plane, holds for all 336 nondegenerate planes of F_2^6, not only the coordinate pairs. Double counting pairs of
T then forces the average of sum_e |T_e|^2 over planes to be k + (5/21)k(k-1). That is incompatible with
balanced fibres, so it proves s_3 >= 23 by hand. For k = 25 it forces some plane to have one of 13 very
unbalanced fibre profiles. From such a plane, a symmetry-reduced exhaustive search pruned by 25,272 exactly
certified "product cuts" leaves 294 candidates, and each is refuted by an exact Farkas certificate. For upper
bounds, minimal PTFs have a fibre pattern ({p}, A-p, A'-p, A): A is a minimum valid set one level down, and
A' = A - r + t is a valid swap of it. This lifts from n = 2 to n = 3 (26 = 3*9 - 1) and from n = 3 to n = 4
(77 = 3*26 - 1).

PROOF.
Notation. z = (x_1,y_1,...,x_n,y_n) in F_2^{2n}; Q(z) = sum x_i y_i; B(z,w) = Q(z+w)+Q(z)+Q(w) is the symplectic form;
f = (-1)^Q. T is VALID if some c: T -> R has (c*f)(z) := sum_{w in T} c_w f(z+w) > 0 for all z. A CUT is the support of
some y != 0 with y*f >= 0. T is valid iff T meets every cut. Suppose y*f >= 0, y != 0, supp y misses T, and c*f > 0.
Put nu = y*f >= 0. It is nonzero, since f*f = 4^n delta gives nu*f = 4^n y. Then
0 < sum_z nu(z)(c*f)(z) = sum_w c_w (nu*f)(w) = 4^n sum_{w in T} c_w y(w) = 0, a contradiction. Conversely, if T is
invalid, Gordan's alternative gives nu >= 0, nu != 0 with (nu*f)|_T = 0, and then y = nu*f is a cut missing T. Valid
sets are closed under supersets.

Lemma 1 (translate formulation). A monomial set S supports a PTF for IP_{2n} iff sigma(S) is valid, where
sigma(x,y) = (y,x). So s_n is the minimum size of a valid set.
Proof. Q(z + sigma S) = Q(z) + Q(sigma S) + <S,z>, so f(z) chi_S(z) = f(sigma S) f(z + sigma S). Hence p*IP = g*f
with g(sigma S) = c_S f(sigma S). []

Lemma 2 (ASp symmetry). For L in Sp(B) and a in F_2^{2n}: T is valid iff L(T)+a is valid, and C contains a cut
iff L(C)+a does.
Proof. q(u) = Q(Lu)+Q(u) is additive, so q = B(b,.) for some b, and f(Lu) = f(b) f(u+b). So
((c o L^{-1})*f)(z) = f(b) (c*f)(L^{-1}z+b), and +-c o L^{-1} works. C contains a cut iff its complement is
invalid. []
(Checks: all of Sp(4,2) preserves the n = 2 valid family, check_sp2.py; 200 random ASp(6,2) tests, audit3.py.)

Lemma 3 (fibres / product cuts). Let V be a nondegenerate plane and U = V^perp. If T is valid and
T_e = {u in U : u+e in T} for e in V, then T_e u T_e' is valid at level n-1 for every e != e'.
Proof. By Lemma 2 (Sp is transitive on nondegenerate planes) take V = V_0, the last coordinate pair. With
G_e = c_e * f_{n-1}, for each e0: sum_e f_1(e0+e)G_e = sum_e G_e - 2G_{e0+11} > 0. Summing two of these gives
G_e + G_e' > 0. Equivalently, T meets every product cut L(C x P), where C is a cut of U_0 and P is a pair in V_0:
(y_C (x) (delta_a + delta_b)) * f = (y_C*f_{n-1}) (x) (f_1(.+a)+f_1(.+b)) >= 0. []

Lemma 4 (n = 2, exact). F_2^4 has exactly 252 minimal cuts (60 of size 4, 192 of size 6), each with an exact
rational certificate. Every 8-set misses one, so s_2 = 9. "Valid" equals "meets all 252" on all 2^16 subsets
(exact_s2.py, audit1.py). There are 1600 minimal valid sets, all of size 9, in 2 ASp(4,2)-orbits; one orbit
contains both the product support {0,1,2}^2 and the punctured quadric {z != 0 : Q(z) = 0}.

Lemma 5 (counting). In F_2^6 there are 336 nondegenerate planes. Each d != 0 lies in V^perp for 80 of them and in
V for 16 (planes.py). In general the proportions are p_n = (4^n-4)/(4(4^n-1)) and 3/(4^n-1). Hence for |T| = k:
sum over V of sum_{e in V} |T_e|^2 = 336k + 80k(k-1).

Theorem A (by hand): s_3 >= 23. Suppose |T| = 22 and T is valid. Each plane's four fibre sizes have sum 22 and
pairwise sums >= 9, so their sum of squares is at most 130, attained by (3,6,6,7) and (4,5,5,8). But the average
is 22 + 80*22*21/336 = 132. Smaller sizes fail similarly. []

Theorem C: s_3 = 26. Upper bound: the PTFs below. Lower bound: it suffices to exclude |T| = 25.
(i) The average of sum_e |T_e|^2 over planes is 25 + 80*600/336 = 167.86, so some plane has value >= 168. Its
  sorted profile is one of: (1,8,8,8) (2,7,7,9) (2,7,8,8) (3,6,6,10) (3,6,7,9) (3,6,8,8) (3,7,7,8) (4,5,5,11)
  (4,5,6,10) (4,5,7,9) (4,5,8,8) (4,6,6,9) (5,5,5,10).
(ii) Normalize. Map the plane to V_0 = {0,16,32,48}; a BFS in Sp(6,2) reaches all 336 planes from V_0. Order the
  fibres by size using ASp(V_0) = S_4 (identity on U_0). Move T_0 to an ASp(U_0)-orbit representative (order
  11520), then T_1 to a Stab(T_0)-orbit representative.
(iii) Enumerate T_2 and T_3 exhaustively, keeping only configurations that meet all 25,272 product cuts
  (prodcuts.py). Each product cut is a cut by Lemmas 2-4. This is also checked directly in exact integer
  arithmetic: for all 508,032 generating vectors y, y*f has constant sign and the supports are exactly the 25,272
  masks (verify_prodcuts.py).
(iv) This leaves 294 candidates (per profile 48/18/28/10/28/8/8/5/4/51/60/26/0). Each has an exact rational
  nu >= 0, nu != 0 with (nu*f)|_T = 0 (exact_cert.py, certs25.jsonl). The certificates were re-checked by a
  separate pure-integer script (verify_certs.py). So no valid 25-set exists, and s_3 >= 26. []
Search audit:
- Positive controls. The same code with K = 26 returns 9,444 valid sets for profile (1,8,8,9) and 591 for
  (4,5,5,12). All 155 known 26-sets with a (1,8,8,9) plane (310 fibre orders), and all 60 with a (4,5,5,12) plane
  (120 orders), were mapped into the frame exactly as in (ii) and found (audit2.py, audit2b.py).
- The LP only proposes candidates; every rejection carries an exact certificate.
- Running all 13 profiles takes about 7 minutes (search25.py 25 <0..12>).

Theorem B (strengthened induction, all n). Let sigma <= s_{n-1}. If T is valid at level n with |T| = k, then
UB(k,sigma) >= k + p_n k(k-1). Here UB is an upper bound on the sum of squares of 4 nonnegative integers with sum k
and pairwise sums >= sigma. For k = 2 sigma + t with 0 <= t <= sigma, sigma^2 + sigma t + t^2 works (checked
against brute force), which gives t^2 - t >= 2 sigma - k(k-1)/(4^n-1). Proof: Lemma 3 on every plane, plus
Lemma 5. The listed values come from iterating the exact UB of profile_bound2.py from s_3 = 26 (rec26.py). []

THE PTFs (upper bounds, all checked in exact integer arithmetic at every point by verify_ptf.py /
verify_ptf_n.py, which use only the brief's definition of IP).
- 26 monomials for IP_6, structured (ptf26_nice.json), with min p*IP = 1:
  p = 3 + a3(2a1 + 2b1 + 2a2 + 2b2 + 2b1a2 + 2a1b2 + 3b1b2 + 3a1b1a2b2)
        + b3(4a1 + 3b1 + 4a2 + 3b2 + 3a1a2 + 3b1a2 + 3a1b2 + 4b1b2)
        - a3b3(2 + 3a1 + 4b1 + 3a2 + 4b2 + 3a1a2 + 4b1a2 + 4a1b2 + 4b1b2).
  Reading: P = supp (1+a1+b1)(1+a2+b2) has 9 monomials. Over the four (a3,b3)-monomials, the support is
  {1} u b3(P - 1) u a3(P - 1 - a1a2 + a1b1a2b2) u a3b3 P, i.e. 1 + 8 + 8 + 9. The product (1+a3+b3)P uses 9 + 9 + 9.
  In the translate picture: one fibre is a single point p, two fibres are minimum valid sets through p with p
  deleted, and the last is a minimum valid set. This (1,8,8,9) pattern is the commonest maximal-second-moment
  profile among the thousands of minimal 26-sets found.
- The same pattern one level up: s_4 <= 77. In translate form (points z of F_2^8 with fibre index z >> 6), the
  fibres are ({p}, A - p, A' - p, A), where p = 49 and
  A = {0,1,10,11,13,17,19,22,23,25,31,32,33,34,36,37,38,39,41,44,49,50,52,54,61,62} is a valid 26-set at n = 3, and
  A' = A - {61} + {26} is valid too. A 77-monomial PTF with integer coefficients |c| <= 300 and min p*IP = 2 is in
  ptf77_int.json (valid77_a.json, pattern77.py, round_ptf.py). It is inclusion-minimal. Multiplicativity gives
  s_{4t} <= 77^t, so beta <= 77^{1/4}.
- The pattern saves only 1 per level (s_{n+1} <= 3 s_n - 1 when a suitable swap exists), so as a family it does not
  improve the base beyond n = 4. 77^{1/4} is the best ratio it gives.

Barrier (beta > 2). The fractional hitting-set relaxation equals 2^n exactly for every n: by translation invariance
it is 4^n / (minimum cut size), and the minimum cut size is 2^n (products of pairs give 2^n; Bruck gives at least
2^n). So no LP/weighting argument over cuts gives beta > 2; this is proved. Not proved, only observed: the
second-moment method (Theorem B) adds about sqrt(s_{n-1}) per level, so it moves only the constant in front of
2^n. Product cuts are also weak on their own. They are the cuts C x P behind every fibre/pair argument (the
brief's, and Theorem B). Yet they do not even give s_3 = 26: a MILP finds a 25-set meeting all 25,272 of them
(pc_ilp.py). So the final exact LP step in Theorem C is needed. A proof of beta > 2 must use non-product cuts in
an essential, integral way.

FOLLOW-UP 3: BELOW 77^{1/4}. RESULT: s_6 <= 675, so beta <= 675^{1/6} = 2.961765 < 77^{1/4} = 2.962257.
(Arithmetic: 675^4 = 207,594,140,625 < 77^6 = 208,422,380,089. Since s_{a+b} <= s_a s_b, Fekete gives
beta = inf_n s_n^{1/n} <= 675^{1/6}. For comparison, s_5 <= 228 would give only 228^{1/5} = 2.962013. To beat
675^{1/6} now needs s_4 <= 76, s_5 <= 227, or s_6 <= 674.)
- The move ("2x2 block -> transversal"). Take valid sets B (base, level m) and A (inner, level k). Pick e1, e2 in B
  and e0 not in B such that B-e1+e0 and B-e2+e0 are valid. Pick p, r in A and t not in A such that A-p+t and A-r+t
  are valid. Replace the 2x2 block {e1,e2} x {p,r} of the product B x A by the three cells (e1,r), (e0,p), (e2,t).
  The size drops by exactly 1. The 77-set is this move with B = {1,2,3} at level 1. The new instance is the move on
  26 x 26 at level 6. The swap conditions are exactly the product-cut (pair-lemma) conditions, so they are
  necessary. They are not sufficient: validity also depends jointly on the two triples (data below).
- Instance 1 (valid675.json, ptf675.json). Here A = B = {0,1,10,11,13,17,19,22,23,25,31,32,33,34,36,37,38,39,41,44,
  49,50,52,54,61,62}, the 26-set behind the 77-set. Base (e0;e1,e2) = (26;49,61), inner (t;p,r) = (26;49,61), and
  points are z = inner + 64*base. In monomials, with U = (a4a5b6, b4a6b6, b4a5b5a6b6) and
  V = (a1a2b3, b1a3b3, b1a2b2a3b3) the images of (26,49,61), the support is (sigma A)(x4..6) * (sigma A)(x1..3)
  with U1V1, U2V1, U2V2 removed and U0V1, U2V0 added. The integer PTF has |c| <= 30000 and min p*IP = 58.
- Instance 2 (valid675_n3.json, ptf675_nice.json). A = B = the structured 26-set (nice26.json), base (63;48,58),
  inner (10;38,41). It has |c| <= 1000 and min p*IP = 11.
- Verification. Both PTFs pass verify_ptf_n.py 6 at all 4096 points with 0 failures. That script is pure integer
  arithmetic on the brief's definition of IP and imports nothing from the search code. Each has 675 distinct
  monomials, all with nonzero coefficients. The coefficients come from a max-margin LP (margins 0.0028 and 0.037),
  scaled and rounded (round_ptf2.py); the exact check, not the LP, is the proof.
- Which triples work (all by LP, then confirmed exactly where it matters):
  - With B = the level-2 product 9-set and the inner (26;49,61): all 108 swap-admissible base triples are valid,
    and nothing else is (504 tested).
  - With B = {1,2,3} at level 1: only 2 of the 8 inner swap triples of A work.
  - With base 26-sets: some swap triples fail, e.g. nice26 (23;20,22).
- A proof idea that covers part of this (proved).
  - COMPOSITION LEMMA: let S^ (level j+m) and T^ (level j+k) be valid sets with fibres S_i, T_i over a shared
    level-j factor. Then the union of S_i x T_i over i is valid at level m+k.
  - Proof: let L, c be certificates of S^, T^ and G_i = c(i,.)*f_k. Then C(e,w) = sum_i L(i,e) c(i,w) is
    supported on the union and C*f_{m+k}(e',z) = sum_i (L(i,.)*f_m)(e') G_i(z) = sum_{i'} kappa_{i'}(e') u_{i'}(z)
    with u_{i'} = (c*f_{j+k})(i',.) > 0 and kappa_{i'}(e') = 4^{-j} (L*f_{j+m})(i',e') > 0, because
    sum_i f_j(i+i') f_j(i+i'') = 4^j delta_{i'i''}.
  - j = 0 is the product bound. compose_test.py checks all 24 fibre matchings at level 4.
  - Writing the moved set as a sum of two compositions reduces validity to a base-level LP (twocomp.py). That LP is
    feasible (numerically, by HiGHS; no exact certificate) for the 9-set base. So for that base the move should hold
    for every inner triple that works over {1,2,3}. The LP is infeasible for 26-set bases, so the 675 claim rests on
    the exact PTF check, not on this lemma.
- Attempts that did NOT go below:
  - n = 4. Random greedy from the full space gave minimal sizes 113-128 (26 runs). Greedy inside A x F_2^2 gave a
    best of 78 (93 runs). All 408 pairs of moves on {1,2,3} x A were invalid.
  - n = 4, stacking. Random greedy stacking on (9-set) x (9-set) reaches 77 with 4 moves: a new 77-set
    (X77_B9B9.json), but never 76.
  - n = 5. On (9-set) x A, 6 combined moves (228) failed, and only "aligned" pairs (= 77 x 3 products) were
    valid. Fibre-wise lifts of X77 (sizes 219-228): 0/270 valid. Greedy stacking on (9-set) x nice26 found only 1 move
    in 9 minutes.
  - n = 6. All four 2-move stacks tested (674) were invalid. Two of them violate the product-cut necessary condition
    (e.g. B-{41,58}+{10,63} is invalid). nice26 has no admissible same-triple double move.
  - So s_4 <= 76 and s_5 <= 227 remain open. No proof that s_4 = 77 within a symmetry class was obtained.

COMPUTATION (Python 3.11 + numpy + scipy/HiGHS; each run under 10 minutes, one at a time):
- Follow-up 3: minus1_test.py, swaptable.py, strong_triples.py, base_good.py, multimod.py, six_mods.py,
  pair_mods5.py, lvl6_mod.py, lvl6_multi*.py, modtest.py, stack_greedy.py, fwlift.py, compose_test.py, twocomp.py,
  round_ptf2.py, greedy4.py, pool_greedy.py, rwl1.py.
- core.py, planes.py, prodcuts.py, search25.py, exact_cert.py, verify_certs.py, verify_prodcuts.py, exact_s2.py,
  audit1-3.py, profile_bound2.py, rec26.py: the lower bounds.
- greedy*.py, ils.py, pattern77.py, try76.py, swap76.py, fiber3.py: the upper-bound searches. At n = 3, thousands of
  minimal 26-sets were found and never a 25 (consistent with Theorem C). At n = 4, the (1,25,25,26) pattern gave 4
  valid 77-sets in 720 trials. Attempts at 76 found nothing: the ({p},A-p,A'-p,A''-p) pattern (6,492 tests), removal
  from the 77-sets, and three copies of a 26-set minus points plus a 4th fibre.

STILL MISSING: a base beta > 2, which needs an integrality-based idea beyond Theorem B; the exact s_4
(now 59 <= s_4 <= 77); s_6 <= 674, s_5 <= 227 or s_4 <= 76 (any of these would beat 675^{1/6}); a rule for when
several block->transversal moves can be stacked (only product-aligned stacks were found valid); a proof of the
move for general bases.
