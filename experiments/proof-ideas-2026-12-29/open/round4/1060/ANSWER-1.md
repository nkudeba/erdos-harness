VERDICT: partial

RESULT:
The target (sup_n f(n) = infinity, unconditionally) is NOT proved. What I did prove is an explicit
constructive statement, plus an exact count of one family of fibres:

Theorem 1 (exact fibre count). Let M be any finite set of r >= 1 Mersenne PRIMES 2^p - 1, all with p >= 5.
Put P = sum of their exponents p, and
    n_M = 2^(P-1) * 196560 * prod_{2^p-1 in M} (2^p - 1),   where 196560 = 2^4 * 3^3 * 5 * 7 * 13.
Then f(n_M) = 2r + 1 exactly. The solutions are
    k = 2^(p_i - 1) * c * prod_{j != i} M_j   (i = 1..r, c in {315, 351}),   and   k = 180 * prod_j M_j.

Corollary. If M is the set of the 50 known Mersenne primes with exponent p >= 5 (every exponent from 5 up to
136279841), then f(n_M) = 101. That doubles Kominers' f >= 52 and roughly doubles the known explicit 51.
In fact the known 318911-bit example IS n_M for the 25 exponents 5 <= p <= 44497: I re-derived it, and
Theorem 1 shows its fibre has exactly 51 elements. The new input is only the larger set of Mersenne primes.
- Unconditional inputs: (a) the primality of the Mersenne numbers used. I certified those with p <= 44497
  myself by Lucas-Lehmer (ll.py). For 86243 <= p <= 136279841 I rely on the published, independently
  double-checked Lucas-Lehmer verifications (GIMPS), the same input Kominers' 52 uses. (b) The
  Bang-Zsigmondy theorem. (c) A finite computation: the full fibres of 196560 and 98280.
- Honest comparison: this is an incremental record. It combines two known ingredients, the Mersenne star
  and the 315/351 gadget, and it does NOT advance unboundedness. With finitely many known Mersenne primes,
  it gives a finite bound, nothing more.

Theorem 2 (multiplier principle, easy). Write A(H) = #{odd c : c*sigma(c) = H, c coprime to the primes in M}.
Then for M as above:
    f(2^(P-1) * prod M * H) >= r * A(H).
So unboundedness would follow from sup_H A(H) = infinity, that is, from arbitrarily large fibres consisting
of odd k, combined with any single fixed Mersenne prime (r = 1). This reduction is only a reformulation:
it is no easier.

Computational evidence (not proofs), all in this folder:
- Odd k only, 64-smooth, k <= 1e14 (19.9M numbers): no odd fibre has size >= 3. There are exactly 4
  primitive odd ratio-1 gadgets, and all of them use 3^a against 3^b with a != b (smoothodd2.py).
- Odd, 400-smooth, coprime to 3*5*7*13, k <= 1e11 (21M numbers): no ratio-1 gadget at all. Also odd,
  150-smooth, coprime to 3*7, k <= 1e10: not even a power-of-2-ratio gadget (smoothodd3.py). So no second
  gadget disjoint from 315/351 exists in these ranges, and the record cannot be pushed to about 4r this way.
- Below 1e7, primitive balanced gadgets with all own primes >= 7: none (search1.py, reduce.py).
  Among 2-power-ratio star gadgets below 1e7 there are 141 primitive ones, and all of them use 3, 5, 7, 13 or 31
  (star1.py, star_reduce.py).

KEY IDEA:
Put a small odd "gadget" fibre on top of a Mersenne star. In the star v_i = 2^(p_i-1) * prod_{j != i} M_j,
every element has the same h = 2^(P-1) * prod M_j, because M_j + 1 = 2^(p_j). Multiplying by either element
of an odd pair with h(315) = h(351) = 196560 keeps h equal, which gives 2r solutions. A 2-adic
"defect" solution (180 = 4*45, h(180) = 98280 = 196560/2) supplies one more. Exactness comes from tracking
where each Mersenne prime M_j can come from. It cannot come from sigma of the small part, and by
Bang-Zsigmondy it comes from sigma(2^e) only when e+1 = p_j. After that, 2-adic bookkeeping forces
h(c) = 196560 or h(2^e c) = 98280, and both fibres are computed completely.

PROOF:
Notation: h(k) = k*sigma(k), which is multiplicative, and f(n) = #{k : h(k) = n}. Every solution k divides n.

(1) The listed k are solutions. Since sigma(2^(p-1)) = M_p and sigma(M_j) = M_j + 1 = 2^(p_j):
  h(2^(p_i-1) * prod_{j!=i} M_j) = 2^(p_i-1) M_i * prod_{j!=i} M_j 2^(p_j) = 2^(P-1) prod_j M_j.
  Next, 315 = 3^2*5*7 and 351 = 3^3*13 are odd, and they are coprime to every M_j, because the M_j are primes
  >= 31. Also h(315) = 315*624 = 196560 and h(351) = 351*560 = 196560. So, by multiplicativity,
  h(2^(p_i-1) c prod_{j!=i} M_j) = n_M for c in {315, 351}.
  Finally 180 = 2^2 * 3^2 * 5, with h(180) = 180*546 = 98280 = 2^3*3^3*5*7*13. 180 is coprime to the M_j, so
  h(180 * prod M_j) = 98280 * prod M_j 2^(p_j) = 2^(P+3) * 3^3*5*7*13 * prod M_j = n_M.
  These 2r+1 numbers are distinct: v_2(k) = p_i - 1 >= 4 separates different i (and p_i - 1 != 2), and
  315 != 351 within one i. verify_star.py checks all of this numerically for the 25 exponents <= 44497.

(2) These are all the solutions. Let h(k) = n_M. Write k = 2^e * prod_{j in S} M_j * c, with c odd and coprime
  to all M_j. The prime divisors of n_M are 2, 3, 5, 7, 13 and the M_j. The exponents are
  v_3 = 3, v_5 = v_7 = v_13 = 1, v_{M_j} = 1 and v_2 = P + 3.
  (a) Since k | n_M, c | 3^3*5*7*13. So sigma(c) is a product of values among sigma(3^a) in {1, 4, 13, 40} and
      sigma(5) = 6, sigma(7) = 8, sigma(13) = 14. Hence sigma(c) has no prime factor M_j (M_j >= 31).
      Also sigma(M_l) = 2^(p_l).
  (b) sigma(2^e) = 2^(e+1) - 1 divides sigma(k), which divides n_M. Let m = e+1 >= 1. Every prime l dividing
      2^m - 1 has ord_l(2) | m. The allowed odd primes have orders ord_3 = 2, ord_5 = 4, ord_7 = 3,
      ord_13 = 12 and ord_{M_q} = q. By Bang-Zsigmondy, every divisor d > 1 of m with d != 6 has a primitive
      prime divisor l, with ord_l(2) = d. So every such d lies in D = {2, 3, 4, 12} union {p : M_p in M}.
      * A prime factor of m outside {2, 3} must be some used exponent q.
      * If such a q divides m and m != q, then m has a divisor q*s (s prime) or q^2. Neither is in D,
        because q*s >= 10 is composite and the only composite elements of D are 4 and 12. Contradiction.
      * Otherwise m = 2^a 3^b. Since 8 and 9 are not in D, a <= 2 and b <= 1, so m is in {1, 2, 3, 4, 6, 12}.
      So either (I) m = p_i for some i, in which case sigma(2^e) = M_i; or (II) m is in {1, 2, 3, 4, 6, 12},
      in which case sigma(2^e) is in {1, 3, 7, 15, 63, 4095}, which contains no M_j.
  (c) Case (I). M_i divides sigma(k). If M_i also divided k, then M_i^2 | n_M, which is false. So i is not in S.
      For j != i, M_j | n_M = k*sigma(k), and sigma(k) = M_i * 2^(sum_S p) * sigma(c) has no factor M_j by (a).
      So j is in S, and S = all indices except i. Dividing out
      h(2^e prod_S M_j) = 2^(p_i-1) M_i prod_{j!=i} M_j 2^(p_j) = 2^(P-1) prod M gives
      h(c) = n_M / (2^(P-1) prod M) = 196560.
  (d) Case (II). No M_j divides sigma(k), so S = all indices. Then h(2^e c) * 2^P * prod M = n_M, which gives
      h(2^e c) = 98280.
  (e) Finite computation (fib_small.py; it uses k <= sqrt(N), which holds because h(k) >= k^2):
      the full fibre of 196560 is {315, 351}, and the full fibre of 98280 is {180}.
      In (c), c in {315, 351}. In (d), 2^e c = 180, i.e. e = 2, c = 45.
      This gives exactly the 2r+1 numbers of (1). QED for Theorem 1.

(3) Corollary. The 52 known Mersenne exponents are 2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607,
  1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941, 11213, 19937, 21701, 23209, 44497, 86243, 110503, 132049,
  216091, 756839, 859433, 1257787, 1398269, 2976221, 3021377, 6972593, 13466917, 20996011, 24036583, 25964951,
  30402457, 32582657, 37156667, 42643801, 43112609, 57885161, 74207281, 77232917, 82589933, 136279841.
  Dropping 2 and 3 leaves r = 50, so f = 101.
  - The primality of the 25 with 5 <= p <= 44497 is certified here by Lucas-Lehmer (ll.py output: all True;
    the controls p = 11 and p = 23 come out False, as they should).
  - For the remaining 25 I take primality as a published, verified fact. NOT re-checked here: one LL test
    at p = 86243 already exceeds this round's one-minute limit in pure Python.
  - Fully self-certified version: r = 25 gives exactly 51, which matches the known example.

(4) Theorem 2. Take any odd c with h(c) = H, coprime to the M_j. Then 2^(p_i-1) c prod_{j!=i} M_j is a
  solution for each i and each such c, and these are pairwise distinct. The argument is the same as in (1):
  v_2 = p_i - 1 identifies i, and then c is determined.

GAP: there is no proof of the target statement. Nothing above gives an infinite supply.

STILL MISSING:
- An unconditional, infinite supply of pairwise coprime balanced gadgets. Equivalently, by Theorem 2: odd
  fibres A(H) of unbounded size, or infinitely many Mersenne primes, or star gadgets with one common ratio.
  Every route I examined runs into the same obstruction:
  * A primitive balanced gadget must contain a "pivot" prime P | Phi_d(q) with d >= 3 among its own primes
    (top-prime lemma). This is a nonlinear coincidence of probability about 1/q per pivot.
  * For a fixed smoothness bound y, only finitely many gadgets exist (exhaustive searches find a handful, all
    built on 3, 5, 7, 13, 31).
  * If instead y grows, the pigeonhole box has dimension about pi(y) (the rank of the ratio group), which
    outgrows the number of gadgets one can certify (about log log). So the counting bound
    2^m / (2mE+1)^R never becomes large.
  * The Mersenne star works only because M + 1 is a power of the base 2. For an odd base q,
    (q^p - 1)/(q - 1) + 1 is never a power of q. My {2,3}-smooth variant of the star yields only sporadic
    small primes (5 and 13 appear; nothing infinite).
  * Structured infinite families (polynomial or exponential) need infinitely many prime values. That is the
    Bateman-Horn / Mersenne-type input which this round excludes.
- A concrete next step that would at least multiply the record: an odd fibre of size >= 3 (giving about 3r),
  or a second ratio-1 gadget coprime to 3*5*7*13 (giving about 4r). Neither exists in the ranges searched
  (64-smooth odd k <= 1e14; 400-smooth odd k <= 1e11 coprime to 3*5*7*13).
