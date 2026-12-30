VERDICT: partial

RESULT:
The problem is not settled. I found no unconditional disproof, and I did not prove the bound for odd n.
The results below are not in the brief's list of known results. I could not check the literature, since
web access was not allowed.

(T1) Cyclotomic-link lemma. Let X != Y with X s(X) = Y s(Y), where s = sigma, and assume no prime
divides both X and Y to the same power (the general case reduces to this one). Let S be the set of
primes dividing XY and P = max S. Then P >= 3. Label X, Y so that v_P(X) > v_P(Y). If P >= 5, then
there is a prime q in S with q < P and b := v_q(Y) >= 2 such that P | s(q^b). Moreover
d := ord_P(q) >= 3, d | b+1, d | P-1, and P | Phi_d(q). If P = 3, then S = {2,3} and v_2(Y) is odd.
(T1a) Corollary (generalises the squarefree theorem of Noppakaew-Pongsriiam). k s(k) is injective
on A = { k : for every q^e || k with e >= 2, every prime factor of s(q^e) is < q }.
(T1b) Corollary (branching bound). Let B(n) = {3} U {P >= 5 : there are a prime q < P and b >= 2 with
q^b | n, P | s(q^b), ord_P(q) >= 3}. Then f(n) <= prod_{P in B(n)} (v_P(n)+1).
(T2) Bounded powerful core implies bounded f. Fix a finite set F of primes and E >= 2. Let
K(F,E) = { k : p^2 | k implies p in F, and v_p(k) <= E }, and L = max(3, max{ s(q^b) : q in F, 2<=b<=E }).
Then for every n, #{k in K(F,E) : k s(k) = n} <= 2^{pi(L)} (E+1)^{|F|}.
Every primitive collision inside K(F,E) is supported on primes <= L. So "shifted primes with smooth
p+1" (or any primes used to the first power), together with a bounded powerful part, can never make
f unbounded. This is a barrier to the route the brief suggests.
(T3) Polynomial-family barrier. Take a family of collisions X(t) = X0 * prod g_i(t)^{a_i} and
Y(t) = Y0 * prod g_i(t)^{b_i}, with g_i in Z[t_1..t_r] irreducible and pairwise non-associate, and
with the identity holding as polynomials. Suppose a != b and that at one integer point all g_i(t0)
are distinct primes above an explicit constant C. Then the g_i with a_i != b_i whose value at t0 is
largest divides Phi_d(g_j) in Q[t], for some d >= 3 and some other g_j with a_j != b_j. Hence
it has degree >= 2 and no real zero.
In the odd case (all a_i, b_i even) every g_i with a_i != b_i is of degree >= 2 and has no real zero.
So no such family (with one admissible prime point) can be built only from linear forms, in any
number of variables. Linear-pattern prime theorems (Dirichlet, Green-Tao-Ziegler, Maynard-Tao)
therefore cannot by themselves supply the prime values a construction of this polynomial shape needs.
(T4) Explicit large fibres, unconditional. For any finite set U of Mersenne primes,
n_U = 2^{(sum_{M_p in U} p) - 1} prod_U M_p has f(n_U) >= |U|. So infinitely many Mersenne primes
would imply f unbounded. Using the 26 Mersenne primes M_p with 3 <= p <= 44497, verified here by
Lucas-Lehmer, plus the odd gadget 3^2*5*7 <-> 3^3*13, I give an explicit n (318911 bits) with
f(n) >= 51. All 51 solutions are checked exactly by mersenne_fibre.py.
Small records, computed with an exact fibre solver (solver.py):
  f(n) = 9 exactly for n = 1826980530660612389572800675840 = 2^45 3^3 5 7 13 31 127 8191 131071
  (about 1.83e30), and
  f(n) = 11 exactly for n = 2^64 3^3 5 7 13 31 127 8191 131071 524287 (about 5.02e41).
  So a(9) <= 1.83e30 and a(11) <= 5.03e41, where a(k) is the least n with f(n) = k (the brief's
  notation). Note that 1.83e30 is below the listed bound a(8) <= 1.78e38.
  Reproduce with try11.py; the searches are searchA.py, searchB.py and searchC.py.
  I did not find any n with f(n) = 8 below 1e38 in my structured searches.
The brief lists only f <= 7 for n <= 10^22 and a(8) <= 1.78e38. None of these numbers says
anything about the asymptotics.
(T5) Odd case, rigorous computation. Let Omega be the set of pairs (q,a), q an odd prime, with
either a = 1 and q < 10^6, or a >= 2, q < 65536 and s(q^{2a}) < 2^64. If m != m' are odd and every
prime q with v_q(m) != v_q(m') has its nonzero exponents a in m, m' with (q,a) in Omega, then
m^2 s(m^2) != m'^2 s(m'^2).
In particular m -> m^2 s(m^2) is injective on M = { odd m : (q,a) in Omega for every q^a || m }.
Concretely: P+(m) < 10^6; v_q(m) >= 2 needs q < 65536 and s(q^{2v}) < 2^64. That means
q <= 65521 for v = 2, q <= 1621 for v = 3, q <= 251 for v = 4, q <= 83 for v = 5, q <= 37 for v = 6.
CAUTION: this is injectivity inside M only. It does NOT give f(n) <= 1 for n = m^2 s(m^2), m in M,
because a second odd solution m'^2 need not lie in M (its primes can be large prime factors of
s(m^2)). The class reaches n far beyond 10^32 (m may have tens of thousands of prime factors),
but it is a structured class, not an interval.

How this compares with what is known: (T1)-(T3) explain rigorously why the known conditional
disproof (Yu) needs nonlinear prime polynomials, and they rule out the suggested unconditional
routes in their natural form. (T4) and (T5) are new unconditional computations. The main question,
and the odd question, stay open.

KEY IDEA:
Compare the largest prime P where two solutions differ. P cannot come from s(q) = q+1 of a smaller
prime q, because q+1 < 2P. So it must be produced by a cyclotomic value Phi_d(q), d >= 3, of a
smaller prime q that occurs to a power >= 2. This "cyclotomic link" is forced in every collision.
It gives a trie (branching) bound on f. It shows a bounded powerful core produces only boundedly
many solutions. In polynomial families it forces an irreducible factor of Phi_d(g_j) to be prime,
and such a factor is never linear because Phi_d > 0 on R for d >= 3. In the odd case the same
ledger, with all exponents even, makes 2-core pruning very effective, and the computation becomes
a proof for the class in (T5).

PROOF:
Notation. F(k) = k s(k). For a prime p and e >= 0, s(p^e) = 1 + p + ... + p^e = 1 (mod p).
Reduction: if F(k) = F(k') and k != k', let T = {p : v_p(k) != v_p(k')},
c = prod_{p not in T} p^{v_p(k)}, X = k/c and Y = k'/c. Then gcd(c, XY) = 1, F(k) = F(c)F(X) and
F(k') = F(c)F(Y), so F(X) = F(Y), X != Y, and every prime of XY lies in T ("primitive collision").

Proof of T1. Let S = T and P = max S.
- P = 2 is impossible: X = 2^a, Y = 2^{a'}, and F(2^a) = 2^a(2^{a+1}-1) is strictly increasing.
- In general, compare v_P(F(X)) = v_P(X) + sum_{q|X} v_P(s(q^{v_q X})) with the same for Y. The terms
  with q = P vanish because s(P^e) = 1 mod P.
- Since v_P(X) > v_P(Y), some q | Y, q != P, has P | s(q^b) with b = v_q(Y) >= 1. Here q is in S,
  so q < P.
- q != 1 mod P, since 1 < q < P. So P | (q-1)s(q^b) = q^{b+1}-1. Hence d = ord_P(q) satisfies
  d | b+1 and d | P-1, and d >= 2 because q != 1 mod P.
- If d = 2 then P | q+1 <= P, so q = P-1. This forces q = 2, P = 3, and b odd since 3 | 2^{b+1}-1.
  Then S is contained in {2,3}, and both 2 and 3 lie in S (if S = {3}, F(3^c) is increasing in c).
- If P >= 5 then d >= 3, so b >= d-1 >= 2. Also P | Phi_d(q), because P | q^d - 1 and
  P does not divide q^e - 1 for e < d.

Proof of T1a.
- Let k != k' in A with F(k) = F(k'), and reduce to (X,Y). Prime powers exactly dividing X or Y
  exactly divide k or k', so the A-condition passes to X and Y.
- If P >= 5, T1 gives q^b || Y (hence q^b || k'), b >= 2, and a prime factor P > q of s(q^b).
  This contradicts k' in A.
- If P = 3, then X, Y lie in {2^a 3^c}. In A this forces a <= 1: for a >= 2, s(2^a) = 2^{a+1}-1 >= 7
  is odd, so it has a prime factor >= 3 > 2.
- It also forces c <= 1. If c >= 2, the A-condition at q = 3 says (3^{c+1}-1)/2 is a power of 2,
  i.e. 3^m - 1 = 2^r with m = c+1 >= 3.
  If m is odd, 3^m = 3 (mod 8), so 2^r = 2 (mod 8), so r = 1 and m = 1. If m = 2u is even, then
  (3^u-1)(3^u+1) = 2^r, two powers of 2 differing by 2, so 3^u - 1 = 2, u = 1 and m = 2.
  This contradicts m >= 3, so c <= 1.
- The four values F(1), F(2), F(3), F(6) = 1, 6, 12, 72 are distinct. Contradiction.

Proof of T1b.
- Let the solutions be K = {k : F(k) = n}. Every k in K divides n.
- List the primes of n as p_1 > p_2 > ... and build the trie that splits K by v_{p_1}(k), then by
  v_{p_2}(k), and so on. Distinct k's separate, so #leaves = |K|.
- Suppose a node at level i has two children. Then two solutions k, k' agree at p_1..p_{i-1} and
  differ at p_i, so p_i is the largest prime of their reduced collision.
- By T1, either p_i = 3, or p_i >= 5 and there are q < p_i and b >= 2 with q^b || k' (so q^b | n),
  p_i | s(q^b) and ord >= 3. In both cases p_i is in B(n).
- So at levels with p_i not in B(n) every node has one child. At the other levels a node has at most
  v_{p_i}(n)+1 children.

Proof of T2.
- Run the same trie on K' = K intersected with K(F,E). Two members of K' that first differ at P give,
  by T1, either P = 3 <= L, or q^b || k' with b >= 2.
- In the second case q is in F and b <= E, because k' is in K(F,E). So P <= s(q^b) <= L.
- At a branching level with P not in F, exponents of members of K(F,E) lie in {0,1}: at most 2
  children. With P in F: at most E+1 children.
- So |K'| <= 2^{pi(L)} (E+1)^{|F|}. The support statement is T1 applied to a single reduced pair.

Proof of T3.
- Write s~_e(x) = 1 + x + ... + x^e = prod_{d | e+1, d > 1} Phi_d(x).
- Let I = {i : a_i != b_i}, assumed non-empty. Compare the g_i-adic valuation of both sides of the
  identity in the UFD Q[t]:
    a_i - b_i = sum_{j != i} [ v_{g_i}(s~_{b_j}(g_j)) - v_{g_i}(s~_{a_j}(g_j)) ].
  The constants X0 s(X0), Y0 s(Y0) contribute 0. v_{g_i}(s~_e(g_i)) = 0 because s~_e(x) = 1 mod x.
  Terms with a_j = b_j cancel.
- Take i* in I maximizing g_i(t0), and say a_{i*} > b_{i*}. Then g_{i*} | Phi_d(g_j) in Q[t] for
  some j in I, j != i*, d | b_j+1, d >= 2.
- Write N*Phi_d(g_j) = g_{i*}*h with h in Z[t], N a positive integer. C is the largest such N over
  the finitely many triples (i,j,d), and at least 5.
- At t0: P = g_{i*}(t0) and Q = g_j(t0) are distinct primes > C, and P | N*Phi_d(Q), so
  P | Phi_d(Q) | s(Q^{b_j}). Q < P by the choice of i*.
- If d = 2 then P | Q+1, and since both are odd, Q+1 >= 2P > Q+1, a contradiction. So d >= 3.
- Phi_d(x) > 0 for all real x when d >= 3 (no real roots, positive leading coefficient), so
  Phi_d(g_j(t)) > 0 on R^r. A divisor g_{i*} therefore has no real zero; a non-constant linear
  polynomial vanishes on a real hyperplane, so deg g_{i*} >= 2.
- Odd case: all exponents are even, so every d occurring has d | e+1 with e+1 odd, i.e. d is odd
  and >= 3. The valuation identity forces every i in I to divide some Phi_d(g_j), j != i. The same
  positivity argument applies, and here t0 is not needed.
- The polynomial identity holds automatically if the numerical collision holds on a Zariski-dense
  set of t at which the g_i(t) are distinct primes not dividing X0 Y0.

Proof of T4.
- For p0 in U put k = 2^{p0-1} prod_{p != p0} M_p. Then s(k) = M_{p0} * prod_{p != p0} 2^p, so
  F(k) = 2^{sum p - 1} prod_U M_p for every p0.
- These |U| values of k are distinct. If U is infinite, f is unbounded.
- The explicit 51-element fibre adds the odd gadget 315 s(315) = 351 s(351) = 2^4 3^3 5 7 13.
  Its factor 7 = M_3 is the pool's "7-slot": when the hub takes p0 = 3 (factor 2^2), the gadget
  appears as 3^2*5 with 7 supplied by s(2^2). This gives 2(26-1)+1 = 51 solutions.
- The 26 exponents are 3,5,7,13,17,19,31,61,89,107,127,521,607,1279,2203,2281,3217,4253,4423,
  9689,9941,11213,19937,21701,23209,44497. Each passed Lucas-Lehmer in ll.py; the run for 44497
  took 28 s.
- mersenne_fibre.py builds all 51 k (as factorisations) and checks that the 51 values of k s(k)
  coincide.
- Why solver.py is complete:
  - Every solution is k = w*s, with w powerful, s squarefree and gcd(w,s) = 1. Then w s(w) | n,
    so the solver enumerates every powerful w with w | n and s(w) | n/w, prime by prime.
  - s is then forced: for squarefree s whose largest prime is p >= 3, the largest prime of s s(s)
    is p, because every prime factor of q+1 (q <= p) is <= (p+1)/2 < p, or equals 3 = p when
    q = 2. So greedy peeling recovers s. The only exceptions are s = 1 and s = 2, with s s(s) = 1
    and 6, and both are handled.
  - Hence the solver returns all solutions. It reproduces f = 6, 7 at the known a(6), a(7).

Proof of T5 (computer-assisted; oddcore.py and corebrute.py).
- Atom (q,a) = vector 2a*e_q + v(s(q^{2a})).
- a = 1, q < 10^6: q^2+q+1 is sieved by all primes < 10^6. The cofactor is < 10^12, so it is 1 or
  a prime. The factorisation is exact and needs no primality test.
- a >= 2 with s(q^{2a}) < 2^64: sympy factorint, whose primality test (BPSW) is deterministic
  below 2^64.
- A primitive collision chooses, for each q in its support, a pair of different exponents in
  {0} U {a : (q,a) in Omega}, and needs the signed sum of atoms to vanish.
- If a prime occurs in only one surviving atom, that atom can never be used: its coordinate cannot
  cancel. Iterating this pruning (25 rounds) leaves 10 atoms:
  (3,1), (3,2), (3,7), (7,1), (11,1), (13,1), (37,1), (67,1), (439,1), (4561,1).
- An exhaustive search over all 28430 non-trivial exponent assignments on this core (corebrute.py)
  finds no vanishing sum.
- Thresholds such as 1621, 251, 83, 37 are the largest primes with s(q^{2a}) < 2^64 for
  a = 3, 4, 5, 6.

Sanity checks run:
- T1 holds for all 50 primitive collisions with k <= 3e6.
- The T1b bound holds on all 4737 fibres with f >= 2 among k <= 2e5.
- solver.py (an exact fibre solver) reproduces f(a(7)) = 7 and f(a(6)) = 6.

STILL MISSING:
- An unconditional disproof. By T2 and T3 it must use solutions whose powerful parts involve
  unboundedly many primes, or unbounded exponents, linked by P | Phi_d(q) with P > q in the support.
  In polynomial form this needs infinitely many simultaneous prime values of a system containing an
  irreducible factor (degree >= 2, no real zeros) of Phi_d(g_j) together with g_j. No unconditional
  result of that kind is known to me.
- The alternative is a non-polynomial source of such linked primes, for example infinitely many
  Mersenne primes, which would only give unboundedness, at a log log rate.
- Odd case: a proof that f(n) <= 1 for all odd n. T5 is evidence, and so are heuristic runs of core.py (with
  incomplete factorisation) at bounds 2e5 and 1e6: both collapse to a 3-atom core. Heuristically odd squares have no "hub" analogous to 2 with
  s(M_p) = 2^p, but I have no proof.
- I did not attempt to improve the upper-bound constant 0.249. My entropy version of Rankin's
  method reproduces exactly 0.36327.
