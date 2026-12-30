VERDICT: partial

RESULT:
Notation: (a_i) admissible means 1<a_1<a_2<... real and distinct exponent tuples give products at distance >= 1.
A(x) = #{a_i <= x}. P = set of primes that occur among the a_i, E = (all primes) \ P.

Theorem A (rigidity). If sum_{p in E} 1/p < infinity, then every a_i is an integer. Consequently
A(x) <= pi(x) for EVERY x >= 1, and A(x) = pi(x) for all x iff (a_i) is the sequence of primes.

Corollary A'. Every admissible sequence with A(x) > pi(x) for even one x (e.g. the known small counterexamples,
and any hypothetical counterexample to the asymptotic or "for all large x" versions) omits a set of primes E with
sum_{p in E} 1/p = infinity. In particular no such sequence contains all but finitely many primes, nor all primes
outside a set of convergent reciprocal sum, nor all primes outside a set E with #E∩[1,x] << x/(log x)^{1+c}.

Comparison: the thread only had the trivial "integer a_i" case; Yi Yu (Zenodo) treats FINITE modifications of the
primes for the Beurling variant. Theorem A allows arbitrary real (non-integer) extra generators and infinitely many
omitted primes, and gives the exact bound pi(x) at every x (not just asymptotically).

Theorem B (non-integral infinite admissible systems; construction, secondary). Let K be a real quadratic field of
narrow class number 1 (e.g. Q(sqrt5), Q(sqrt2)), ' its Galois conjugation, e>1 the totally positive fundamental unit.
For each prime ideal Q of O_K choose the totally positive generator alpha_Q with alpha_Q' in [1/e,1). Then
{e} ∪ {alpha_Q} (sorted) is admissible, contains no rational integer at all, and
A(x) <= 1 + #{Q : N(Q) < x} = (1+o(1)) pi(x); with Hecke's equidistribution A(x) ~ c_K pi(x), c_K=(1-1/e)/log e < 1
(c = 0.642 for Q(sqrt5), 0.470 for Q(sqrt2)). So these systems obey the conjecture asymptotically.
(Numerical check, check_thmB.py, Q(sqrt5), x <= 3000: A(3000) = 292 vs pi = 430; min gap of the 981 generalised
integers <= 3000 is 1.618 > 1.)

Proposition C (short-range Mertens bound, elementary). For every admissible sequence, all 1 <= y < z and k >= 1,
 S := sum_{y<a<=z} 1/a  satisfies  S^k <= k! (k log(z/y) + 1),  hence  S <= (1+o(1)) log log(z/y)
as z/y -> infinity, uniformly in y. (y = 1 recovers Tao's Mertens-type bound with constant 1; for short ranges,
e.g. z = y (log y)^A, it gives O(log log log y) where the Dirichlet-series bound gives log log z.)

KEY IDEA:
If a generator a is not an integer, then for every pair m, n of P-integers (integers all of whose prime factors are
generators) the products a*m and n come from different exponent tuples, so |a m - n| >= 1. But when the omitted
primes are thin (sum 1/p < inf) the P-integers have positive density and are well approximated by periodic sets
(integers coprime to finitely many primes), so one can find m, n in that set with |a m - n| < 1: for irrational a
take n = floor(a m) and use Weyl equidistribution of a*k mod 1; for a = u/v take u m - v n = j in {1,2} and pick
the solution (m0+vt, n0+ut) with both coordinates free of omitted primes by a CRT/sieve count (local densities
are positive because no linear form vanishes identically mod p). Hence all generators are integers and the trivial
rank argument applies. Theorem B uses the norm: two distinct totally positive algebraic integers whose conjugates
lie in (0,1) differ by > 1 because |N(x-y)| >= 1 and |x'-y'| < 1.

PROOF:

0. Facts used. (i) If a_i are integers, admissibility = multiplicative independence (no nontrivial relation
prod a^k = prod a^l), i.e. the exponent vectors (in Z^{pi(x)}, coordinates = valuations at primes <= x) of the
generators <= x are Q-linearly independent, so A(x) <= pi(x). (ii) If A(x) = pi(x) for all x then A(p_i) >= i,
i.e. a_i <= p_i. With integer a_i: induction, a_1..a_{i-1} = p_1..p_{i-1}; a_i <= p_i is independent of them, so
it has a prime factor >= p_i, so a_i = p_i. (iii) pi(x) = o(x). (iv) Weyl: for irrational a, (a k + b) mod 1 is
equidistributed (k = 0,1,2,...). (v) If sum_{p in E} 1/p < inf then delta := prod_{p in E}(1-1/p) > 0, and more
generally prod_{p in E}(1 - w(p)/p) > 0 whenever 0 <= w(p) <= 2 and w(p) < p.

Let M = {n >= 1 : every prime factor of n lies in P}. Each n in M is a generalised integer whose exponent tuple
is supported on the prime generators.

Lemma 1. If a is a generator with a not in Z, there are no m, n in M with |a m - n| < 1.
Proof. a m has a-exponent 1 (a is not one of the prime generators since a not in Z, and m uses only prime
generators); n has a-exponent 0. The tuples differ, so |a m - n| >= 1 by admissibility. []

For y >= 2 put E_y = E ∩ [2,y], Q_y = prod_{p in E_y} p, M_y = {n >= 1: gcd(n,Q_y)=1} ⊇ M, and
eta_y = sum_{p in E, p>y} 1/p  (-> 0 as y -> inf).  Every n in M_y \ M is divisible by some p in E, p > y, so
#{n <= Z : n in M_y\M} <= sum_{p in E, p>y} Z/p = eta_y Z.                                   (*)

Lemma 2. If a > 1 is irrational there are m, n in M with |a m - n| < 1.
Proof. Let S(X) = #{m <= X : m in M, floor(a m) in M}. Since {m in M_y, floor(am) in M_y} minus
{m in M, floor(am) in M} is contained in {m in M_y\M} ∪ {floor(am) in M_y\M},
 S(X) >= S_y(X) - #{m<=X: m in M_y\M} - #{m<=X: floor(am) in M_y\M},
 S_y(X) := #{m <= X : gcd(m,Q)=1, gcd(floor(am),Q)=1}, Q = Q_y.
Second term <= eta_y X by (*). Third: a > 1 makes m -> floor(am) injective with values in [1, aX], so it is
<= eta_y a X by (*). For S_y: write m = Qk + r. For real z, floor(z) ≡ floor(Q {z/Q}) (mod Q). With
z = a(Qk+r), z/Q = a k + a r/Q, which is equidistributed mod 1 in k by (iv); the set {t: floor(Qt) ≡ s} is an
interval of length 1/Q. Hence S_y(X) = (phi(Q)/Q)^2 X + o(X) (y fixed, X -> inf), and phi(Q)/Q >= delta.
So S(X) >= (delta^2 - (1+a) eta_y) X - o(X). Fix y with (1+a) eta_y < delta^2/2; for X large S(X) > 0.
Take such m, n = floor(am): 0 < am - n < 1. []

Lemma 3. If a = u/v > 1 with gcd(u,v)=1, v >= 2, there are m, n in M with |a m - n| < 1.
Proof. Let j = 2 if 2 in E and u, v are both odd (then v >= 3), else j = 1. In all cases gcd(j, uv) = 1 and
j < v. Fix integers m0, n0 with u m0 - v n0 = j; all m = m0 + v t, n = n0 + u t satisfy |am - n| = j/v < 1.
Local count: for a prime p let w(p) = #{t mod p : p | (m0+vt)(n0+ut)}.
 - p | v: then p ∤ u and u m0 ≡ j ≢ 0 (mod p), so p ∤ m0 + vt for all t; n0+ut ≡ 0 has one root. w(p) = 1.
 - p | u: symmetric (-v n0 ≡ j ≢ 0), w(p) = 1.
 - p ∤ uv: one root for each form, t ≡ -m0/v and t ≡ -n0/u; they coincide iff p | u m0 - v n0 = j. So w(p) <= 2,
   and w(2) = 1 when 2 in E (if 2 | uv by the first two cases; if uv odd then j = 2).
So w(p) < p and w(p) <= 2 for all p in E; kappa := prod_{p in E}(1 - w(p)/p) > 0 by (v).
Choose t0 with m0+vt0 >= 1, n0+ut0 >= 1. By CRT, #{t0 <= t < Y: gcd((m0+vt)(n0+ut), Q_y) = 1}
= Y prod_{p in E_y}(1-w(p)/p) + O_y(1) >= kappa Y - O_y(1).
Exceptions: t with p | m0+vt for some p in E, p > y. For p | v there are none; otherwise at most Y/p + 1 values
of t in [t0, Y), and none unless p <= |m0| + vY. Total <= eta_y Y + pi(|m0|+vY). Same for n0+ut with
eta_y Y + pi(|n0|+uY). So #{t0 <= t < Y : m0+vt in M, n0+ut in M} >= (kappa - 2 eta_y) Y - o(Y) - O_y(1)
using (iii). Fix y with 2 eta_y < kappa/2; for Y large the count is positive. []

Proof of Theorem A. If some generator a were not an integer, Lemma 2 (a irrational) or Lemma 3 (a rational)
gives m, n in M with |am - n| < 1, contradicting Lemma 1. So all a_i are integers; conclude by 0(i), 0(ii). []
Corollary A' is the contrapositive (for #E∩[1,x] << x/(log x)^{1+c}, partial summation gives sum 1/p < inf).

Proof of Theorem B. Narrow class number 1: each prime ideal Q has a totally positive generator, unique up to
multiplication by powers of e (totally positive units are e^Z); exactly one has alpha' in [1/e, 1). All chosen
generators g satisfy g > 0, 0 < g' < 1, and N(g) = g g' >= 1 so g > 1 (and e > 1). Independence: a relation
e^k prod alpha_Q^{k_Q} = e^l prod alpha_Q^{l_Q} gives equality of ideals, so k_Q = l_Q by unique factorisation
of ideals, then e^{k-l} = 1, k = l. Separation: two distinct generalised integers x != y are totally positive
algebraic integers with x', y' in (0,1); x - y is a nonzero algebraic integer so |x-y| |x'-y'| = |N(x-y)| >= 1,
and |x'-y'| < 1, hence |x - y| > 1. Count: alpha_Q = N(Q)/alpha_Q' > N(Q), so A(x) <= 1 + #{Q: N(Q) < x}, which is
(1+o(1)) x/log x by the prime ideal theorem. [The asymptotic A(x) ~ c_K pi(x) uses Hecke's equidistribution of
log(alpha_Q') mod log e; cited, not reproved here.] None of the generators is a rational integer (a rational
integer q > 1 has q' = q > 1). []
(Note on the empty product: 1' = 1, and all non-empty products have conjugate in (0,1), so all generalised
integers have conjugates in (0,1] and distinct ones still have |x'-y'| < 1.)

Proof of Proposition C. S^k = sum over ordered k-tuples of generators in (y,z] of 1/(product). Each multiset of
size k arises from at most k! ordered tuples, and distinct multisets are distinct exponent tuples, so their
products are distinct generalised integers in (y^k, z^k], pairwise >= 1 apart. Listing them g_1 < g_2 < ...,
g_i > y^k + i - 1, so sum 1/g_i <= y^{-k} + int_{y^k}^{z^k} dt/t <= 1 + k log(z/y). Hence S^k <= k!(kL+1),
L = log(z/y). Take k = floor(log L): (k!)^{1/k} = (k/e)(1+o(1)) and (kL+1)^{1/k} = exp((log L + O(log k))/k)
= e(1+o(1)), so S <= (1+o(1)) log L. []

STILL MISSING:
- The asymptotic question itself (A(x) <= (1+o(1)) pi(x) or a Chebyshev bound) is NOT settled. Theorem A only
  shows that any violation must come from systems omitting primes with divergent reciprocal sum.
- Natural next step: weaken sum_{p in E} 1/p < inf to "E has relative density 0" (then M has density 0 and Lemma 2
  needs a lower-bound sieve along Beatty sequences, which depends on the Diophantine type of a).
- A Chebyshev bound would need to rule out "bursts": sets B in [x,2x] of size >> x/log x all of whose products are
  1-separated. Pure counting / mean-value (Dirichlet polynomial) arguments cannot do this (they only give |B| << x).
