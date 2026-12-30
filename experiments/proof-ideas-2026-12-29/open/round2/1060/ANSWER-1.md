VERDICT: partial

RESULT:
I did not settle the question (neither f(n) <= n^{o(1/log log n)} nor its negation, nor
"f(n) <= 1 for all odd n"). What I proved, all elementary and unconditional:

(A) Hub Lemma. Call a != b a *primitive gadget* if a*sigma(a) = b*sigma(b) and no prime
    power p^e (e >= 1) exactly divides both a and b (every collision reduces to one by
    cancelling common exact prime powers). Let P be the largest prime dividing ab. Then
    there is a prime q < P with q^g || a or q^g || b and P | sigma(q^g). If P >= 5, then
    moreover P | Phi_d(q) for some d >= 3 with d | g+1; in particular g >= 2.
    Corollaries: (A1) k -> k*sigma(k) is injective on squarefree k; (A2) two distinct k in
    one fibre have distinct powerful parts. (Both are the known claims quoted in the brief;
    the Hub Lemma gives a three-line proof of them.)
    (A3) No collision has all of a, b of the form 2^i 3^j with i, j <= 400 (computation);
    the case P = 3 in general is left open (GAP, harmless for everything else).

(B) Linear-forms barrier. Let a0, b0 >= 1 and let A, B be finite lists of pairs (F, e),
    e >= 1, F in Z[t_1..t_r] of total degree 1, each form at most once in A and at most
    once in B, and no pair (F, e) in both A and B. Suppose the polynomial identity
       a0 sigma(a0) * prod_{(F,e) in A} F^e (1+F+...+F^e)
         = b0 sigma(b0) * prod_{(F,e) in B} F^e (1+F+...+F^e)            (*)
    holds in Q[t], and (hypothesis (P)) there are integer points t^(1), t^(2), ... at which
    the values of the distinct forms are pairwise distinct primes not dividing a0 b0, with
    the minimum of these primes tending to infinity. Then A = B = (empty).
    Meaning: no "Yu-type" family of gadgets (all primes given by simultaneously prime
    polynomial values) can use only linear forms. Every such family needs a prime-valued
    polynomial of degree >= 2, so Green-Tao-Ziegler / Maynard-type results on prime values
    of linear forms cannot by themselves make Brian Yu's conditional construction
    unconditional; some Bateman-Horn-type input for a nonlinear polynomial is unavoidable
    in this approach.
    (B') One-variable version, any degrees: in such a family in one variable, the form
    giving the largest prime (along infinitely many of the points) divides Phi_d(F) in Q[s]
    for another form F and some d >= 3; if F is linear it is a constant multiple of
    Phi_d(F), of degree phi(d) >= 2.

(C) Odd case. If n is odd, every k with k sigma(k) = n is an odd square. For a primitive
    odd gadget (a, b): sigma(a) sigma(b) is a perfect square; the Hub Lemma holds with no
    exception, with d odd >= 3; P^2 | n; and P == 1 (mod 2m) where m = ord_P(q) is odd >= 3.
    No polynomial family as in (B) produces odd collisions with linear forms, and any
    irreducible quadratic Q dividing Phi_d(F) (d odd >= 3, F in Z[s] any nonconstant
    polynomial) has d = 3 and discriminant -3*(square), i.e. is a norm form from Q(sqrt(-3)).

(D) Reduction lemma. If (a_i, b_i), i = 1..m, have a_i != b_i, all 2m numbers pairwise
    coprime, and a_i sigma(a_i) = c * b_i sigma(b_i) with one fixed rational c, then
    f(n) >= binom(m, floor(m/2)) >= 2^m/(m+1) for some n. With ratios c_i that are
    y-smooth with exponents bounded by E: f(n) >= 2^m / (2mE+1)^{pi(y)} for some n.
    So "near-gadgets" with a common (or smooth) ratio are as good as true gadgets.

(E) Remark (Mersenne star). If M_{p_1}, ..., M_{p_t} are Mersenne primes, the t numbers
    k_i = 2^{p_i - 1} prod_{j != i} M_{p_j} share k sigma(k) = 2^{p_1+...+p_t - 1} prod M_{p_j}.
    So infinitely many Mersenne primes would make f unbounded (but, since Mersenne exponents
    are expected to grow exponentially, only like log log n: far weaker than Yu's result).

Comparison: (A1), (A2) are known (as quoted); (A) is a clean common source for them. I do not
know whether (B), (B'), (C) or (D) are in the literature; I could not check (no web). None of
them improves the known upper bounds exp((0.249+o(1)) log n / log log n) or the known
computations (f(n) <= 1 for odd n <= 10^32 is far beyond my searches).

KEY IDEA:
Look at the largest prime P among the primes whose exponents differ in a and b. P cannot
divide sigma(P^e), so it must divide some sigma(q^g) = prod_{d | g+1} Phi_d(q) with q < P,
and Phi_2(q) = q+1 is too small, so P is fed by a cyclotomic value Phi_d(q) with d >= 3 (the
"hub"). In a polynomial family with q = F(t) linear, Phi_d(F) (d >= 3) is irreducible of
degree phi(d) >= 2, so it cannot be absorbed by the linear forms on the other side; unique
factorisation then forces all exponents to be 0 or 1, and at that point the hub argument
at a single prime point kills the family. This is why any family must contain a nonlinear
prime-valued polynomial, i.e. why the problem is tied to prime values of polynomials of
degree >= 2.

PROOF:

Notation. sigma(q^g) = 1 + q + ... + q^g = prod_{d | g+1, d >= 2} Phi_d(q). For a prime P
not dividing q: P | Phi_d(q) implies d = m P^k with m = ord_P(q) (standard). Also
sigma(P^e) == 1 (mod P).

Reduction to primitive gadgets. If p^e || a and p^e || b, write a = p^e a', b = p^e b'.
By multiplicativity a sigma(a) = p^e sigma(p^e) a' sigma(a'), and similarly for b, so
a' sigma(a') = b' sigma(b') and a' != b'. Repeating, every collision a != b reduces to a
primitive gadget on the set S of primes whose exponents in a and b differ; S is nonempty and
equals the set of primes dividing a'b'.

(A) Proof of the Hub Lemma. Let (a, b) be primitive and P = max of the primes dividing ab,
so v_P(a) != v_P(b). Write n = a sigma(a) = b sigma(b). Then
v_P(n) = v_P(a) + sum_{q^g || a} v_P(sigma(q^g)), and the term q = P vanishes because
sigma(P^e) == 1 mod P. The same holds for b. If P divided no sigma(q^g) with q^g || a or
q^g || b, q != P, we would get v_P(a) = v_P(n) = v_P(b), a contradiction. So P | sigma(q^g)
for such a q; q divides ab and q != P, hence q < P. Since sigma(q^g) = prod_{d|g+1, d>=2}
Phi_d(q), P | Phi_d(q) for some d >= 2 with d | g+1. If d = 2 then P | q+1 <= P, so q+1 = P,
and two consecutive integers q, P are prime only for (q, P) = (2, 3). Hence if P >= 5 then
d >= 3, so g+1 >= 3, i.e. g >= 2.
(A1) Let a != b be squarefree with a sigma(a) = b sigma(b). The primitive reduction is still
squarefree, so every exponent is g = 1. By the Hub Lemma P <= 3, so the reduced a, b lie in
{1, 2, 3, 6}, whose values of k sigma(k) are 1, 6, 12, 72, all distinct. Contradiction.
(A2) If a != b in one fibre had the same powerful part, the primitive reduction would cancel
it completely (equal exponents >= 2 at the same primes), leaving distinct squarefree a', b'
with equal k sigma(k), contradicting (A1).
(A3) is a direct computation (script two3.py: all 401^2 values 2^i 3^j sigma(2^i 3^j),
i, j <= 400, are distinct). GAP: I have no proof that no primitive gadget is supported on
{2, 3} with larger exponents; nothing below depends on it.
Note: P | d can happen in general (e.g. Phi_6(2) = 3), so I do not claim P == 1 mod d.

(B) Proof of the barrier theorem.
Step 0 (consequences of (P)). Let F != G be two forms that occur. 
 (N1) G is not a rational multiple of F. Otherwise v G = u F with coprime integers u, v > 0
 (positive because both take positive prime values). At every point t of (P), F(t) and G(t)
 are distinct primes and F(t) | v G(t), so F(t) | v. Thus F(t) <= v at all points of (P),
 contradicting min -> infinity.
 (N2) G is not one of F+1, F-1, -F+1, -F-1. At a point of (P) with all values >= 5:
 G = F +- 1 would give two primes >= 5 differing by 1; G = -F +- 1 would give G(t) < 0.
Step 1 (irreducibility). For F = c_1 t_1 + ... + c_r t_r + c_0 with, say, c_1 != 0, the
Q-algebra automorphism of Q[t] sending t_1 to (t_1 - c_0 - sum_{i>=2} c_i t_i)/c_1 maps F to
t_1. Phi_d(t_1) is irreducible in Q[t_1] and hence in Q[t_1, ..., t_r] (a factorisation of
a polynomial in t_1 alone has factors in Q[t_1], by degree in the other variables). So
Phi_d(F) is irreducible in Q[t], of degree phi(d); phi(d) >= 2 for d >= 3.
Step 2 (when are two cyclotomic factors associate?). Suppose Phi_d(F) = kappa Phi_d'(G) with
d, d' >= 3, kappa in Q*. Their zero sets in C^r agree; the zero set of Phi_d(F) is the union
of the parallel hyperplanes {F = zeta}, zeta a primitive d-th root of unity. So some
hyperplane {G = xi} equals some {F = zeta}, whence G - xi = lambda (F - zeta) with lambda in
C*. Comparing linear parts (rational, nonzero), lambda is rational, and mu := G - lambda F is
a rational constant. Using F as a coordinate, Phi_d'(lambda x + mu) = kappa Phi_d(x) in Q[x],
so x -> lambda x + mu maps the primitive d-th roots onto the primitive d'-th roots, and
phi(d) = phi(d').
 - If phi(d) >= 4: the primitive d-th roots have at least two distinct real parts (the
   cos(2 pi k/d), 0 < k < d/2, gcd(k, d) = 1, are distinct). A circle with real centre c and
   radius rho through unit-circle points x + iy satisfies 1 - 2cx + c^2 = rho^2; two distinct
   x force c = 0, rho = 1. The images lie on the circle of centre mu, radius |lambda|, and on
   the unit circle, and still have two distinct real parts; hence mu = 0, |lambda| = 1.
 - If phi(d) = 2, i.e. d, d' in {3, 4, 6}: imaginary parts give |lambda| Im(zeta) = Im(xi);
   Im is 1 for d = 4 and sqrt(3)/2 for d = 3, 6, so (lambda rational) |lambda| = 1 and either
   d = d' = 4 (then real parts 0, so mu = 0) or d, d' in {3, 6} (real parts +-1/2, so
   mu in {-1, 0, 1}).
 So G = +-F + mu with mu in {-1, 0, 1}. For G != F this contradicts (N1) or (N2). For G = F
 we get lambda = 1, mu = 0 and d = d'. Hence the polynomials Phi_d(F) (F a form, d >= 3) are
 pairwise non-associate irreducibles.
Step 3 (exponents are 0 or 1). Factor both sides of (*) into irreducibles of Q[t]. Each
pair (F, e) contributes F^e (degree 1), Phi_2(F) = F + 1 if e is odd (degree 1), and
Phi_d(F) for each d >= 3 dividing e+1 (degree >= 2). Constants are units. Comparing the
irreducible factors of degree >= 2 and using Step 2: for every form F, with e_A, e_B its
exponents in A, B (0 if absent), the sets {d >= 3 : d | e_A + 1} and {d >= 3 : d | e_B + 1}
coincide. If e_A + 1 >= 3 it lies in the first set, so e_A + 1 | e_B + 1, so e_B + 1 >= 3
and symmetrically e_B + 1 | e_A + 1; then e_A = e_B >= 2 and (F, e_A) is in both A and B,
which was excluded. So e_A, e_B <= 1, and they are not both 1 (same exclusion). Hence every
form occurs exactly once overall, with exponent 1, and (*) reads
   a0 sigma(a0) prod_{F in A'} F (F+1) = b0 sigma(b0) prod_{G in B'} G (G+1),
with A', B' disjoint sets of forms.
Step 4 (the hub at one prime point). Suppose A' u B' is nonempty. Take a point of (P) at
which all the prime values exceed max(3, a0 sigma(a0) b0 sigma(b0)). Let P be the largest
of the values, P = F*(t) with, say, F* in A' (else swap sides). Evaluating, v_P(LHS) >= 1.
On the right: each G(t) is a prime different from P; and P does not divide G(t)+1, since
2 <= G(t)+1 <= P with equality only if G(t) = P - 1 and P are both prime, i.e. P = 3; and
P does not divide b0 sigma(b0). So v_P(RHS) = 0, a contradiction. Hence A' = B' = empty, so
A = B = empty. QED.
(Evaluation at the point is legitimate: for a prime value p = F(t) > 0 not dividing a0 b0,
F^e (1 + ... + F^e) evaluates to p^e sigma(p^e), so (*) at t says a sigma(a) = b sigma(b).)
(B') Setting: as in (B) but in one variable s, with the forms F in Z[s] irreducible of any
degree >= 1, and A u B nonempty. At a point s of (P) put a = a0 prod_A F(s)^e,
b = b0 prod_B F(s)^e; then a sigma(a) = b sigma(b). Let P be the largest prime value; for s
far out P > max(5, C), where C is the largest of the finitely many numbers Phi_d(q) with
q | a0 b0 and 2 <= d <= v_q(a0 b0) + 1.
The form F* with F*(s) = P has e_A(F*) != e_B(F*) (each form at most once per side, no pair
in both), so v_P(a) != v_P(b). Exactly as in the proof of (A), P | Phi_d(q) for some prime
q != P with q^g || a or b, d | g+1, d >= 2. q cannot divide a0 b0 (then Phi_d(q) < P by the
choice of s), so q = F(s) for a form F != F* and g is its exponent; q < P, so d = 2 would
force (q, P) = (2, 3), impossible as P > 5; hence d >= 3. The triples (F*, F, d) range over a
finite set, so one triple occurs for infinitely many points s of (P). If F* did not divide
Phi_d(F) in Q[s], then (F* irreducible) U F* + V Phi_d(F) = c with U, V in Z[s] and c a
nonzero integer, so F*(s) | c at those points, contradicting F*(s) -> infinity. So
F* | Phi_d(F) in Q[s]; if F is linear, Phi_d(F) is irreducible (Step 1), so F* is a constant
multiple of Phi_d(F) and has degree phi(d) >= 2.

(C) Odd case.
 - k sigma(k) = n odd forces k odd and sigma(k) odd. For odd k, sigma(k) = prod sigma(p^e)
   with sigma(p^e) == e+1 (mod 2), so sigma(k) odd iff every exponent is even, i.e. k is an
   odd square.
 - A primitive odd gadget (a, b) has a, b odd squares (cancelling common exact powers keeps
   exponents even). ab is a square and sigma(a) sigma(b) = n^2/(ab) = (n/sqrt(ab))^2 is an
   integer that is the square of a rational, hence a perfect square.
 - Hub Lemma, odd: q is odd, g is even, so g+1 is odd and every d | g+1 is odd; d = 2 never
   occurs, so P | Phi_d(q) with d odd >= 3 always (no (2, 3) exception; also P >= 7 below).
   m := ord_P(q) satisfies d = m P^k, m odd; m != 1 because 3 <= q < P means q != 1 mod P.
   So m >= 3 is odd and m | P - 1; P odd gives P == 1 (mod 2m), P >= 7.
 - P^2 | n: v_P(a), v_P(b) are even and distinct, so one of them is >= 2, and v_P(n) is at
   least each of them.
 - Odd polynomial families: in the setting of (B), odd collisions need every exponent even
   and >= 2 (if a form occurs); Step 3 of (B) forces exponents <= 1, so A = B = empty.
 - Quadratic factors: let Q in Z[s] be an irreducible quadratic dividing Phi_d(F), d odd >= 3,
   F nonconstant. If theta is a root of Q, F(theta) is a primitive d-th root of unity lying in
   the quadratic field Q(theta); so phi(d) <= 2, and d odd >= 3 gives d = 3. Then
   Q(theta) contains Q(omega) = Q(sqrt(-3)) and has degree 2, so Q(theta) = Q(sqrt(-3)) and
   disc(Q) = -3 * (square). (Computations, only as evidence: no norm-form quadratic R = a s^2 + b s + c
   with disc -3m^2, a <= 40, m < 40 has Phi_3(R), Phi_5(R), Phi_7(R) or Phi_9(R) reducible
   over Q (normsplit.py). Writing the splitting condition for Phi_3(R) as "-3m^2 + 4a*omega
   is a square in Z[omega]", I enumerated the 536 primitive R with a <= 20000, 0 <= b < 2a,
   satisfying it; for none of them does a quadratic factor of Phi_3(R) satisfy it again
   (emis.py). So chains of quadratic forms fed through Phi_3 do not continue, in that range.)

(D) Reduction lemma. For S a subset of {1..m} put k_S = prod_{i in S} a_i prod_{i not in S} b_i.
By pairwise coprimality and multiplicativity,
k_S sigma(k_S) = prod_{i in S} a_i sigma(a_i) prod_{i not in S} b_i sigma(b_i)
             = c^{|S|} prod_i b_i sigma(b_i),
which depends only on |S|. The map S -> k_S is injective: for each i one of a_i, b_i exceeds 1
(a_i != b_i) and, by coprimality, a_i > 1 divides k_S iff i in S, while b_i > 1 divides k_S
iff i not in S. Taking |S| = floor(m/2) gives f(n) >= binom(m, floor(m/2)) >= 2^m/(m+1).
Smooth version: k_S sigma(k_S) = (prod_{i in S} c_i) prod_i b_i sigma(b_i), and the exponent
vector of prod_{i in S} c_i over the primes <= y has entries in [-mE, mE], so at most
(2mE+1)^{pi(y)} values occur among the 2^m sets S; pigeonhole.

(E) Mersenne star. sigma(2^{p-1}) = M_p and sigma(M_q) = M_q + 1 = 2^q. All factors in k_i are
coprime, so k_i sigma(k_i) = 2^{p_i - 1} M_{p_i} prod_{j != i} M_{p_j} 2^{p_j}
= 2^{(sum_j p_j) - 1} prod_j M_{p_j}, independent of i; the k_i are distinct (different
powers of 2).

Computations (supporting only; all scripts in this folder): sieve of k sigma(k) for k <= 2*10^6
(collide.py): 48 primitive gadgets, largest fibre 5, consistent with the known data; smooth-item
searches (items2.py, gdfs.py): many general gadgets but none odd (odd items with p <= 3*10^5 and
3*10^5-smooth p^e sigma(p^e): the 2-core has 10 items and contains no gadget); greedy search for
many pairwise disjoint gadgets (greedy.py) was unproductive.

STILL MISSING:
- An unconditional disproof needs, in some form, control of prime values (or of the prime
  factors) of nonlinear polynomials such as Phi_d(q(t)), d >= 3; by (B) the linear-forms
  technology alone is insufficient for any fully polynomial construction. A construction that
  is not fully polynomial (e.g. via (D): many pairwise coprime near-gadgets with smooth ratios,
  found by sieve/smooth-number methods rather than by prime values of fixed polynomials) is
  not excluded by (B) and seems the most promising unconditional route; I could not make it
  work (one needs about m coprime near-gadgets of size m^{O(1)} with ratios supported on
  o(m / log m) small primes).
- For odd n, a proof that no primitive odd gadget exists needs an argument beyond the hub
  structure in (C) (top prime P == 1 mod 2m, P^2 | n, sigma(a) sigma(b) a square); I have no
  general-degree no-go for odd polynomial families, only the linear case and the quadratic
  norm-form restriction.
- The case P = 3 of the Hub Lemma ({2,3}-supported collisions) beyond exponents 400.
