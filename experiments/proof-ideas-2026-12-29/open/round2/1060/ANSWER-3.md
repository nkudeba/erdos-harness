VERDICT: partial

RESULT:
I did not settle the problem. I found no unconditional disproof. What I proved is structural, with one
barrier theorem aimed at the suggested target (an unconditional replacement for Yu's prime tuple).

Notation: n = k*sigma(k); "solution" = such a k; v_p is the p-adic valuation; Phi_m is the m-th cyclotomic polynomial.

(A) Top-prime lemma. Let k != k' be solutions for the same n. Let D = {p : v_p(k) != v_p(k')} and P = max D,
    and suppose v_P(k) > v_P(k'). Then there is q in D with q < P such that, with b = v_q(k'),
    P | sigma(q^b). Either (P,q) = (3,2) with b odd, or P >= 5 and m := ord_P(q) satisfies
    m >= 3, m | b+1 (so b >= m-1 >= 2), P == 1 (mod m) and P | Phi_m(q).
(B) Refined injectivity. Let Q(n) = { q prime : there are b with 2 <= b <= v_q(n) and a prime P > q with
    P | n and P | sigma(q^b) }. Two solutions k, k' are equal as soon as both of these hold:
    v_2(k) = v_2(k'), and for every q in Q(n) with max(v_q(k), v_q(k')) >= 2 we have v_q(k) = v_q(k').
    Consequently
      f(n) <= (1+v_2(n)) * #{A : A | n, A powerful, every prime of A in Q(n)\{2}, A <= sqrt(n)}
           <= (1+v_2(n)) * prod_{q in Q(n), q odd} v_q(n).
    In particular, if Q(n) is contained in {2} then f(n) <= 1+v_2(n). If n is odd and Q(n) is empty then f(n) <= 1.
    This strengthens the known fact that solutions have distinct powerful parts: only the powerful part
    supported on the "witnessed" primes Q(n) matters, together with v_2.
(C) Barrier for polynomial constructions (relevant to the suggested target).
    Setting: a "polynomial collision family" consists of a set S of parameters, fixed constant primes, and
    distinct irreducible non-constant polynomials pi_1..pi_r ("nodes") with fixed exponents g_l (in G) and h_l
    (in H). For every t in S the values pi_l(t) are distinct primes, different from the constants, and
    G(t)*sigma(G(t)) = H(t)*sigma(H(t)), where G(t) = (constant part) * prod pi_l(t)^{g_l} and H(t) likewise.
    The family is nontrivial if g_l != h_l for some l. If pairwise coprime members of such a family exist,
    they multiply into large fibres. Yu's conditional construction (Bateman–Horn for 60 polynomials) is
    reported to be of this shape. I have not seen it.
    (C1) One variable, S infinite: there are nodes pi_i != pi_j and an m >= 3 with pi_j | Phi_m(pi_i) in Q[t].
         Moreover deg pi_j >= phi(m) >= 2. So the family needs one polynomial of degree >= 2 to take
         infinitely many prime values together with another node. No case of this is known
         unconditionally: even Bunyakovsky's conjecture for a single polynomial of degree >= 2 is open.
         Both pi_i(t) and pi_j(t) divide G*H, so they must be exact primes; almost-primes cannot replace them.
    (C2) Any number of variables, S Zariski-dense in Z^d, every node affine-linear: no nontrivial family exists.
         So linear-forms methods cannot produce a polynomial collision family by themselves, even with
         many variables. This covers Dickson-type inputs and the unconditional Green–Tao–Ziegler and
         Maynard–Tao theorems.
(D) Remark (minor, conditional). Let T be a set of exponents j with M_j = 2^j-1 prime, S = sum of T and
    n = 2^(S-1) * prod_{j in T} M_j. Then f(n) >= |T|: for each j in T, k_j = 2^(j-1) * prod_{i in T, i != j} M_i
    is a solution. So infinitely many Mersenne primes would imply that f is unbounded. This only gives
    growth like log log n.
Comparison with the known list: (A) extends the largest-prime argument behind the squarefree-injectivity
theorem (JIS 2023, Thm 12). (B) is a strictly stronger injectivity statement than "distinct powerful
parts". (C) is a new obstruction. It shows that the suggested route of finding polynomial gadgets whose
primes are available unconditionally is impossible with linear forms in any number of variables. In one
variable it needs an open case of Bunyakovsky. Any unconditional disproof must therefore use
non-polynomial prime families, for example smooth shifted primes combined with pigeonhole, and must still
supply exact prime pairs q < P with P | Phi_m(q), m >= 3, inside the solutions (by (A)). None of (A)-(D)
improves the asymptotic constants in the list.
Checks: (A) and (B) were tested by computer on all 102,143 colliding pairs with k, k' <= 3*10^6, with 0
failures (verify.py). (D) was checked for T = {2,3,5,7,13}. Separately, there are no collisions among
k in {m^2, 2m^2} for m <= 10^6 (squares.py). These are the k with sigma(k) odd.

KEY IDEA:
Since x -> x*sigma(x) is multiplicative, any collision reduces to a "primitive" pair G, H. G and H are
supported exactly on the primes D where the exponents differ, and G*sigma(G) = H*sigma(H). Look at the
largest prime P of D. Its excess exponent on one side has to be produced by sigma(q^b) on the other side
with q in D. Since q < P, this is impossible for b = 1 (except P=3, q=2), so b >= 2 and P | Phi_m(q) with
m >= 3. Theorem (B) follows at once: the witness q lies in Q(n). For polynomial families, P | Phi_m(q)
becomes a divisibility of polynomials. A root of P would then make q a primitive m-th root of unity,
which forces deg P >= phi(m) >= 2. With linear forms only, unique factorisation in Q[t_1..t_d] forces the
cyclotomic factors Phi_m(pi) to cancel within each node. What is left is the linear "successor" relation
pi+1 = c*pi' with c >= 2, which is acyclic, and a maximal node of D gives a contradiction.

PROOF:

Preliminaries. h(x) := x*sigma(x) is multiplicative. Every solution k satisfies k | n and k <= sqrt(n),
because sigma(k) >= k. For a prime P and q != P, sigma(q^b) = (q^{b+1}-1)/(q-1). If P | sigma(q^b) and
P does not divide q-1, then P | q^{b+1}-1, so m = ord_P(q) divides b+1. If moreover m >= 2, then
P | Phi_m(q) and m | P-1. Also sigma(P^b) == 1 (mod P).

(A) Write k = U*G and k' = U*H with U = prod_{p not in D} p^{v_p(k)}, G = prod_{p in D} p^{v_p(k)} and
H = prod_{p in D} p^{v_p(k')}. Then gcd(U, GH) = 1, and by multiplicativity h(U)h(G) = h(U)h(H), so
h(G) = h(H). Every prime of GH lies in D. Let P = max D with v_P(G) > v_P(H) (this is v_P(k) > v_P(k')).
Comparing v_P on both sides of G*sigma(G) = H*sigma(H) gives v_P(sigma(H)) = v_P(sigma(G)) + v_P(G) - v_P(H) >= 1.
Since sigma(H) = prod_{q^b || H} sigma(q^b), some q^b || H (b >= 1) has P | sigma(q^b). Then q | H, so q is
in D and q <= P. q != P because sigma(P^b) == 1 mod P. Hence q < P and b = v_q(H) = v_q(k').
If P = 2 this is impossible, since no prime is smaller than 2. If P | q-1 then P <= q-1 < P, again
impossible. So m = ord_P(q) >= 2 and m | b+1. If m = 2 then P | q+1 <= P, so P = q+1, which forces
(q,P) = (2,3), and b is odd because 2 | b+1. Otherwise m >= 3, b >= m-1 >= 2, P == 1 mod m and
P | Phi_m(q). Finally, if P >= 5 then m = 2 is impossible: P = q+1 with both prime forces P = 3. So for
P >= 5 the second alternative holds. QED

(B) Suppose k != k' satisfy the two hypotheses, and apply (A) (swapping k and k' if necessary). In the case
(P,q) = (3,2) we get 2 in D, contradicting v_2(k) = v_2(k'). Otherwise P >= 5 and q in D, with
b = v_q(k') >= 2 and P | sigma(q^b), q < P. Here P | kk' and k, k' | n, so P | n. Also q^b | k' | n, so b <= v_q(n).
Hence q is in Q(n), and max(v_q(k), v_q(k')) >= b >= 2, so the hypothesis gives v_q(k) = v_q(k'). This
contradicts q in D. For the counting bound, map each solution k to (v_2(k), A(k)) with
A(k) = prod_{q in Q(n)\{2}, v_q(k) >= 2} q^{v_q(k)}. If two solutions have the same image, the hypotheses of
(B) hold: if v_q(k) >= 2 > v_q(k'), then q divides A(k) but not A(k'). So the map is injective.
v_2(k) takes at most 1+v_2(n) values, and A(k) is a powerful divisor of k, hence of n, with A(k) <= k <= sqrt(n).
For each odd q in Q(n) the exponent of q in A(k) lies in {0} union [2, v_q(n)], which is v_q(n) choices.
If n is odd, every solution is odd, so v_2(k) = 0 and the factor 1+v_2(n) is 1. QED

(C1) Since S is infinite, all |t| in S can be taken large. Then the nodes take distinct prime values larger
than every constant prime and every bounded quantity below. Fix such a t and apply (A) to k = G(t),
k' = H(t), possibly swapped. A nontrivial node pi_l with g_l != h_l lies in D(t). The value pi_l(t) is
larger than every constant prime in D(t), so P(t) = max D(t) is a node value pi_j(t), and P(t) >= 5. By (A)
there is a witness q(t) in D(t) with q(t) < P(t), exponent b in {g_l, h_l : l} union {constant exponents},
and m = ord_{P(t)}(q(t)) >= 3 with P(t) | Phi_m(q(t)). If q(t) were a constant prime c, then P(t) would
divide one of finitely many fixed nonzero numbers sigma(c^b), which is impossible for large |t| since
|pi_j(t)| -> infinity. So q(t) = pi_i(t) for a node i != j. The exponent b is bounded, so m <= b+1 is
bounded. There are finitely many triples (i, j, m), so one fixed triple occurs for infinitely many t in S.
Then pi_j(t) | Phi_m(pi_i(t)) for infinitely many t. Divide in Q[t]: Phi_m(pi_i) = pi_j*Y + T with
deg T < deg pi_j, and pick d in Z_{>0} with dY, dT in Z[t]. For those t, pi_j(t) | dT(t). Since
deg T < deg pi_j, |dT(t)| < |pi_j(t)| for |t| large, so dT(t) = 0 for infinitely many t, hence T = 0 and
pi_j | Phi_m(pi_i) in Q[t]. If theta is a complex root of pi_j, then zeta = pi_i(theta) is a primitive m-th
root of unity lying in Q(theta). So deg pi_j = [Q(theta):Q] >= phi(m) >= 2, because pi_j is irreducible and m >= 3. QED

(C2) Let all nodes be affine-linear with rational coefficients. Both sides of G*sigma(G) = H*sigma(H)
are polynomials in t that agree on the Zariski-dense set S, so they are equal in Q[t_1..t_d]. For each
node, sigma(pi^a) = prod_{m | a+1, m >= 2} Phi_m(pi). After an invertible rational linear change of
variables pi becomes a coordinate, so Phi_m(pi) is irreducible in Q[t_1..t_d] (Gauss's lemma). It has
degree phi(m) >= 2 for m >= 3, while Phi_2(pi) = pi+1 is linear. Facts used (each relies on S being
Zariski-dense and all node values being positive primes on S):
 (i) A node is non-constant on S, so it takes infinitely many prime values. Hence distinct nodes are not
     associates: pi' = c*pi with c != 1 would give two primes in a fixed ratio infinitely often.
 (ii) Suppose Phi_m(pi_l) and Phi_{m'}(pi_{l'}) are associates with m, m' >= 3. Their zero sets agree, and
     these are unions of the hyperplanes {pi_l = zeta} and {pi_{l'} = zeta'}. So pi_{l'} = alpha*pi_l + beta
     with alpha, beta rational, alpha != 0, and alpha*zeta + beta is a root of unity for every primitive m-th
     root zeta. Applying the Galois automorphisms zeta -> zeta^k gives
     |alpha*zeta^k + beta|^2 = alpha^2 + beta^2 + 2*alpha*beta*cos(2*pi*k/m) = 1 for all k coprime to m.
     If phi(m) >= 4, cos(2*pi*k/m) takes at least two values, so beta = 0 and alpha = +-1. If phi(m) = 2
     (m = 3, 4, 6), the roots of unity in Q + Q*zeta are those of Q(zeta), namely mu_6 or mu_4. Writing
     them in the basis {1, zeta} gives exactly (alpha, beta) in {(+-1,0), (1,1), (-1,-1)} for m=3,
     {(+-1,0)} for m=4, and {(+-1,0), (1,-1), (-1,1)} for m=6. So pi_{l'} is one of pi_l, -pi_l,
     pi_l +- 1, -pi_l +- 1. Positivity excludes the negative ones (for a prime p, -p+1 <= 0). Suppose
     pi_{l'} = pi_l +- 1. Two primes differing by 1 force pi_l(t) to take a value in {2,3} at every t in
     S, so pi_l would be constant on a Zariski-dense set, which is impossible. Hence l' = l, and then m' = m.
 (iii) If pi_l + 1 = c*pi_{l'} as polynomials, then c is an integer >= 2. Write c = u/v in lowest terms.
     From v(pi_l(t)+1) = u*pi_{l'}(t) we get v | pi_{l'}(t) for all t in S, which forces v = 1 by (i).
     c = 1 would make pi_l(t)+1 and pi_l(t) both prime, forcing pi_l = 2 on S, contradicting (i). So
     pi_{l'}(t) < pi_l(t) on S.
By (ii) and unique factorisation, a factor Phi_m(pi_l) with m >= 3 on one side can only match the same
factor Phi_m(pi_l) on the other side. So {m >= 3 : m | g_l+1} = {m >= 3 : m | h_l+1} for every l, and
all these factors cancel. What remains is an identity between products of constants, nodes and linear
factors pi_l+1 (one for each l with odd exponent on that side). Let D* = {l : g_l != h_l}, which is
nonempty. Say l -> L if pi_l + 1 is an associate of pi_L. By (iii) values strictly decrease along arrows,
so the relation is acyclic, and there is an L in D* with no l in D* such that l -> L. Compare the exponent
of the irreducible class [pi_L]. This class is not associate to any other node by (i), nor to any Phi_m
factor with m >= 3 (degree). On the G-side the exponent is g_L + #{l : l -> L, g_l odd}; on the H-side
it is h_L + #{l : l -> L, h_l odd}. Every l with l -> L lies outside D*, so g_l = h_l and those terms
agree. Hence g_L = h_L, contradicting L in D*. QED

(D) Let k_j = 2^{j-1} * prod_{i in T, i != j} M_i, with distinct odd primes M_i. Then sigma(2^{j-1}) = M_j and
sigma(M_i) = 2^i, so k_j*sigma(k_j) = 2^{j-1} * prod_{i != j} M_i * M_j * prod_{i != j} 2^i = 2^{S-1} * prod_{i in T} M_i,
which does not depend on j. The k_j are distinct. QED

STILL MISSING:
- The problem itself is not settled: there is no unconditional disproof and no proof of the bounds. An
  unconditional disproof needs infinitely many independent gadgets that come from non-polynomial prime
  families, since (C) rules out polynomial families built from linear forms. Each gadget must contain
  exact primes q < P with P | Phi_m(q), m >= 3 (by (A)), together with complete control of the
  factorisations of P+1 and Phi_m(q)/P. I do not see how to get this from smooth shifted primes plus
  pigeonhole. A dimension count suggests that pigeonhole on exponent vectors alone cannot force
  collisions, because each free exponent is itself a coordinate of n.
- (B) does not give a better asymptotic constant. For that one needs to show that the witness set Q(n) is
  sparse for every n. That requires upper bounds of the right strength for how often Phi_3(q) or Phi_4(q)
  has a prime factor in (q, X] dividing n, which needs sieve or equidistribution input I did not supply.
- The odd case (f(n) <= 1 for every odd n) remains open. (B) only reduces it to configurations with
  primes q < P dividing n, where ord_P(q) = m is odd and >= 3 and q^(m-1) | n.
