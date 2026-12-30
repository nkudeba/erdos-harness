VERDICT: unsure

RESULT:
I did not reach the target. I have no unconditional proof that sup f = infinity, no unconditional
disproof, and no infinite sequence with f(n) >= g(n) -> infinity. What I can claim, all of it
unconditional and checked by exact arithmetic, is smaller:

(R1) A search procedure, "descending closure with exponent options", that builds S-near-gadgets
     on request. Here S = {2,3,5,7}. An S-near-gadget is a pair a != b, with every differing prime
     node > 7, such that h(a)/h(b) is S-smooth (h(k) = k sigma(k)). Results:
     - Seeds tried: the 76 primes 11 <= z <= 397, with a time limit per seed. Near-gadgets were
       found for 17 of them: 42 distinct ones, all verified.
     - For comparison, brute-force enumeration of every k <= 2*10^6 with all prime factors > 7
       found exactly one S-near-gadget, (13^2*61*97, 13*31*61^2).
     - With S = primes <= 100 the search found 18 distinct near-gadgets from seeds below 1000.
     - Three are verified by hand below.
     Data: ng_y7.jsonl and ng_y100.jsonl. Code: closure.py, gen.py, verify.py, select.py,
     near1.py, gadgets.py.
(R2) A negative finding about using these, stated honestly. The near-gadgets collide on small
     nodes (11, 13, 17, 19, 23, 31, ...). The largest pairwise node-disjoint subfamily I found
     has only 3 members (4 for y = 100). So R1 does NOT give a fibre bigger than the known
     records (sup f >= 52 via Mersenne primes; explicit f >= 51; f = 9 and f = 11 records).
(R3) A structural fact behind the first near-gadget. If p | Phi_3(q), q | Phi_3(p) and
     gcd(p,q) = 1, then pq | p^2+q^2+p+q+1. So the pair lies on a Vieta chain of
     x^2+y^2+x+y+1 = m*x*y, and consecutive terms satisfy Phi_3(x_n) = x_{n-1}*x_{n+1}.
     For m = 5 the chain is 1, 1, 3, 13, 61, 291, 1393, 6673, ...
     - This gives infinitely many integer (not polynomial) mutual Phi_3 pairs. Theorem 2 of the
       third round excludes such pairs only for positive polynomial families.
     - Using them still needs primes in a Lucas-type sequence, which is conditional, like the
       Mersenne route.
None of R1–R3 is a constructive theorem in the sense the task asks for. Compared with what is
known, they add a method and data, not a new bound.

KEY IDEA:
The plan was to use the pigeonhole reduction (D) with near-gadgets whose differing nodes are
"found" rather than given by polynomials, so that no prime values of polynomials are needed.
- Start from a seed prime power.
- Repeatedly take the largest prime Q with nonzero imbalance v_Q(h(a)) - v_Q(h(b)). Give Q
  exponents (k, k+j) on the two sides; k = 0 is the "descending" choice, which only creates
  imbalance at primes below Q.
- Allow a small budget of k >= 1 choices. These bring in Phi_3(Q), Phi_4(Q), ..., which may
  contain the seed.
This works well in practice. But every closed configuration needs at least one "coincidence": a
divisibility w | sigma(u^e) between two primes that were already chosen. Made precise below,
this is exactly the step no unconditional tool supplies.

PROOF:
1. Verified near-gadgets (hand-checkable, S = {2,3,5,7}).
   (a) a = 13^2*61*97, b = 13*31*61^2.
       h(a) = 13^2*(3*61)*61*(2*31)*97*(2*7^2).
       h(b) = 13*(2*7)*31*2^5*61^2*(3*13*97).
       h(a)/h(b) = 7/2^4.
   (b) a = 43^2*79^2*37*11, b = 43^3*631*79*19.
       sigma(43^2) = 3*631; sigma(79^2) = 3*7^2*43; sigma(43^3) = 2^3*5^2*11*37.
       sigma(631) = 2^3*79; sigma(79) = 2^4*5; sigma(37) = 2*19; sigma(11) = 2^2*3; sigma(19) = 2^2*5.
       h(a) = 2^3*3^3*7^2*11*19*37*43^3*79^2*631.
       h(b) = 2^12*5^4*11*19*37*43^3*79^2*631.
       h(a)/h(b) = 3^3*7^2/(2^9*5^4).
   (c) a = 17^3*29^2*421*53*307, b = 17^2*29^3*211*67*13*11.
       sigma(17^3) = 2^2*3^2*5*29; sigma(29^2) = 13*67; sigma(421) = 2*211; sigma(53) = 2*3^3;
       sigma(307) = 2^2*7*11; sigma(17^2) = 307; sigma(29^3) = 2^2*3*5*421; sigma(211) = 2^2*53;
       sigma(67) = 2^2*17; sigma(13) = 2*7; sigma(11) = 2^2*3.
       h(a) = 2^6*3^5*5*7*11*13*17^3*29^3*53*67*211*307*421.
       h(b) = 2^9*3^2*(same odd part except the 3-power).
       h(a)/h(b) = 3^3/2^3.
   The other 39 were checked by verify.py: exact h from the factorizations, sympy isprime
   (deterministic below 2^64) on every node, and S-smoothness of the ratio.

2. R3. Mod p: p^2+q^2+p+q+1 == q^2+q+1 == 0. Mod q: it is == p^2+p+1 == 0. By coprimality
   pq divides it. Fixing q, p and p' = mq-1-p are the two roots of X^2+(1-mq)X+Phi_3(q), so
   p*p' = Phi_3(q). Check: Phi_3(13) = 183 = 3*61 and Phi_3(61) = 3783 = 13*291 = 3*13*97.

3. The "one coincidence" invariant (a rigorous statement about a model; how far it matters is
   heuristic).
   Model:
   - Nodes are primes. Each differing node w has a demand: its net exponent difference, which
     must be met by sigma-values of nodes on the opposite side.
   - Free move: choose a new prime freely. It adds one unmet demand.
   - A-move: choose a new prime L in a residue class modulo already chosen primes, e.g.
     L == -1 mod (u_1...u_k). It meets up to k existing unmet demands and adds L's own demand.
   - B-move: take a new prime as a factor of sigma(u^e) for an existing node u. It is supplied
     by u, so it adds no unmet demand.
   Let D be the number of unmet demands. A free move gives D -> D+1. An A-move gives
   D -> D-k+1 >= 1, because k <= D. A B-move leaves D unchanged. So D >= 1 after every
   sequence of moves, and closing requires at least one relation w | sigma(u^e) between primes
   that were both already chosen.
   So every near-gadget the search found must contain such a relation. In (b) it is
   43 | Phi_3(79); in (a) it is 13 | Phi_3(61).
   - GAP (this is the obstruction, not a step I could finish): an unconditional construction
     must prove that infinitely many such coincidences occur together with all the other
     conditions. I know no theorem that does this.

4. Why two other unconditional inputs did not help.
   - Number-field Green–Tao–Ziegler (simultaneous prime values of norms of linear forms;
     quoted from memory, I could not check it here) would give multivariable norm-form nodes.
     But the third-round Theorem 1 says a top node with linear components that divides
     Phi_d(g) is univariate, H(lambda), which is a Bunyakovsky case. I checked one instance
     directly: for quadratic g in Q[x,y] constant on the line x = omega*y + c, the omega-part
     of the constant term vanishes identically, so g cannot equal omega there.
   - Pigeonhole with a large smoothness bound y = X^beta. It needs >> pi(y) disjoint
     near-gadgets. A free choice of size X^theta brings about X^theta options but costs a
     coincidence of probability about X^-theta, so every template is "exponent-neutral". That
     gives only polylog(X) near-gadgets per template, far short of X^beta. This is heuristic;
     it is why I dropped this route.

STILL MISSING:
- Any unconditional source of infinitely many "closing coincidences". For example: infinitely
  many prime pairs with p | Phi_3(q), q | Phi_3(p), plus the extra smoothness or primality
  conditions; or infinitely many primes in a Lucas/Vieta sequence; or infinitely many Mersenne
  primes. Each would feed the pigeonhole reduction (D) or a star.
- For an explicit record from R1, the near-gadgets would have to be made pairwise node-disjoint.
  That needs either a much larger search with forbidden-node constraints, or a larger S with
  hundreds of near-gadgets. I could not run it: further computation was blocked in this session.
  With N disjoint near-gadgets and S = {2,3,5,7}, the largest fibre is about 2^N/(c*sqrt(N))^4,
  so useful sizes need N >= 60.
- Status of the problem: unchanged. The heuristics here (and Yu's conditional result) point to
  a disproof, but nothing in this attempt makes any part of it unconditional.
