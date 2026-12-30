VERDICT: partial

RESULT: A two-relation barrier (target (d)), proved except for one isolated Diophantine exception.
In the explicit-label model of Theorem B (p = 3 mod 4; labels S_a, M_a, C_t), let Lambda be any
group of relations (rationals = 1 mod p) of rank r <= 2. Then the class at value 1 that Lambda
forces has at most 2+[sigma=+1]+2r members, and the class at value -1 has at most 1+[sigma=-1]+2r.
So for r = 2 it has at most 7 positions if sigma=+1 and at most 6 if sigma=-1. In other words, two
relations force at most 6 consecutive blocks with product 1 if sigma=+1, and at most 5 if sigma=-1.
r = 1 gives back Theorem B's 5/4. All four rank-2 bounds (7 and 5 for sigma=+1; 6 and 6 for sigma=-1)
are attained by actual primes: p = 971, 71, 199, 3163. The only exception: p could divide
both a!-e and b!-e' (e, e' = +-1) for a solution of Erdos's equation a!b! = c! with c-b >= 2
other than (6,7,10). No such solution has c <= 3000 (checked), and Erdos conjectured that none exists.
The core is a new Diophantine classification: every multiplicative dependence among three
numbers a! and rho_t = (2t-1)!!/2^t (Lemma D below). Free values (u != +-1) are NOT covered (GAP).

KEY IDEA: Every explicit label has value +-1 or +-b^{+-1} for a single "basic value" b in
B = {a! : a>=2} U {rho_t : t>=2}. Each b gives at most two labels (a mirror pair) to the class of +1
or of -1. So a class forced by a rank-r group has size <= (trivial labels) + 2r, as long as the basic values
it uses are multiplicatively independent. With r = 2, a failure needs a dependence among three
basic values, each = +-1 mod p. Such dependences can be classified unconditionally by
valuations at the primes just below the largest "threshold" (Bertrand, Nagura), plus Sylvester-Schur,
Erdos-Selfridge, a 2-adic sign comparison and a geometric-mean comparison. The only
case left is Erdos's equation a!b! = c!.

PROOF:

## 0. Setting (same model as Theorem B)
p = 3 mod 4 prime, p >= 29, h = (p-1)/2, sigma = h! = +-1 mod p, F_n = n! mod p for positions 1..p-1
(position 0 excluded, as in Theorem B's counts). Fix A, T >= 0 with A + T < h. Admissible labels:
- S_a, 1 <= a <= A: position a, value a!;
- M_a, 0 <= a <= A: position p-1-a, value (-1)^{a+1}/a!   (Wilson);
- C_t, |t| <= T: position h+t, value sigma*rho_t, where rho_t = prod_{j=1}^t (j-1/2) = (2t-1)!!/2^t for t >= 0
  and rho_{-t} = (-1)^t/rho_t   (since h+j = j-1/2 mod p).
Then F_{pos(L)} = v(L) mod p for every label L. The position ranges [1,A], [h-T,h+T] and [p-1-A,p-1] are disjoint
because A+T < h, so distinct labels sit at distinct positions.
K_p = {x in Q*: v_p(x)=0, x = 1 mod p}. For a subgroup Lambda of K_p and u in Q*, put
Cl(u) = {admissible L : v(L) in u*Lambda}: these are the labels whose congruence F = u follows formally from Lambda.
All positions in Cl(u) have the same F-value u, so they give |Cl(u)|-1 consecutive intervals with product 1.
Lambda contains no -1, so it is free abelian; r = rank Lambda.

## 1. Theorem C (two-relation barrier)
If r <= 2 then |Cl(1)| <= 2 + [sigma=1] + 2r and |Cl(-1)| <= 1 + [sigma=-1] + 2r, unless (exception E)
some a!b! = c! with c-b >= 2, (a,b,c) != (6,7,10), c <= A, has a! = +-1 and b! = +-1 mod p.

Sharpness (computed with sharp.py; each class below is Cl(u) for the rank-2 Lambda shown, with T = 0):
- sigma=+1, u=1:  p=971,  Lambda=<361!, 465!>:     {1,361,465,485,505,609,969}  (7). The same positions also come from
  <rho_20, rho_124>, since 971 | E_20 and 971 | E_124.
- sigma=+1, u=-1: p=71,   Lambda=<-7!, -9!>:       {7,9,61,63,70}  (5).
- sigma=-1, u=1:  p=199,  Lambda=<81!, 89!>:       {1,81,89,109,117,197}  (6).
- sigma=-1, u=-1: p=3163, Lambda=<-219!, -1327!>:  {219,1327,1581,1835,2943,3162}  (6).

## 2. Basic values and the counting
(a) Labels with value +-1 ("trivial"): S_1 (1), M_1 (1), M_0 (-1), C_0 (sigma). Every other label has value +-b^{+-1}
for exactly one b in B: S_a, M_a (a>=2) <-> a!;  C_{+-t} (t>=2) <-> rho_t;  C_{+-1} <-> 2 = 2! (rho_1 = 1/2).
The sets {+-b^{+-1}} are disjoint for distinct b. The a! are distinct integers. v_2(rho_t) = -t < 0 and the odd part
of rho_t is (2t-1)!! > 1. So rho_t^{+-1} = a!^{+-1} is impossible: compare the sign of v_2, then the odd parts.
(b) If a nontrivial L in Cl(+-1) has basic value b, then b in +-Lambda, so b = +-1 mod p. For p >= 29 this excludes
b in {2, 6, 24, 120, 3/4, 15/8}: they need p | 3, 35, 23*25, 119*121, 1*7, 7*23 respectively.
(c) For b >= 3, i.e. b != 2, b has exactly two labels: (S_a, M_a) or (C_t, C_{-t}). So b contributes <= 2 members.
(b = 2 has four labels but is excluded by (b).)
(d) Let Bset = basic values of the nontrivial members of Cl(u), u = +-1. Then Bset lies in +-Lambda. Claim: |Bset| <= r.
If not, take r+1 <= 3 of them. Modulo +-1 they lie in Lambda = Z^r, so some integer relation prod b_i^{e_i} = +-1
(not all e_i zero) holds. All b_i > 0, so the product is 1. By Lemma D (below) there is no such relation with two terms.
With three terms it is one of: (i) one of the 17 computed triples; (ii) {a!, (c-1)!, c!} with c = (a!)^j;
(iii) {a!, b!, c!} with a!b! = c!, c-b >= 2.
  (i) Each of the 17 contains 2, 6, 24 or 120, or is {6!,7!,10!}. The first four are excluded by (b). For the last,
      720 = +-1 forces p | 719 or 7*103, and 5040 = +-1 forces p | 5039 or 71^2: there is no common prime.
  (ii) (c-1)! = +-1 and c! = +-1 give c = +-1 mod p, but 3 <= c <= A < p-2. Impossible.
  (iii) is exception E ((6,7,10) is already settled in (i)).
(e) Hence |Cl(1)| <= #{trivial labels of value 1} + 2r = 2 + [sigma=1] + 2r, and |Cl(-1)| <= 1 + [sigma=-1] + 2r.  QED Thm C.

## 3. Lemma D (dependences among basic values)
Threshold: T(a!) = a, T(rho_t) = 2t-1. Let x, y, z in B be distinct, with M = the largest threshold.
(1) No relation x^alpha y^beta = 1 with (alpha,beta) != (0,0) exists.
(2) Suppose x^alpha y^beta z^gamma = 1 with alpha, beta, gamma all nonzero. Then either
 (i) M <= 399, and {x,y,z} is one of the 17 triples printed in deps_out.txt (deps.py 400 200 checks every triple with
     a <= 400 and t <= 200, so every triple with M <= 399); or (ii) {x,y,z} = {a!, (c-1)!, c!} with c = (a!)^j; or
 (iii) {x,y,z} = {a!, b!, c!} with a!b! = c!, c-b >= 2 and no prime in (b,c].
Analytic inputs: Bertrand; Nagura (1952): for x >= 25 there is a prime in (x, 6x/5); Sylvester (1892): a product of
k consecutive integers, each > k, has a prime factor > k; Erdos-Selfridge (1975): a product of >= 2 consecutive
positive integers is never a perfect power. For M <= 399 we use the computation; below we assume M >= 400.
(Steps 3.1-3.4 only need M >= 75.)

3.0 Valuations. Let q be a prime with M/2 < q <= M (so q is odd and q^2 > M). Then for b in B with T(b) <= M,
v_q(b) = [T(b) >= q]. Indeed v_q(a!) = floor(a/q) = [a >= q], and the only odd multiple of q up to 2t-1 is q itself.
Let P be the set of primes in (M/2, M]; P is nonempty (Bertrand). Let q* = max P, so q* > 5M/6 (Nagura with x = 5M/6).
Let l be a prime in (M/3, q*/2]; one exists, since Nagura with x = M/3 gives one in (M/3, 2M/5), and 2M/5 < 5M/12 < q*/2.
For such an l and any threshold in [q*, M]: v_l(a!) = 2 (l, 2l <= q* <= a < 3l), and v_l(rho_t) = 1 (l <= 2t-1 < 3l).

3.1 Two terms. Order the thresholds T_x <= T_y = M. For q in P: alpha[T_x >= q] + beta = 0. If some q in P is > T_x,
then beta = 0, and then alpha = 0. Otherwise alpha + beta = 0, so (x/y)^alpha = 1 and x = y, a contradiction. This proves (1).
(The same argument works for any M >= 4; smaller M is covered by the computation.)

3.2 Case split for three terms. Order T_x <= T_y <= T_z = M. For q in P: alpha[T_x>=q] + beta[T_y>=q] + gamma = 0.
If some q in P exceeds T_y, then gamma = 0, which is impossible. So T_y >= q* (no prime in (T_y, M]).
- Case I: some q in P exceeds T_x. Then beta = -gamma. If also some q' in P is <= T_x, then alpha = 0, impossible. So
  T_x < min P, T_y and T_z lie in [q*, M], and x^alpha = W^beta with W = z/y.
- Case II: every q in P is <= T_x. Then alpha+beta+gamma = 0, and all three thresholds lie in [q*, M].

3.3 Case II.
- FFF (a < b < c = M, a >= q* > M/2): (c!/a!)^m = (c!/b!)^n with n > m > 0, so ((a+1)...b)^m = ((b+1)...c)^(n-m), and
  the two blocks have the same prime support. The block (a,c] has length L = c-a < c/2 < a+1, so by Sylvester it has
  a prime factor l > L. That l divides exactly one integer of the block, so it divides only one of the two sub-blocks. Contradiction.
- RRR (s < t < u, 2u-1 = M): write O(i,j) = prod_{i<k<=j} (2k-1). Then (rho_u/rho_s)^m = (rho_u/rho_t)^n.
  Odd parts: O(s,u)^m = O(t,u)^n, so n > m > 0 (after a sign normalisation), and O(s,t)^m = O(t,u)^(n-m).
  Powers of 2: m(u-s) = n(u-t), i.e. m(t-s) = (n-m)(u-t). Dividing the two equations, the mean of log(2k-1) over
  k in (s,t] equals the mean over k in (t,u]. But every term of the first mean is smaller than every term of the second. Contradiction.
- Mixed (types FFR or FRR): use the prime l of 3.0. v_l = 2 on F-members and v_l = 1 on R-members. Together with
  alpha+beta+gamma = 0, the relation at l gives (sum of the coefficients of the F-members) = 0. So the member whose type
  appears only once has coefficient 0. Contradiction.

3.4 Case I: x^alpha = W^beta with alpha, beta != 0 and T_x < min P <= q* <= T_y, T_z <= M.
- y = b!, z = c!, b < c: W = V = (b+1)...c (or its inverse; this only changes the sign of beta).
  * x = a!: a!^alpha = V^beta. Since V > 1, we may take alpha, beta > 0; write alpha = g*alpha', beta = g*beta' with alpha', beta' coprime.
    Then V = w^alpha' and a! = w^beta'. a! is not a perfect power (Bertrand), so beta' = 1, V = a!^alpha'.
    If c-b >= 2, Erdos-Selfridge gives alpha' = 1, i.e. a!b! = c!. No prime lies in (b,c], since such a prime would divide
    V = a! but exceed a. This is (iii). If c = b+1, we get c = (a!)^alpha', which is (ii).
  * x = rho_s: 2-adic: -s*alpha = beta*v_2(V). If v_2(V) = 0 then alpha = 0; otherwise alpha and beta have opposite signs.
    Odd parts: alpha*log((2s-1)!!) = beta*log(odd(V)). The left side is nonzero with the sign of alpha; the right side
    is 0 or has the sign of beta. Contradiction.
- y = rho_t, z = rho_u, t < u: W = O(t,u)/2^(u-t).
  * x = a!: 2-adic: alpha*v_2(a!) = -(u-t)*beta, with v_2(a!) >= 1, so opposite signs. Odd parts:
    alpha*log(odd(a!)) = beta*log O(t,u). The right side is nonzero with the sign of beta; the left side is 0 or has
    the sign of alpha. Contradiction.
  * x = rho_s (s < t, since T_x < T_y): s*alpha = (u-t)*beta and alpha*log((2s-1)!!) = beta*log O(t,u). So the mean of
    log(2k-1) over k in [1,s] equals the mean over k in (t,u], but max(first) = log(2s-1) < log(2t+1) = min(second). Contradiction.
- {y,z} = {b!, rho_u}: W = (b!/rho_u)^{+-1}; take W = b!/rho_u (this only changes the sign of beta). By 3.0, v_l(W) = 2-1 = 1, and
  v_2(W) = v_2(b!) + u >= (b - log2(b) - 1) + (q*+1)/2 > 1.25M - log2(M) - 1 > M.
  * x = a!: at l, alpha*v_l(a!) = beta, so beta/alpha = v_l(a!) is an integer >= 1. At 2,
    v_2(a!) = (beta/alpha)*v_2(W) >= v_2(W) > M >= a > v_2(a!). Contradiction.
  * x = rho_s: at l, alpha*v_l(rho_s) = beta, so alpha and beta have the same sign. At 2, -s*alpha = beta*v_2(W)
    with v_2(W) > 0, so they have opposite signs. Contradiction.
This completes Lemma D, and with it Theorem C, apart from exception E.  QED

## 4. Computations (all in this folder, each < 30 s)
- deps.py 400 200 -> deps_out.txt: no dependent pairs, and exactly 17 dependent triples:
  F2F3F4, F2F3R2, F2F4R2, F2F5R3, F2F(2^k-1)F(2^k) (k=3..8), F3F4R2, F3F5F6, F3F35F36, F3F215F216, F4F23F24,
  F5F119F120, F6F7F10. These agree with Lemma D: for M >= 6 every triple is of type (ii) or is (6,7,10).
- erdos_triples.py 3000 200: the only solution of a!b! = c! with c <= 3000 and 2 <= c-b <= 200 is (6,7,10). Prime gaps
  below 3000 are < 200, so no case (iii) other than (6,7,10) has c <= 3000.
- sharp.py 12000: the four sharpness examples in section 1 (the script asserts F = u at every listed position).
- checkP.py: a stronger prime property used in an earlier proof plan, checked up to 5e6. It is not needed for the final proof.

## 5. Remarks / side results (heuristic, not claimed as theorems)
- Free values. For u != +-1, each basic value contributes at most one label (a doubled b would give b^2 = +-1,
  hence b = +-1, since p = 3 mod 4). So |Cl(u)| <= 1 + r when the ratios are independent. But 4-term identities
  defeat independence: 14*15 = 5*6*7 gives 4!*15! = 7!*13!, so two relations (7!/4! = 1 and 13!/4! = 1) would put 4,7,13,15 into one
  class (here p | 209, which is too small, but infinitely many such block identities may exist). So the free-value analogue
  needs a different statement. GAP.
- Rank r >= 3. The counting gives |Cl(+-1)| <= 3 + 2r whenever the basic values used are independent. Proving that needs
  dependences of 4 or more terms among values = +-1 mod p. Lemma D-style valuations no longer suffice. Open.
- Earlier explorations (exp1-3): the hits of p | E_d up to 1e5 show no structure beyond Theorem A; sigma for
  p = 3 mod 8 shows no correlation with (x,y) mod 8 where p = x^2+2y^2; among rational theta with small
  denominator, the only rank-1 Pochhammer families are the centre family (theta = -1/2-d) and two unrealizable ones.
  The Gauss-multiplication anchors at positions jp/d are formally free: they are pinned only on thin families such as
  p = x^2+y^4. So in this model they cannot join a pinned class.

STILL MISSING:
- Exception E: Theorem C is unconditional except for primes p that divide gcd(a!-e, b!-e') for a solution of a!b! = c!
  with c-b >= 2 other than (6,7,10). Such a solution would need c > 3000; none exists under Erdos's conjecture; under ABC there are only finitely many (Luca; quoted from memory).
  Each such solution affects only finitely many p.
- Free values (u != +-1) at rank 2, and every rank >= 3: not done (see section 5).
- Targets (a)-(c) (infinitely many pentads, K(p) >= 5 infinitely often, unboundedness): not achieved. Every route I examined
  needs either two simultaneous divisibilities by one large prime (a gcd problem) or control of the sign
  sigma = (-1)^{(h(-p)+1)/2}. Theorem C turns this into a fact: with only two relations, the explicit model at values
  +-1 can never go beyond 7 positions. So unboundedness needs relation groups of growing rank, or labels outside the
  three explicit families.
- External citations used without re-proof: Nagura's prime-gap theorem, Sylvester's theorem, Erdos-Selfridge.

## Three most natural approaches (probably taken by the crowd)
1. Common prime of two seeds: show that gcd(q1!-1, q2!-1) or gcd(E_d, E_d') has a large prime factor infinitely
   often (the multi-seed/hexad route).
2. Force the centre sign h(-p) = 3 mod 4 via class-number or reciprocity input.
3. Averaging, resultants or Poisson statistics (Rusakiewicz, Abelli).
## Approach chosen here (different)
Treat a coincidence class as forced by a group of relations, and ask what a relation group of fixed rank can force.
This reduces to a Diophantine classification of multiplicative dependences among factorials and half-integer
Pochhammer values rho_t. That is a structural, unconditional question with no averaging and no gcd, settled here
for rank 2 (Lemma D), apart from Erdos's a!b! = c!.
