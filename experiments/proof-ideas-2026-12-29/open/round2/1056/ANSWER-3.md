VERDICT: partial

RESULT:
Notation. p >= 7 is a prime, m = (p-1)/2, and K'(p) = max_u #{1 <= n <= p-1 : n! = u (mod p)}.
A class of size r in [1,p-1] gives r-1 consecutive intervals inside [2,p-1], each with product = 1 (mod p).
(So a "tetrad" means K'(p) >= 4, i.e. k = 3, and a "pentad" means K'(p) >= 5, i.e. k = 4.)
Put A_d = (2d-1)!! - 2^d and A'_d = (2d-1)!! + 2^d. For p = 3 (mod 4) put eps = ((p-1)/2)! = +-1.
By Mordell's theorem, eps = +1 exactly when h(-p) = 3 (mod 4).

Theorem 1 (a second family of tetrads, centred at (p-1)/2; unconditional).
 (a) Let p = 3 (mod 4) be a prime dividing A_d for some even d with 2d+5 <= p. Then m-d, m, m+d all have factorial eps.
     - If h(-p) = 3 (mod 4): the indices 1 < m-d < m < m+d < p-2 all have factorial 1, so K'(p) >= 5.
     - If h(-p) = 1 (mod 4): the indices m-d < m < m+d < p-1 all have factorial -1, so K'(p) >= 4.
 (b) For every d = 6 (mod 12), A_d has a prime factor p = 3 (mod 4), and every such factor satisfies p >= 2d+5.
 So infinitely many primes have (p-1)/2 in a factorial class of size >= 4. Unconditionally, at least one of these holds:
 (i) K'(p) >= 5 for infinitely many p;
 (ii) for infinitely many p, the congruence n! = -1 (mod p) has at least 3 solutions with 1 <= n <= p-2.
 Example: d = 6 gives A_6 = 10331, which is prime and has eps = +1. Its class of 1 is {1, 4736, 5159, 5165, 5171, 10329}.

Theorem 2 (a two-seed criterion with no size or shape condition; reduction).
 Let 2 <= d1 < d2 be even, and let p be any prime dividing both A_{d1} and A_{d2}. Then
 m-d2 < m-d1 < m < m+d1 < m+d2 all have factorial ((p-1)/2)!, so K'(p) >= 5.
 Every common prime factor is automatically >= 2d2+3. If also p = 3 (mod 4) and p >= 2d2+5, then K'(p) >= 6.
 Hence, if gcd(A_{d1}, A_{d2}) > 1 for infinitely many such pairs, there are infinitely many pentad primes.
 For p = 1 (mod 4) the common value is a square root of -1, so this is a pentad at a "free value".
 Examples, from gcdA.py over even d <= 600 (15 of the 44850 pairs have gcd > 1):
  - p = 977, (d1,d2) = (158,386): {102, 330, 488, 646, 874} all have factorial u, where u^2 = -1;
  - p = 1381, (328,428): {262, 362, 690, 1018, 1118}, also at a value u with u^2 = -1;
  - p = 971, (20,124), and p = 5051, (156,540): values +1 and -1 respectively.
 The other 11 common primes are the boundary case p = 2d2+3.
 Compare: the known multi-seed reduction for gcd(q1!-1, q2!-1) must exclude the common factor p = q1+q2+1 that
 Wilson's theorem forces. Here no exclusion is needed.

Theorem 3 (sign-free combinations; reductions).
 (i) Let p be any prime dividing q!-1 (q odd, 3 <= q <= p-4, p != 2q+1) and q'!^2-1 (q' even, 2 <= q' <= p-3).
     Then K'(p) >= 5. No congruence condition on p and no class-number input is needed.
 (ii) Let p = 3 (mod 4) be a prime dividing q!-1 (q odd, 3 <= q < (p-1)/2) and A'_d (d even, 2d+5 <= p,
     p != 2q+2d+1). Then K'(p) >= 5, whatever the sign of eps.

How this compares with the brief's list. The list has three things:
 - tetrads at value 1 coming from q!-1;
 - "(p-1)/2 joins such a tetrad iff h(-p) = 3 (mod 4)";
 - a hexad reduction to gcd(q1!-1, q2!-1).
New here:
 - an infinite tetrad family whose class always contains (p-1)/2;
 - the unconditional dichotomy (i)/(ii) above;
 - a second conditional route to pentads, through primes dividing A_d instead of q!-1;
 - a gcd reduction with no shape condition (Theorem 2);
 - combinations that need no class-number input (Theorem 3).
NOT proved: unconditional infinitude of pentads, and unboundedness of K(p).

Numerics (heuristic support only). For the 5889 primes in [10^3, 6*10^4], the number of even d <= (p-5)/2 with
p | A_d fits a Poisson(1/4) distribution: frequencies .787/.190/.021/.002/.0002 for 0/1/2/3/4 such d, against
Poisson .779/.195/.024/.002/.0001. So about 2.3% of these primes satisfy the hypothesis of Theorem 2.
Mordell's sign looks unbiased: among A_d-primes it was +1 for 20 and -1 for 16; among q!-1-primes, 37 and 31.
Scripts: verify.py, midhits.py, eps_test.py.

KEY IDEA:
Wilson's reflection n -> p-1-n is the only symmetry of the problem. Its fixed point m = (p-1)/2 acts as a second
"anchor": because m = -1/2 (mod p), every factorial near m is m! times an explicit rational:
(m+j)! = m! (2j-1)!!/2^j and (m-j)! = m! (-2)^j/(2j-1)!!.
So a single divisibility p | (2d-1)!! - 2^d (d even) puts the symmetric triple m-d, m, m+d into one class, at the
value m! = +-1. That class also contains the Wilson indices {1, p-2} (sign +) or {p-1} (sign -).
An elementary mod-4 argument on A_d supplies infinitely many such primes.
Two such divisibilities give five indices with no sign and no size condition. Parity bookkeeping gives the
sign-free mixtures: an even pair {n, p-1-n} with n!^2 = 1 always puts exactly one index into the class of 1.

PROOF:
Lemma 1 (Wilson reflection). For 0 <= n <= p-1, n!(p-1-n)! = (-1)^{n+1} (mod p).
 Proof. -1 = (p-1)! = n! * prod_{k=n+1}^{p-1} k. Since k = -(p-k), this product is
 (-1)^{p-1-n}(p-1-n)! = (-1)^n (p-1-n)!. QED.
 Consequences: (p-2)! = 1 and (p-1)! = -1; (p-1-n)! = 1/n! for n odd; (p-1-n)! = -1/n! for n even.

Lemma 2 (middle anchor). For 0 <= j <= m let c_j = (2j-1)!! * 2^{-j} (mod p), with c_0 = 1. Then
 (m+j)! = m! c_j and (m-j)! = m! (-1)^j c_j^{-1} (mod p).
 Proof. 2m = p-1 = -1, so m+i = (2i-1)/2 and m-i = -(2i+1)/2. Hence
 (m+j)!/m! = prod_{i=1}^{j} (m+i) = prod (2i-1)/2 = c_j, and
 m!/(m-j)! = prod_{i=0}^{j-1} (m-i) = (-1)^j prod (2i+1)/2 = (-1)^j c_j.
 All factors are nonzero because 2j-1 <= p-2. QED.

Lemma 3. m!^2 = (-1)^{m+1}. This is Lemma 1 with n = m.
 So for p = 3 (mod 4), eps = m! = +-1, and for p = 1 (mod 4), m!^2 = -1.
 (Mordell, Amer. Math. Monthly 68 (1961): eps = (-1)^{(h(-p)+1)/2} for p > 3. This is used only to name the two cases.)

Lemma 4. Let d >= 2 be even.
 (a) Every prime factor p of A_d satisfies p >= 2d+3.
 (b) A_d = (-1)^{d/2} (mod 4), and A_d > 0 for d >= 4.
 (c) For p > 2d: p | A_d iff c_d = 1 (mod p), and p | A'_d iff c_d = -1 (mod p).
 Proof. (c) holds because c_d -+ 1 = 2^{-d} A_d (resp. A'_d).
 (a) A_d is odd. If p <= 2d-1, then p | (2d-1)!!, so p | 2^d, which is impossible. If p = 2d+1, then m = d is even, and
 c_d = 1 by (c), and Lemma 2 with j = m gives -1 = (p-1)! = m! c_d = m!, so m!^2 = 1. This contradicts Lemma 3, which gives m!^2 = -1.
 (b) The d odd factors 1, 3, ..., 2d-1 alternate between 1 and 3 mod 4, so exactly d/2 of them are 3 mod 4.
 Hence (2d-1)!! = (-1)^{d/2} (mod 4), and 4 | 2^d. Positivity holds because (2d-1)!! > 2^d for d >= 3. QED.

Proof of Theorem 1(a). Since c_d = 1 and d is even, Lemma 2 gives (m+d)! = (m-d)! = m! = eps.
 Because p >= 2d+5, we have 2 <= m-d < m < m+d <= p-3.
 If eps = 1, add 1! = 1 and (p-2)! = 1 (Lemma 1). This gives five distinct indices with factorial 1, and the intervals
 [2,m-d], [m-d+1,m], [m+1,m+d], [m+d+1,p-2] each have product = 1.
 If eps = -1, add (p-1)! = -1. This gives four indices, and the intervals [m-d+1,m], [m+1,m+d], [m+d+1,p-1]
 each have product = 1.

Proof of Theorem 1(b). Let d = 6 (mod 12). Then d = 2 (mod 4), so A_d = 3 (mod 4) and A_d > 0 (Lemma 4b).
 A positive integer that is 3 mod 4 has a prime factor p = 3 (mod 4). By Lemma 4a, p >= 2d+3.
 Since 3 | d, the number 2d+3 is a multiple of 3 larger than 3, so it is not prime. As p is odd, p >= 2d+5.
 Since p > 2d, letting d -> infinity gives infinitely many distinct primes, each covered by part (a).
 Each such prime has eps = +1 or eps = -1, so the case eps = 1 or the case eps = -1 happens for infinitely many of
 them. This gives (i) or (ii). (In case (ii) the three solutions are m-d, m, m+d.) QED.

Proof of Theorem 2. By Lemma 4a, p >= 2d2+3, so m >= d2+1 and 1 <= m-d2 < m-d1 < m < m+d1 < m+d2 <= p-2.
 By Lemma 4c, c_{d1} = c_{d2} = 1, so by Lemma 2 (with d_i even) all five factorials equal m!.
 Now suppose p = 3 (mod 4) and p >= 2d2+5. Then 2 <= m-d2 and m+d2 <= p-3, so adding {1, p-2} (if eps = 1) or
 {p-1} (if eps = -1) gives at least 6 indices.
 Each common prime exceeds 2d2, and there are only finitely many pairs below any bound. So infinitely many pairs give
 infinitely many distinct primes. QED.

Proof of Theorem 3(i). Since q is odd, Lemma 1 gives (p-1-q)! = 1/q! = 1. The odd indices 1, q, p-1-q, p-2 are
 distinct (because 3 <= q <= p-4 and q != m) and all have factorial 1.
 For the even index q': if q'! = 1, then q' has factorial 1. If q'! = -1, then (p-1-q')! = -1/q'! = 1 (Lemma 1, q' even).
 Either way an even index in [2,p-3] has factorial 1, and it is distinct from the four odd ones. QED.

Proof of Theorem 3(ii). Since c_d = -1 and d is even, Lemma 2 gives (m+-d)! = -eps. As before, 1, q, p-1-q, p-2 have
 factorial 1.
 If eps = 1, add m. The five indices are distinct because 3 <= q < m < p-1-q.
 If eps = -1, add m-d and m+d. These are distinct from the other four:
  - 2 <= m-d and m+d <= p-3;
  - m-d != q by hypothesis;
  - m+d = p-1-q holds exactly when m-d = q;
  - m+d > m > q, and m-d < m < p-1-q.
 So there are six indices. QED.

Remark. Theorem 3(i) with q' = m+-d, d odd, p = 3 (mod 4), p >= 2d+3 covers primes dividing q!-1 and
 (2d-1)!!^2 - 4^d. In that case c_d = +-1, so (m+-d)! = +-1, and exactly one of the even indices m+-d lies in the
 class of 1.
Remark on conventions. If the trivial interval I_1 = {1} (index 0, 0! = 1) is allowed, every count above goes up by one;
 for example the classical tetrads already give k = 4. I follow the brief's convention.
Every step above is complete; there is no GAP inside the stated theorems. The verification script verify.py checks
 Lemma 2 for all p < 400 and Lemma 4 for even d < 200. It also checks the class contents of Theorems 1 and 2 for every
 prime below 2*10^5 that divides some A_d with even d <= 200, and Theorem 3(ii) for its instances in that range
 (for example p = 199, 619, 3659).

STILL MISSING:
- An unconditional second independent coincidence. Heuristic bookkeeping (notes.md; a guide, not a theorem) indicates
  that the structured tools give at most 4 indices from one divisibility condition without knowing the sign eps. These tools are Wilson reflection, the
  duplication identity (2j)! = 4^j j! (m+j)!/m! (which is Lemma 2), and Mordell's theorem; Gauss multiplication for
  r >= 3 only adds anchors whose values are unknown Gauss/Jacobi-sum data. So an unconditional pentad needs one of:
  (a) h(-p) = 3 (mod 4) for infinitely many p = 3 (mod 4) dividing some A_d or some q!-1; or
  (b) a simultaneous divisibility infinitely often, such as gcd(A_{d1}, A_{d2}) > 1 (Theorem 2, no shape condition),
      gcd(q!-1, q'!^2-1) > 1 (Theorem 3), or gcd(q!-1, A'_d) > 1.
  Neither (a) nor (b) is proved. The data above suggest each holds for a positive proportion of primes.
- Unboundedness of K(p) would need r independent coincidences at a single prime. No current method controls n! mod p
  well enough to give even two.
