VERDICT: partial

RESULT:
The problem (unboundedness of K) is NOT settled, and neither is unconditional infinitude of pentads.
Proved below:
- Thm A: a seed reduction that ignores signs and parities.
- Thm C: exact counts for the values +1 and -1, which pin down exactly where h(-p) enters.
- Thms B2, B3: two unconditional infinite families read off the "midpoint cluster".
Thm C(i), "one seed gives at most a pentad, and only if h(-p) = 3 mod 4", overlaps with the known conditional
pentad and "limitative" results. Thm A, Thm C(ii) (the sign-free two-seed routes, including pentads at the
value -1), B2 and B3 are not in the brief's list. To our knowledge, B3 is the first unconditional infinite family of
primes p = 1 (mod 4) with a factorial residue taken at least 3 times. Constructions from the zero side
do not achieve this. Prime factors of q! -+ 1 need not be = 1 (mod 4). Prime factors of q!^2 + 1 are
= 1 (mod 4), but they give a residue taken 3 times only under an extra sign condition (q! = +((p-1)/2)! rather than -).

Notation. p >= 7 is prime, f(n) = n! mod p, m = (p-1)/2, H = m! mod p.
N_u = #{1 <= n <= p-1 : n! = u (mod p)} and K*(p) = max_u N_u.
k nontrivial consecutive intervals with all products = 1 (mod p) <=> k+1 positions in [1,p-1] with equal f.
(If the singleton interval {1} is allowed, position 0 joins the class of 1, which adds one interval when
the value is 1.) A "seed" is an n with 2 <= n <= m-1 and f(n)^2 = 1. Let s(p) = #seeds, and split the seeds as
o+ = #{odd seeds, f=+1}, o- = #{odd seeds, f=-1}, e = #{even seeds}.

Theorem A (sign-free seed reduction). N_1 + N_{-1} = 3 + [p = 3 mod 4] + 2 s(p), so
K*(p) >= max(N_1, N_{-1}) >= s(p) + 2.
In particular: if some prime p divides n!^2 - 1 for three distinct n in [2, (p-3)/2], then K*(p) >= 5
(a pentad, i.e. 4 intervals). This holds for any signs, parities and value of h(-p). If for every k some prime p
divides n!^2 - 1 for k distinct n in [2, (p-3)/2], then K is unbounded. For p = 1 mod 4 one also has
K*(p) >= t(p) + 1, where t(p) = #{2 <= n <= m-1 : n!^2 = -1}.

Theorem C (exact bookkeeping; where the class number enters).
 p = 3 mod 4: N_1 = 2 + [H=1] + 2o+ + e,  N_{-1} = 1 + [H=-1] + 2o- + e.
 p = 1 mod 4: N_1 = 2 + 2o+ + e,          N_{-1} = 1 + 2o- + e.
Consequences:
 (i) If s(p) <= 1 then max(N_1,N_{-1}) <= 5. Equality holds iff p = 3 mod 4, the seed is odd with value +1,
     and H = +1 (equivalently h(-p) = 3 mod 4, by Mordell). For p = 1 mod 4 the maximum is 4.
 (ii) If s(p) = 2, the seed types {o+,o+}, {o-,o-} and {o+,e} always give max(N_1,N_{-1}) >= 5.
     For p = 3 mod 4: {o+,o-} and {e,e} give >= 5 iff H = +1, and {o-,e} iff H = -1.
     For p = 1 mod 4: these last three types give at most 4.
 So, besides the known hexad route gcd(q1!-1,q2!-1), a pentad also follows, with no class-number condition,
 from either of the following:
 - a common prime factor p >= 2max(q1,q2)+3 of q1!+1 and q2!+1, with q1 != q2 both odd. This gives a pentad
   at the value -1.
 - a common prime factor p >= 2max(q,n)+3 of q!-1 and n!^2-1, with q odd and n even.

Theorem B1 (midpoint formula). For 0 <= j <= m: f(m+j) = H c_j and f(m-j) = (-1)^j H / c_j, where
c_j = (2j-1)!!/2^j (a p-adic unit for j <= m).

Theorem B2 (midpoint tetrads, p = 3 mod 4, unconditional). Let a = 6 (mod 12) and M_a = (2a-1)!! - 2^a.
Then M_a has a prime factor p = 3 (mod 4), and every prime factor p = 3 (mod 4) of M_a satisfies p >= 2a+5.
For every such p, n! = ((p-1)/2)! (mod p) holds at n = m-a, m, m+a, and also at n = p-1 if H = -1
(h(-p) = 1 mod 4), or at n = 1, p-2 if H = +1 (h(-p) = 3 mod 4; then K*(p) >= 5).
So infinitely many primes have the midpoint residue ((p-1)/2)! repeated at least 4 times. In tetrads,
by contrast, the midpoint joins only when h(-p) = 3 mod 4.

Theorem B3 (p = 1 mod 4, unconditional). Let a = 3 (mod 6) and N_a = ((2a-1)!!)^2 + 4^a. Every prime
factor p of N_a satisfies p = 1 (mod 4) and p >= 2a+5, and f(m-a) = f(m+a) = delta in {+1,-1}.
Hence the value delta is taken at {1, m-a, m+a, p-2} (delta = +1, so K* >= 4) or at
{m-a, m+a, p-1} (delta = -1). So K*(p) >= 3 for infinitely many p = 1 (mod 4).
(Makowski's example is exactly a = 3: N_3 = 289 = 17^2, m = 8, positions 1, 5, 11, 15.)

KEY IDEA:
Only two clusters of positions have computable factorial residues for every p: those near 0 (and,
by Wilson reflection, near p-1), and those near the midpoint, where ((p-1)/2 + j)! = H Gamma(j+1/2)/Gamma(1/2).
The reflection n!(p-1-n)! = (-1)^{n+1} maps the set {+1,-1} to itself. So the positions where n!^2 = 1
come in reflection pairs. Pigeonholing the two signs gives K* >= s+2 with no sign, parity or class-number
condition, and the exact count of each sign (Thm C) shows that the class number enters only through
the single position (p-1)/2. Reading the midpoint cluster through divisibility turns "c_a = +-1" into
p | (2a-1)!! -+ 2^a or p | ((2a-1)!!)^2 + 4^a. These are explicit numbers whose shape (residue mod 4,
sum of two coprime squares, no prime factors below 2a) forces suitable prime factors to exist.

PROOF:
Throughout, p >= 7 and all congruences are mod p.

Lemma 1 (Wilson, reflection). (p-2)! = 1, (p-1)! = -1, and n!(p-1-n)! = (-1)^{n+1} for 0 <= n <= p-1.
Proof. (p-1)! = n! * prod_{j=1}^{p-1-n} (p-j) = n! (-1)^{p-1-n} (p-1-n)!. With Wilson this gives
n!(p-1-n)! = -(-1)^{p-1-n} = (-1)^{n+1}, since p is odd. Then (p-2)! = (p-1)!/(p-1) = 1. []
Taking n = m gives H^2 = (-1)^{m+1}: H = +-1 if p = 3 mod 4 (m odd), and H^2 = -1 if p = 1 mod 4.
For p = 3 mod 4 and p > 3, Mordell's theorem gives H = (-1)^{(h(-p)+1)/2}. This is quoted only to
translate H = +-1 into class numbers. Nothing unconditional below depends on it.

Lemma 2 (behaviour of a seed). Let 2 <= n <= m-1 with f(n) = eps in {+1,-1}. Then p-1-n lies in
[m+1, p-3] and f(p-1-n) = (-1)^{n+1} eps. So an odd n gives two positions of value eps, and an even n
gives one position of value +1 and one of value -1.
Proof. By Lemma 1, f(p-1-n) = (-1)^{n+1}/eps = (-1)^{n+1} eps. []

Proof of Theorem C. The positions with f = +-1 are the following.
- n = 1 and n = p-2, both with value +1 (Lemma 1); n = p-1, with value -1.
- n = m, with value H in {+1,-1} if p = 3 mod 4. If p = 1 mod 4 then H^2 = -1, so m is not such a position.
- The remaining positions lie in [2, m-1] or [m+1, p-3]. The map n -> p-1-n is a bijection between
  these two ranges, and it preserves f^2 = 1, because f(p-1-n)^2 = 1/f(n)^2 by Lemma 1. So these
  positions are exactly the seeds together with their reflections, and Lemma 2 says which value each gets.
These sets are pairwise disjoint, because 1 < m < p-2 < p-1 and 2 <= seeds <= m-1. Adding up gives the
formulas. The consequences are a finite case check:
s = 1 with p = 3 mod 4: (o+,o-,e) = (1,0,0) gives N_1 = 4+[H=1], N_{-1} <= 2; (0,1,0) gives N_1 <= 3,
N_{-1} <= 4; (0,0,1) gives N_1 <= 4, N_{-1} <= 3. s = 1 with p = 1 mod 4: N_1 <= 4, N_{-1} <= 3.
s = 0: N_1 <= 3, N_{-1} <= 2. For s = 2 with p = 3 mod 4: (2,0,0) gives N_1 >= 6; (0,2,0) gives N_{-1} >= 5;
(1,0,1) gives N_1 = 5+[H=1]; (1,1,0) gives N_1 = 4+[H=1], N_{-1} = 3+[H=-1]; (0,0,2) gives the same as (1,1,0);
(0,1,1) gives N_1 = 3+[H=1], N_{-1} = 4+[H=-1]. For s = 2 with p = 1 mod 4: (2,0,0) gives 6, (0,2,0) gives
N_{-1} = 5, (1,0,1) gives N_1 = 5, and the other three types give at most 4.
(These formulas were checked by brute force for every prime 7 <= p < 15000: script bookkeep.py, no mismatch.) []

Proof of Theorem A. By the formulas above, N_1 + N_{-1} = 3 + [p = 3 mod 4] + 2(o+ + o- + e)
= 3 + [p = 3 mod 4] + 2s. Hence max(N_1, N_{-1}) >= ceil((3+2s)/2) = s+2. A pentad needs K* >= 5, so s >= 3
suffices. For t(p): the positions with f^2 = -1 (possible only when p = 1 mod 4) are m together with the
pairs {n, p-1-n}, n in [2, m-1], because f(p-1-n)^2 = 1/f(n)^2 = -1. Positions 1, p-2 and p-1 have f^2 = 1.
So N_H + N_{-H} = 1 + 2t, and max(N_H, N_{-H}) >= t+1. []

Proof of Theorem B1. 2m = p-1 = -1, so m+i = i - 1/2 (mod p). For 0 <= j <= m,
f(m+j) = H prod_{i=1}^{j} (m+i) = H prod_{i=1}^{j} (2i-1)/2 = H c_j. Also
f(m-j) = H / prod_{i=0}^{j-1} (m-i), and m-i = -(2i+1)/2, so the product is (-1)^j c_j. Every factor
2i-1 <= 2m-1 = p-2 is prime to p, so c_j is a unit. (Checked for every p < 6000: verify_struct.py.) []

Proof of Theorem B2. Write a = 6 (mod 12), so a is even, a/2 is odd, and 3 | a.
(1) M_a > 0, because (2a-1)!! >= 1*3*5*7^{a-3} > 2^a for a >= 6. M_a is odd.
(2) M_a = 3 (mod 4): among 1, 3, ..., 2a-1 exactly a/2 factors are = 3 (mod 4), and a/2 is odd, so
    (2a-1)!! = 3 (mod 4). Also 4 | 2^a. Hence M_a has a prime factor p = 3 (mod 4).
(3) Every prime factor l of M_a satisfies l >= 2a+1: if l <= 2a-1 then l | (2a-1)!! (l is odd), so l | 2^a,
    which is impossible. For p = 3 (mod 4), p != 2a+1 because 2a+1 = 1 (mod 4), and p != 2a+3 because
    2a+3 = 3(2a/3 + 1) is composite. So p >= 2a+5, i.e. m >= a+2.
(4) For such p, (2a-1)!! = 2^a gives c_a = 1. By B1 (a <= m), f(m+a) = H and f(m-a) = (-1)^a H = H.
    The positions m-a, m, m+a lie in [2, p-3] and are distinct, since m-a >= 2 and m+a <= p-3.
    If H = -1, they share the value -1 with p-1. If H = +1, they share the value 1 with 1 and p-2,
    giving 5 distinct positions. This is the case h(-p) = 3 mod 4 by Mordell.
(5) Since p >= 2a+5 and a is unbounded, infinitely many distinct primes occur.
(Examples: a = 6, M_6 = 10331 is prime, H = +1, and the class of 1 has 6 elements; a = 54, p = 1867,
H = -1, and the class of -1 is exactly {m-54, m, m+54, p-1}. See families.py.) []

Proof of Theorem B3. Write a = 3 (mod 6): a is odd and 3 | a.
(1) gcd((2a-1)!!, 2^a) = 1, so every odd prime dividing N_a = x^2 + y^2 (gcd(x,y) = 1) is = 1 (mod 4).
    N_a is odd and N_a > 1.
(2) Every prime factor l satisfies l >= 2a+1, by the argument in B2(3). Moreover l != 2a+1, because 2a+1 = 3 (mod 4)
    since a is odd, and l != 2a+3, because 3 | 2a+3 and 2a+3 > 3. So every prime factor p is = 1 (mod 4) and
    p >= 2a+5.
(3) For such p: c_a^2 = (2a-1)!!^2 / 4^a = -1, and H^2 = -1 (Lemma 1, m even). By B1,
    f(m+a) = H c_a with (H c_a)^2 = 1, so f(m+a) = delta in {+1,-1}. Also
    f(m-a) = (-1)^a H / c_a = -H(-c_a) = H c_a = delta, using 1/c_a = -c_a. The positions m-a, m+a lie in
    [2, p-3]. If delta = +1, the value 1 is taken at {1, m-a, m+a, p-2}. If delta = -1, the value -1 is
    taken at {m-a, m+a, p-1}. Either way K*(p) >= 3, and p -> infinity as a -> infinity. []
(Examples, families.py: a = 3, p = 17, delta = +1 (Makowski); a = 9, p = 91381, delta = -1; a = 15,
p = 233 and p = 1213, delta = +1; a = 27, p = 401, delta = -1.)

Remark (why the families do not give pentads unconditionally). Fix p = 3 (mod 4). Substituting n = m-a
shows that "c_a = +1 for some even a in [2, m-2]" is the same statement as "some odd n in [3, m-2] has n! = H".
So per prime, midpoint seeds are just seeds viewed from the other end. Brute force for p < 6000 confirms the
resulting equivalences: if H = +1, a midpoint seed with c_a = +1 exists iff an odd seed with n! = 1 exists; if
H = -1, it exists iff an odd seed with n! = -1 exists (verify_struct.py; the counts agree exactly). Also, for
p = 3 mod 4 with H = -1, B1 gives two coincidences for free: f(2) = f(m-1) = 2 and f(p-3) = f(m+1) = -1/2.
Erdos's example 2! = 4! = 7! (mod 11) contains the first of these. Every construction in
which the prime comes from one divisibility (p | q!-1, p | M_a, p | N_a, ...) produces s(p) >= 1. By
Thm C(i), such a prime is a pentad at +-1 only if the seed is odd with value +1 and h(-p) = 3 mod 4.
For p = 1 mod 4 one seed never gives a pentad. This is a statement about counting, not a full
impossibility theorem.

STILL MISSING:
- Unboundedness of K(p). By Thm A it would follow if, for every k, some prime p divided n!^2 - 1 for k distinct
  n in [2, (p-3)/2]. We know of no method that makes even two such numbers share a large prime factor
  infinitely often.
- Infinitely many pentads unconditionally. By Thm C one needs either (a) h(-p) = 3 (mod 4) for infinitely many
  primes in some one-seed family (tetrads, or B2), or (b) a second seed: three seeds of any kind, or two of type
  {o+,o+}, {o-,o-} or {o+,e}, i.e. large common primes of q1!-1 and q2!-1, or of q1!+1 and q2!+1, or of
  q!-1 and n!^2-1. In data, H(p) is balanced in every class p mod 16 (p < 20000), so congruences on p do not
  visibly control it. Inside the B2-type primes (p < 45000, 564 seeds) H = +1 in 49.5% of cases, with no
  Legendre-symbol formula among simple candidates. On the p = 1 mod 4 side, H mod a Gaussian prime is
  balanced in b mod 16 (h_mod.py, hunt.py, h_gauss.py). A product-over-prime-factors pattern seen for small a
  broke at a = 26 (recip.py).
- Infinitely many p = 1 (mod 4) with K*(p) >= 4. In family B3 this is exactly the spin delta = +1, i.e. whether
  ((p-1)/2)! = i modulo the Gaussian prime dividing (2a-1)!! + 2^a i. This is not proved.
