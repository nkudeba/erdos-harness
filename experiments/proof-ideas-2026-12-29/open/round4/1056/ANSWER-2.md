VERDICT: partial

RESULT:
The target is NOT reached. I did not prove that K(p) >= 5 for infinitely many p, by counting or any
other way. What I did prove is a weak but unconditional counting statement about coincident PAIRS,
in the 1 <= n <= p-1 convention:

Theorem 1. For l >= 2 let g_l(x) = (x+1)(x+2)...(x+l) - 1 in Z[x], and for a prime p let
  C_l(p)   = #{ m : 1 <= m, m+l <= p-1, m! = (m+l)! (mod p) },
  Pairs(p) = #{ (m,n) : 1 <= m < n <= p-1, m! = n! (mod p) } = sum_u binom(k_u(p), 2),
where k_u(p) is the size of the class of u.
 (a) If p > l+1 and p does not divide l! - 1, then C_l(p) = #{x in F_p : g_l(x) = 0}.
 (b) (1/pi(X)) * sum_{p<=X} C_l(p) -> r_l, the number of distinct irreducible factors of g_l over Q.
     A computer check (sympy factor_list) gives: g_l is irreducible with nonzero discriminant for
     2 <= l <= 18, so r_l = 1 there.
 (c) For every L >= 2: liminf_X (1/pi(X)) * sum_{p<=X} Pairs(p) >= sum_{l=2}^{L} r_l >= L-1.
     So the mean number of coincident pairs per prime is unbounded.
 (d) For every M, the primes p with Pairs(p) >= M contain a set of positive natural density.

Unconditional inputs: Landau's prime ideal theorem (or the Frobenius density theorem) for (b) and
(c), and the Chebotarev density theorem for (d). No GRH is used. The values r_l = 1 for l <= 18 are
computer-checked but are not needed for (c) or (d); r_l >= 1 suffices.

How it compares with what is known:
 - Known: the upper-bound averages (Rusakiewicz) and the gap-2 collisions for p = +-1 (mod 5).
 - Theorem 1 is the general lower-bound counterpart for pairs: mean -> infinity, and positive density
   for at least M pairs.
 - It says nothing about classes of size >= 3. It is far weaker than the target and does not improve
   on the known "K(p) >= 4 infinitely often" (Theorem A).

KEY IDEA:
A coincidence at a fixed gap l is the same thing as a root of the fixed polynomial g_l mod p. No root
can "fall off the end": if m+l >= p, the product (m+1)...(m+l) contains the factor p, so g_l(m) = -1.
So bounded-gap coincidences are counted exactly by the roots of fixed integer polynomials, and the
prime ideal theorem and Chebotarev apply. Distinct gaps give distinct pairs.

PROOF:
(a) Let p > l+1 and 0 <= m <= p-1.
  - If m+l >= p, some factor m+j (1 <= j <= l) equals p, so g_l(m) = -1 (mod p), which is not 0.
    Every root m in [0,p-1] of g_l mod p therefore has m+l <= p-1.
  - For such m, m! is a unit mod p and (m+l)! = m! * (m+1)...(m+l). So m! = (m+l)! (mod p) iff
    g_l(m) = 0 (mod p).
  - Finally, m = 0 is a root iff p | l! - 1, and that case is excluded. Hence C_l(p) equals the
    number of roots of g_l in F_p.
(b) g_l is monic of degree l. Write its distinct monic irreducible factors over Q as f_1, ..., f_r
  (r = r_l).
  - Let E be the finite set of primes dividing some disc(f_i), some Res(f_i, f_j) with i != j,
    l! - 1, or a number <= l+1.
  - For p not in E, the roots of g_l mod p are the disjoint union of the roots of the f_i mod p, and
    each of these is simple.
  - For irreducible f and alpha a root of f, Dedekind–Kummer shows: for all but finitely many p, the
    number of roots of f mod p equals the number of degree-1 prime ideals of Q(alpha) above p.
  - By Landau's prime ideal theorem, the number of prime ideals of norm <= X is ~ X/log X. Ideals of
    degree >= 2 number O(deg(f) * sqrt(X)). So sum_{p<=X} #{roots of f mod p} ~ pi(X).
  - Summing over i = 1..r and using (a) gives (b).
(c) A pair counted in C_l(p) has gap n-m = l, so pairs counted for different l are different. Hence
  Pairs(p) >= sum_{l=2}^{L} C_l(p) for p > L+1. Average over p <= X and apply (b) with r_l >= 1, since
  deg g_l = l >= 1.
(d) Let K be the splitting field of prod_{l=2}^{L} g_l, with L = M+1.
  - By Chebotarev, the primes that split completely in K have natural density 1/[K:Q] > 0.
  - Take such a p with p > L+1, p not dividing prod_{l<=L}(l!-1), and p outside the finite set of
    primes dividing the discriminants of the irreducible factors of the g_l. Then every irreducible
    factor of every g_l splits into distinct linear factors mod p, so C_l(p) >= 1 for 2 <= l <= L
    by (a).
  - So Pairs(p) >= L-1 = M. (For L <= 18 the discriminants are nonzero, which gives the stronger
    Pairs(p) >= sum_{l=2}^{L} l.)
Numerical sanity check of (b): over the 615 primes in [1000, 6000], the mean of C_l(p) is
0.995, 0.980, 0.972, 1.005 and 0.982 for l = 2, ..., 6 (script gap_check.py).
No GAP in Theorem 1.

STILL MISSING (for the actual target K(p) >= 5 infinitely often):
1. Bounded-window counting cannot reach classes of size 3.
   - A 3-class inside a window needs a common root of g_a(x) and g_b(x+a) mod p. Unless these share
     a factor over Q, that happens only for the finitely many p dividing the resultant (compare the
     adjacent-block resultant obstruction listed in the brief).
   - Long-range coincidences are not polynomial conditions, so they are invisible to the methods
     above.
   - So positive-proportion counting of this type stops at pairs. I could not even prove
     K(p) >= 3 for a positive proportion of primes.
2. Every known route to K(p) >= 5 needs one of two inputs, and I could prove neither.
   (i) Sign control in Theorem A. One needs infinitely many prime factors p = 3 (mod 4) of the
       numbers N_d = (2d-1)!! - 2^d (d = 6 mod 12) with ((p-1)/2)! = +1, i.e. h(-p) = 3 (mod 4).
       - By reduction theory, h(-p) = 1 + 2N(p) with N(p) = #{(a,b,c) : 0 < b < a < c, 4ac - b^2 = p}.
         So ((p-1)/2)! = (-1)^(N(p)+1) (mod p); this is checked for all 398 primes p = 3 mod 4 with
         7 <= p < 6000 (mordell_parity.py).
       - Thus the missing step is a parity ("spin") statement for N(p) on the sparse set of prime
         divisors of the N_d. It is not a congruence condition on p, so Chebotarev and sieve inputs
         do not reach it.
   (ii) Two independent relations at one prime. For example, take d = 2 (mod 4), l even and a prime
       p >= 2d+2l+3 dividing both N_d and G_l(d) = (2d+1)(2d+3)...(2d+2l-1) - 2^l.
       - Then {h-d-l, h-d, h, h+d, h+d+l} share the factorial ((p-1)/2)!, so K(p) >= 5 whatever the
         sign.
       - Heuristically this happens infinitely often (the expected count grows like log log). But no
         known theorem forces a factorial-type number and a polynomial value to share a large prime.
3. Per-prime character sums or moments cannot work.
   - K(p) >= 5 follows if some coset of a subgroup H of F_p^* holds more than 4|H| of the values n!.
   - Heuristically this fails for every large p: the factorial walk equidistributes, and the
     classes look Poisson. So any proof must find rare structured primes, not use bulk statistics.
