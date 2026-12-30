VERDICT: partial

RESULT:
Throughout, M(n,k)=M(m,k)=:L with k>=2, n>=0, m>=n+k (a "solution"). The conjecture is NOT settled.
New results proved here, beyond the list in the brief:

(S) Explicit small-range lemma. No solution has m < 16000(k+1). Hence every solution has n > 5660k.
    (Explicit, all k, version of the brief's "kills n <= Ck for large k".)

(T1) Uniform line bound (all k, all n). For every pair (i,j), write (m+j)/(n+i)=u/v in lowest terms. Then
        (k-1-floor((k-1)/u)) * log m  <  log((k-1)!) + psi((u+v)(k-1)).
    Consequently u+v > (log m - 2 log(k-1))/2.0777, and
        gcd(n+i, m+j) < 4.156 (m+j)/log(m/(k-1)^2)      (when m>(k-1)^2).
    (T1') Class version (valid for all k, useful when k > sqrt m): with Nc = ceil(k/u),
        log m < log Nc + (u/(u-1))[1.03883(u+v+H_{u-2}) + log u + omega(u) log((u+v)(k-1))/(k-1)],
        so log(m/k) < 2.0777(u+v) + 2.885 log^2 u + 7.14 log u + 2.078 and
        gcd(n+i,m+j) <= (4.156+o(1))(m+j)/log(m/k)  (m/k -> infinity), uniformly in k.
    Consequently (using also T2): if a prime power q>=k exactly divides n+i (or m+j), its cofactor
    (n+i)/q (resp. (m+j)/q) exceeds log(m/(k-1)^2)/8.32: no term is a "small multiple of a prime power".

(T2) Forbidden ratios. In a solution no pair (i,j) has (m+j)/(n+i) in {2, 3/2, 5/2} or (m+j)/(n+i) >= 3.
    Corollaries:
    (a) The block (n,n+k] contains NO prime power at all (in particular no prime). Together with the
        known fact that (m,m+k] contains no prime: both blocks lie inside prime gaps.
    (b) (n,n+k] contains no number 2q, and (m,m+k] contains no number q, 2q, 3q (q a prime power >= k).
    (c) m is not in [2n+2-k, 2n+2k-1]. (The brief's observation was that a prime P>k in (n,n+k]
        forces m into exactly this window; (T2) shows the window is empty.)
    (d) gcd(n+i,m+j) <= (m+j)/4 and <= (n+i)/2 for all i,j (reduced ratio has u>=4, v>=2).
    (e) (density remark, combining (a) with a cited theorem) Huxley (1972): for theta>1/6, almost all x
        have a prime in (x, x+x^theta]. Hence for all n outside a set of density 0 there is NO solution
        (n,m,k) with k >= n^theta, theta>1/6 (any m). Under RH (Selberg) the same holds with
        k >= f(n) log^2 n for any f -> infinity. [This uses the n-block; the old m-block fact gives the
        analogous statement for the set of m, which does not directly control n.]

Comparison: the listed results give: m-block prime-free, k >= n^0.525 killed (ineffective), k<=4, k=6,
separation bounds for d=m-n. None of (S),(T1),(T2) is in the list (to the best of my knowledge; I could
not check the ~40 repos). (T2a) is a new necessary condition (n-block also prime-free); (T1) is a new
uniform-in-k structural constraint valid in the core regime k << n^0.525. They do not close the problem.

KEY IDEA:
Line lemma: if (m+j0)/(n+i0)=u/v (lowest terms) then for every (i,j), gcd(n+i,m+j) divides
v(m+j)-u(n+i) = v(j-j0)-u(i-i0), a number of size <= (u+v)(k-1), which is nonzero whenever j is not
congruent to j0 mod u. Every prime power q>=k exactly dividing a term is "shared": it divides a term of
each block exactly, hence divides such a gcd. So all "off-line" terms of the m-block are
(u+v)(k-1)-power-smooth; they fill (u-1) arithmetic progressions with about k/u terms each, and a
Legendre/Chebyshev count (product of N terms of an AP that are Y-power-smooth is <= N!*lcm(1..Y)-ish)
gives m <= C(u,v)*k with C(2,1)~190, C(3,2)~2500, C(5,2)~11000. Finally (m,m+k] must be prime-free,
which for m<16000(k+1) is impossible (Schoenfeld's prime-gap theorem + an exhaustive computer check).

PROOF:
See below (sections 0-8). Computer checks are in this folder: lemmaS.py, thm2check.py (both re-runnable,
each < 70 s). No step is left as a GAP for (S), (T1), (T2); they rely on two classical published
theorems: Rosser-Schoenfeld psi(x) < 1.03883x (x>0), and Schoenfeld 1976: for x >= 2010760 there is a
prime in (x, x(1+1/16597)].

---------------------------------------------------------------------------------------------------
0. Notation, two standard facts.
e_p := v_p(L). A prime power q=p^a is "big" if q >= k. Lambda := lcm(1..k-1) = e^{psi(k-1)}.
A := prod_{i=1}^k (n+i), B := prod_{j=1}^k (m+j). "Pair" = (i,j) in [1,k]^2.

Fact A. (m+1)/(n+k) <= e^{psi(k-1)/k} < 2.826.
 Proof. v_p(B)-v_p(A) = sum_{a>=1} (c_a(m)-c_a(n)), c_a(x) = #{t in [1,k]: p^a | x+t}. If p^a >= k then
 c_a(x) <= 1, and c_a(x)=1 iff a <= e_p (both blocks have maximal exponent e_p): these terms cancel.
 If p^a < k then c_a(x) in {floor(k/p^a), ceil(k/p^a)}. So v_p(B/A) <= #{a: p^a <= k-1} = v_p(Lambda),
 B/A <= Lambda, and (m+1)^k <= B, A <= (n+k)^k. Rosser-Schoenfeld: psi(x) < 1.03883x, e^1.03883 < 2.826.
Fact B. (m,m+k] contains no prime: a prime p there divides L=M(n,k), so p | n+i <= n+k <= m < p.

1. Lemma 1 (sharing). If p^a || m+j with p^a >= k, then a = e_p and p^a || n+i for exactly one i.
 (Symmetrically with the blocks exchanged.)
 Proof. If e_p > a, some m+l has v_p >= a+1, l != j, and p^a divides both m+j, m+l: |j-l| >= p^a >= k,
 impossible. So a = e_p, and since v_p(M(n,k)) = e_p some n+i has v_p(n+i) = e_p; it is unique
 because two multiples of p^a >= k cannot lie in a block of length k.

2. Lemma 2 (line lemma). Let (i0,j0) be a pair, (m+j0)/(n+i0) = u/v in lowest terms (so u > v >= 1,
 u >= 2). Then for every pair (i,j):  gcd(n+i, m+j) divides D(i,j) := v(j-j0) - u(i-i0).
 Proof. gcd(n+i,m+j) | v(m+j) - u(n+i) = [v(m+j0) - u(n+i0)] + D(i,j) = D(i,j).
 Note |D(i,j)| <= (u+v)(k-1), and D(i,j) != 0 for all i whenever j is not = j0 (mod u)
 (u does not divide v(j-j0)); if u is prime then moreover u does not divide D(i,j).
 More generally (any two pairs c=(i,j), c'=(i',j')): gcd_c * gcd_c' divides (n+i)(j'-j)-(m+j)(i'-i).

3. Lemma 3 (off-line smoothness). Call column j "off-line" if D(i,j) != 0 for all i. If j is off-line,
 every prime power exactly dividing m+j is <= Y := (u+v)(k-1). If u is prime and j != j0 (mod u),
 the u-part of m+j is < k.
 Proof. Let p^a || m+j. If p^a < k fine. If p^a >= k, Lemma 1 gives i with p^a | n+i, so
 p^a | gcd(n+i,m+j) | D(i,j) != 0, hence p^a <= |D| <= Y; and p != u when u is prime (u does not divide D).
 The number of on-line columns is <= floor((k-1)/u)+1 (they satisfy j = j0 mod u).

4. Counting. If every prime power exactly dividing x+j (j in a set S of indices in [1,k]) is <= Y, then
 prod_{j in S}(x+j) = prod_p p^{E_p}, E_p = sum_{a=1}^{floor(log_p Y)} #{j in S: p^a | x+j}, and
 #{j in S: p^a | x+j} <= floor((k-1)/p^a)+1 (block of length k); if S lies in one residue class mod u
 and p does not divide u, also <= floor((|S|-1)/p^a)+1 (AP with difference prime to p).
 With the first bound: E_p <= v_p((k-1)!) + floor(log_p Y), so prod_{j in S}(x+j) <= (k-1)! lcm(1..Y).

5. Proof of (S). Suppose a solution has m < 16000(k+1). By Fact B, k <= g(m)-1 where g(m) = (least
 prime > m) - m. If m >= 2010760, Schoenfeld (Math. Comp. 30 (1976)) gives a prime in
 (m, m(1+1/16597)]; as k > m/16000 - 1 >= m/16597 (valid for m >= 4.5e5) this prime lies in (m,m+k]:
 contradiction. If m < 2010760: lemmaS.py (args 16000 2010760) enumerates all 1,526,305 pairs (m,k)
 with 2 <= k <= min(m, g(m)-1), m < 16000(k+1), and for each finds every n in [0,m-k] with
 M(n,k)=M(m,k) (the largest prime factor P of L divides some n+i <= m, so all n = cP-i are tested,
 then divisibility and exact lcm are checked). Result: none (66 s). Self-test (lemmaS_selftest.py,
 allowing n <= m) recovers the trivial n=m in every single pair, so the candidate generation is sound.
 Consequence: if n <= 5660k then m+1 < 2.826(n+k) <= 15998k, contradiction; so n > 5660k.

6. Proof of (T1). Apply Lemmas 2-4 to the pair (i,j) itself, with S = off-line columns,
 |S| >= k-1-floor((k-1)/u): m^{|S|} < prod_S (m+j') <= (k-1)! e^{psi((u+v)(k-1))}. Taking logs gives
 the displayed inequality. Since u >= 2, |S| >= (k-1)/2; with log((k-1)!) <= (k-1)log(k-1) and
 psi(x) < 1.03883x: log m < 2 log(k-1) + 2.0777(u+v). As v < u, u > (u+v)/2 and
 gcd(n+i,m+j) = (m+j)/u < 2(m+j)/(u+v) < 4.156(m+j)/log(m/(k-1)^2). For a big q || n+i, Lemma 1 gives
 j with q | gcd(n+i,m+j), so (n+i)/q >= v > (u+v)/4 (ratio < 3, see 7(i)) > log(m/(k-1)^2)/8.32.

6'. Proof of (T1') (class version; meaningful also when k > sqrt(m), where (T1) is empty).
 Same pair (i,j)=(i0,j0), S = J' = {j' != j0 mod u}: u-1 residue classes (APs of difference u), each of
 size <= Nc = ceil(k/u); |S| >= N := k - Nc >= (u-1)(k-1)/u, and (u-1)(Nc-1) <= N.
 p not dividing u: per level a, count <= min(blk_a, (u-1)(floor((Nc-1)/p^a)+1))
      <= (u-1)floor((Nc-1)/p^a) + min(blk_a, u-1)  for p^a < k, and <= 1 for k <= p^a <= Y.
   Summing (identity sum_{p^a<k} min(floor((k-1)/p^a)+1, s) log p = psi(k-1) + sum_{t=1}^{s-1} psi((k-1)/t)):
   contribution <= (u-1) log((Nc-1)!) + psi(Y) + sum_{t=1}^{u-2} psi((k-1)/t).
 p | u: block bound, E_p <= v_p((k-1)!) + floor(log_p Y); sum_{p|u} <= (k-1) log u + omega(u) log Y.
 With (Nc-1)! <= Nc^{Nc-1}, (u-1)(Nc-1) <= N and psi(x) < 1.03883x:
   log m < log Nc + (u/(u-1)) [ 1.03883 (u+v+H_{u-2}) + log u + omega(u) log((u+v)(k-1))/(k-1) ].   (T1')
 Using u/(u-1) <= 2, H_{u-2} <= 1+log u, omega(u) <= log u/log 2, log((u+v)(k-1))/(k-1) <= log(2u)+0.368:
   log(m/k) < 2.0777 (u+v) + 2.885 log^2 u + 7.14 log u + 2.078.
 Hence u+v >= (1-o(1)) log(m/k)/2.0777 and gcd(n+i,m+j) = (m+j)/u < 2(m+j)/(u+v)
 <= (4.156+o(1)) (m+j)/log(m/k) as m/k -> infinity, uniformly in k.

7. Proof of (T2).
 (i) Ratio >= 3. If (m+j)/(n+i) >= 3 then m+k >= 3(n+1); with Fact A, m+k < 2.826(n+k)+k-1, so
  0.174n < 3.826k-4, n < 22k, m < 2.826*23k < 65k < 16000(k+1): contradicts (S).
 (ii) Ratios u/v in {2/1, 3/2, 5/2} (u prime). Let (i0,j0) have this ratio. J' := {j in [1,k]:
  j != j0 mod u} consists of u-1 residue classes, each of size <= Nc := ceil(k/u), and |J'| >= N := k-Nc.
  By Lemma 3 every prime power || m+j (j in J') is <= Y=(u+v)(k-1), and its u-part is < k. Counting
  (section 4) class by class:
   p != u:  E_p <= sum_{a: p^a<=Y} min( floor((k-1)/p^a)+1 , (u-1)(floor((Nc-1)/p^a)+1) );
   p = u :  only one class can consist of multiples of u, its terms are u*(h+t) (t consecutive), so
            E_u <= Nc + sum_{a=2}^{A} min( floor((k-1)/u^a)+1 , floor((Nc-1)/u^(a-1))+1 ), A=floor(log_u(k-1))
            (E_u = 0 if A = 0).
  Hence m^N < prod_{J'}(m+j) <= exp(sum_p E_p log p) =: B(k)^N, i.e. m < B(k).
  * 2 <= k < 3000: thm2check.py computes B(k) exactly: max B(k)/(k+1) = 184.3 (2/1), 1437.5 (3/2),
    4856.8 (5/2). All < 16000.
  * k >= 3000 (analytic). For p != u, min(blk, (u-1)floor(.)+(u-1)) <= (u-1)floor((Nc-1)/p^a) + min(blk,u-1),
    and sum_{p^a<k} min(floor((k-1)/p^a)+1, s) log p = psi(k-1) + sum_{t=1}^{s-1} psi((k-1)/t) (s=u-1);
    levels k <= p^a <= Y add psi(Y)-psi(k-1). With E_u log u <= (Nc + v_u((Nc-1)!)) log u + log(k-1):
      log B(k) <= T(k) := [ (u-1) log((Nc-1)!) + Nc log u + log(k-1) + 1.03883 (k-1)(u+v+H_{u-2}) ] / N,
    H_r = 1+1/2+...+1/r. Using (Nc-1)! <= e Nc^{Nc-1/2} e^{-Nc}, (u-1)Nc/N <= beta := (k+u-1)/(k-1),
    N >= (u-1)(k-1)/u:
      T(k) <= beta[log((k+u-1)/u) - 1 + log(u)/(u-1)] + u log(k-1)/((u-1)(k-1)) + 1.03883 u(u+v+H_{u-2})/(u-1)
           <= log(k+1) + c_{u,v} + 0.02   for k >= 3000,
    c_{u,v} = -log u - 1 + log(u)/(u-1) + 1.03883 u(u+v+H_{u-2})/(u-1) = 5.2330, 7.8002, 9.2634.
    So m < B(k) < (k+1) e^{c+0.02} <= 191(k+1), 2490(k+1), 10760(k+1) respectively (thm2check.py also
    prints exp(T(k))/(k+1) = 187.6 / 2436 / 10496 at k=3000, limits 187.4 / 2441 / 10544).
  In all cases m < 16000(k+1), contradicting (S). This proves (T2).

8. Corollaries.
 (a) If q = n+i is a prime power: if q < k then n < k and m < 2.826*2k, contradicting (S). If q >= k,
  Lemma 1 (blocks exchanged) gives j with q || m+j, m+j = wq, w >= 2 (m+j > n+k >= q): the reduced ratio
  is w/1, which is 2 or >= 3 - excluded by (T2).
 (b) n+i = 2q (q odd prime power >= k): q || m+j = wq with w >= 3; ratio w/2 is 3/2, 2, 5/2 or >= 3:
  excluded. m+j = wq with w in {1,2,3}, q >= k, q || m+j: q || n+i = w'q with w' < w, ratio
  2, 3 or 3/2: excluded (w=1 impossible). (If q < k then m < 3k, contradicting (S).)
 (c) If m is in [2n+2-k, 2n+2k-1], the intervals [m+1,m+k] and [2n+2,2n+2k] overlap and the overlap
  contains an even number 2(n+i): a pair with ratio exactly 2, excluded.
 (d) u in {2,3} would give ratio 2, 3 or 3/2; v = 1 would give ratio >= 4 > 3. So u >= 4, v >= 2.

STILL MISSING:
 - The conjecture itself. The remaining obstruction is the "spread" configuration: every term splits
   into >= 2 big factors that go to different terms of the other block (all pairwise gcds about
   sqrt(n), any two satisfying gcd_c*gcd_c' | (n+i)(j'-j)-(m+j)(i'-i)). The line/counting method only
   kills pairs with large gcd (reduced ratio with u = O(log(m/k))); it cannot reach the generic case.
 - Extending (T2) to more ratios (4/3, 5/3, 5/4, ...) is routine but needs Lemma (S) with C ~ 6e4
   (Ramare-Saouter + maximal prime gap tables + a sieve to ~1e9); not done.
 - For fixed k (e.g. k=5), (T1) is weaker than Runge/Thue bounds; it does not settle any new k.
 - Novelty is relative to the brief's list only; I could not check the repositories.
