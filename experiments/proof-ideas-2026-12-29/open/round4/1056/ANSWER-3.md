VERDICT: unsure

RESULT:
I did not reach the target. I have no unconditional proof that infinitely many p have K(p) >= 5, no proof that K(p) >= 6 infinitely often, and no proof that K is unbounded. Below, K(p) counts indices n in [1, p-1].

What I did prove is conditional: clean reductions of the target to statements about common divisors. They are close in spirit to known reductions. The r-fold form of Theorem 1 is essentially the route that Puniru's research note proposes as the next step ("one prime dividing E_b for arbitrarily many even b"). So treat these as small sharpenings, not a breakthrough.

Notation: W_d = (2d-1)!! and N_d = W_d - 2^d. For a prime p, h = (p-1)/2 and F_n = n! mod p.

Theorem 1 (midpoint gcd reduction).
- Let s < t be even positive integers, and let p be any prime dividing gcd(N_s, N_t).
- Then p >= 2t+3, and the indices h-t < h-s < h < h+s < h+t all lie in [1, p-2] and share the factorial value u = h!.
- Hence K(p) >= 5 for every such p, whatever the sign or class number.
- If p ≡ 3 (mod 4) and p > 2t+3, then K(p) >= 6: the class gets 7 elements if h! = 1 and 6 if h! = -1.
- Conversely, if a prime p has two even shifts 0 < d1 < d2 <= h-1 with (h+d1)! ≡ (h+d2)! ≡ h!, then p divides gcd(N_{d1}, N_{d2}).
- Corollary: if gcd(N_s, N_t) > 1 for infinitely many pairs of even s < t, then infinitely many distinct primes have K(p) >= 5.
- What is new compared with the known reduction: no size condition on the common prime factor is needed (gcd > 1 is enough), and the conclusion does not depend on the Mordell sign h! = +-1.

Theorem 1' (r-fold form).
- If a prime p divides N_d for every d in a set D of r even positive integers, then K(p) >= 2r+1.
- So K is unbounded if, for every r, some prime divides r of the numbers N_d with d even.

Theorem 2 (Gaussian orientation, odd shifts).
- Let s < t be odd, and let π be a Gaussian prime dividing both W_s + i·2^s and W_t + i·2^t in Z[i]. Put p = N(π) and assume p ≠ 2t+3.
- Then p ≡ 1 (mod 4), and the indices h±s, h±t share a value δ in {+1, -1}.
- Together with {1, p-2} (if δ = 1) or {p-1} (if δ = -1), this gives K(p) >= 5.
- The point: the integer condition gcd(U_s, U_t) > 1, with U_b = W_b^2 + 4^b, is not enough. The two relations must use the same Gaussian prime ("same orientation"). Otherwise the two pairs can land at opposite signs and only K >= 4 follows.

Unconditional inputs used: only Wilson's theorem, the midpoint formulas below, and unique factorisation in Z and Z[i]. No unproved hypothesis is used inside the proofs. The hypotheses are the gcd conditions in the statements.

KEY IDEA:
Near h = (p-1)/2 the factorials are F_{h±d} = h!·(W_d/2^d)^{±1}·(sign). So one relation W_d ≡ 2^d (mod p) puts two indices into the class of h! at once.
A single relation caps out at a pentad, and only when h! = +1, which is a class-number condition on p. Two relations at the same prime give at least 5 points with no sign condition.
The parity argument in Lemma 1(b) rules out the one bad small common prime, p = 2t+1, so "gcd > 1" already gives a usable prime.
For odd shifts the right object is a common Gaussian prime. It fixes the square root of -1 consistently for both relations, so both pairs land at the same value δ.

PROOF:

Lemma 1 (prime factors of N_t). Let t >= 1 and p | N_t.
(a) p >= 2t+1. N_t is odd, so p ≠ 2. Every odd prime q <= 2t-1 divides W_t, so N_t ≡ -2^t ≢ 0 (mod q).
(b) If t is even, then p ≠ 2t+1. Suppose p = 2t+1, so h = t.
  - The numbers p-(2j-1), for j = 1..h, are exactly the even numbers 2, 4, ..., 2h. So W_h ≡ (-1)^h·2^h·h! = 2^h·h! (mod p), since h is even.
  - So p | N_h forces h! ≡ 1.
  - But (p-1)! = Π_{j=1}^{h} j(p-j) ≡ (-1)^h (h!)^2 = (h!)^2, and by Wilson this is ≡ -1. Then 1 ≡ -1 (mod p), which is impossible.
(c) So for even t, every prime factor of N_t is at least 2t+3: it is odd, at least 2t+1, and not 2t+1.

Lemma 2 (midpoint formulas). Let p be an odd prime, h = (p-1)/2 and 0 <= d <= h. Then
  (h+d)! ≡ h!·W_d/2^d   and   (h-d)! ≡ (-1)^d·h!·2^d/W_d   (mod p).
Proof.
- Since 2h ≡ -1, we have h + j ≡ (2j-1)/2 and h - j ≡ -(2j+1)/2 (mod p).
- Then (h+d)!/h! = Π_{j=1}^{d}(h+j) ≡ W_d/2^d, and h!/(h-d)! = Π_{j=0}^{d-1}(h-j) ≡ (-1)^d·W_d/2^d.
- W_d is a unit mod p, because 2d-1 <= p-2.

Lemma 3 (values at ±1). 1! = 1, (p-2)! ≡ 1 and (p-1)! ≡ -1. Also (h!)^2 ≡ (-1)^{h+1}, so h! = ±1 if p ≡ 3 (mod 4) and (h!)^2 = -1 if p ≡ 1 (mod 4).
Proof: Wilson's theorem and the identity (p-1)! ≡ (-1)^h (h!)^2 from Lemma 1(b).

Proof of Theorem 1.
- By Lemma 1(c), p >= 2t+3, so h >= t+1. Hence h-t >= 1, h+t <= p-2, and the five indices are distinct.
- For d in {s, t}, d is even and d <= h-1, and W_d ≡ 2^d. Lemma 2 then gives (h±d)! ≡ h!. So the class of u = h! has at least 5 elements.
- Let p ≡ 3 (mod 4), so u = ±1 by Lemma 3.
  - If u = 1, the indices 1 and p-2 join the class. They are new unless h-t = 1, that is p = 2t+3. So the class has 7 elements, or 5 when p = 2t+3.
  - If u = -1, the index p-1 joins (h+t <= p-2), giving 6. Note that p = 2t+3 forces u = (h-t)! = 1! = 1.
- Converse: by Lemma 2, (h+d)! ≡ h! is equivalent to W_d ≡ 2^d (mod p), since 2^d and h! are units.
- Corollary: if p | N_d then d <= h. Otherwise p <= 2d-1, so p | W_d and N_d ≡ -2^d ≢ 0. So a fixed prime serves only finitely many pairs, and infinitely many pairs give infinitely many primes.

Proof of Theorem 1'. Lemma 1(c) applied to max D gives h >= max D + 1. Lemma 2 then puts {h} ∪ {h ± d : d in D} (2r+1 distinct indices in [1, p-2]) into the class of h!.

Proof of Theorem 2.
- The rational prime under π is not 2: W_s + i2^s has odd norm W_s^2 + 4^s. It is not an inert prime q ≡ 3 (mod 4): q would divide both W_s and 2^s.
- So p = N(π) ≡ 1 (mod 4), and Z[i]/π ≅ F_p. Let ι be the image of i, so ι^2 = -1.
- In F_p we get W_s/2^s ≡ W_t/2^t ≡ -ι.
- Every prime factor of W_s^2 + 4^s exceeds 2s-1, so p >= 2t+1. Also p ≠ 2t+1: then h = t would be odd, but h is even because p ≡ 1 (mod 4). With the hypothesis p ≠ 2t+3, we get p >= 2t+5, so h-t >= 2 and h+t <= p-3.
- By Lemma 2, for d in {s, t} (both odd): (h+d)! ≡ h!(-ι) and (h-d)! ≡ -h!/(-ι) = h!/ι = -ι·h!.
- So all four indices h±s, h±t carry the value δ = -ι·h!. Since h! = ±ι by Lemma 3, δ = ±1.
- Lemma 3 then adds {1, p-2} when δ = 1, or {p-1} when δ = -1, giving at least 5 distinct indices.

Computation actually run, as evidence only.
- search_alg.py: for all block lengths 2 <= L1, L2 <= 18, the polynomials (x+1)···(x+L1) - 1 and (x+L1+1)···(x+L1+L2) - 1 have no common factor over Q.
- So no algebraic number θ (at these lengths) makes two consecutive blocks of shifts multiply to exactly 1. Such a θ would have given 3-element classes, at a free value, for a positive density of primes, by Chebotarev.
- The pairwise gcd scan of N_s, N_t (gcd_scan.py) is written but was not run: the tool environment blocked further script execution. No numerical claim about it is made.

STILL MISSING:
1. An unconditional source of two independent relations at one prime. The natural cases are:
   - a prime dividing gcd(N_s, N_t) for infinitely many even pairs (Theorem 1);
   - a common Gaussian prime as in Theorem 2;
   - gcd(q1!-1, q2!-1) beyond q2.
   I found no structural identity that forces such common factors.
2. Alternatively, control of the Mordell sign h! = +1, that is h(-p) ≡ 3 (mod 4), for some prime factor p ≡ 3 (mod 4) of N_d. That would give pentads from one relation.
3. Why both seem hard (guidance only, not a claimed theorem):
   - The relations that pass to every prime factor of an explicit integer are rational relations among small integers. Each one costs one divisibility, and a second divisibility at the same prime is a gcd problem.
   - The data that would save a relation (h!, Gauss and Jacobi sum values at (p-1)/k) are intrinsic to p and do not pass to prime factors.
   - Polynomial families of primes (Bunyakovsky-type) give no forced coincidences either, since exact coincidences would need unit identities that do not occur (cf. the search above).
4. For unboundedness, the analogous missing input is a prime dividing r of the N_d for every r (Theorem 1').
