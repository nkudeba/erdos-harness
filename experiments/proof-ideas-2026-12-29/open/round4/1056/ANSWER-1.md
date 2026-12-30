VERDICT: partial

Convention used throughout: K(p) = max over residues u of #{n : 1 <= n <= p-1, n! = u (mod p)}. This is the
convention of the earlier rounds: a pentad has 5 elements, and Theorem A gives K(p) >= 4 unconditionally.
Notation: p >= 5 prime, h = (p-1)/2, F_n = n! mod p, sigma = F_h (so sigma^2 = (-1)^(h+1)),
T_t = prod_{i=1}^t (2i-1)/2 mod p for 0 <= t <= h. "class(u)" means {1 <= n <= p-1 : F_n = u}.

RESULT:
What is NOT obtained: I did not prove, unconditionally, that infinitely many p have K(p) >= 5, >= 6, or
unbounded K(p). No new unconditional existence statement (infinitely many primes with some property)
was reached. The results below are exact implications and one inequality; they do not by themselves
produce primes.

What is proved:
(1) Theorem 1 (duplication chains on actual primes). Let x >= 2 be even, r >= 1, with 2^r x <= p-1, and
    suppose 4^x = 1 (mod p). Then for each 0 <= j < r the four statements
    F_{2^{j+1}x} = F_{2^j x},  T_{2^j x} = 1,  F_{h+2^j x} = sigma,  F_{h-2^j x} = sigma
    are equivalent. So a duplication chain F_x = F_{2x} = ... = F_{2^r x} exists exactly when the r pairs
    h +- 2^j x lie in class(sigma).
(2) Corollary 2 (the 3R count, realized on actual primes). Let p = 3 (mod 4) and 2^r x <= p-5. Suppose the
    R = r+2 congruences
    4^x = 1,  T_{2^j x} = 1 (0 <= j < r),  x! = sigma
    hold mod p. Then class(sigma) contains 3r+2 distinct indices: h, h +- 2^j x (j < r), and 2^j x (j <= r).
    It also contains 1 and p-2 if sigma = 1, or p-1 if sigma = -1. Hence K(p) >= 3R-2 if sigma = 1 and
    K(p) >= 3R-3 if sigma = -1. This equals b(u)+3R-5, the formal-model count, so that count is attained by
    actual primes whenever these congruences hold. Without the condition x! = sigma, the chain 2^j x
    (j <= r) is a separate class of size r+1, and its mirror p-1-2^j x is another class of size r+1.
(3) Theorem 3 (an unconditional inequality). For every prime p = 3 (mod 4), let D(p) be the number of
    even y with 2 <= y <= h-2, ord_p(4) | y and y! = (2y)! (mod p). Then K(p) >= 2D(p)+2+[sigma = 1].
    For p = 1 (mod 4), K(p) >= 2D(p)+1. So every duplication coincidence at a multiple of ord_p(4) adds
    two elements to the class of h!, and K(p) is unbounded if D(p) is.
Comparison with what is known: (1)-(3) are elementary consequences of Legendre duplication and the
half-way formula. They turn the formal duplication-chain model into exact statements about actual primes,
but every existence statement in them is still conditional. Examples, computed and checked:
p = 631, x = 180, ord_p(4) = 45, sigma = -1: F_180 = F_360, and class(-1) = {135, 315, 495, 630}.
p = 6043, x = 1908, ord_p(4) = 159: F_1908 = F_3816 and class(sigma) has 7 elements.
These are the only chain hits (4^x = 1, x even, T_x = 1) with p < 40000. No chain of length >= 2 and no
merged example (x! = sigma) occurs there.

KEY IDEA: Legendre duplication mod p, (2x)! = 4^x x! T_x, and the half-way formula F_{h+t} = h! T_t
combine into one identity, F_{2x} h! = 4^x F_x F_{h+x}. When ord_p(4) divides x, the factor 4^x drops out.
Then "x! = (2x)!" and "(h+x)! = h!" are the same congruence, so a doubling step on the small side is the same
event as a symmetric pair h +- x joining the class of h!. Iterating along x, 2x, 4x, ... and adding the single
extra congruence x! = h! merges the chain with the h-class, which gives 3 labels per relation. The obstruction
to an unconditional theorem is that 4^x = 1 (the cyclotomic input) never forces a coincidence by itself. Each
T-congruence is an independent divisibility, and no unconditional input makes one prime satisfy two of them.

PROOF:
Lemma A (half-way formulas). For 0 <= t <= h: F_{h+t} = sigma T_t and F_{h-t} = (-1)^t sigma / T_t.
Proof. h+i = (p-1+2i)/2 = (2i-1)/2 (mod p), so F_{h+t}/F_h = prod_{i=1}^t (2i-1)/2 = T_t. Also
h-i = -(2i+1)/2 (mod p), so F_h/F_{h-t} = prod_{i=0}^{t-1}(h-i) = (-1)^t T_t. All factors are units because
2i-1 <= p-2 for i <= h. []

Lemma B (duplication). For 0 <= x <= h: F_{2x} = 4^x F_x T_x, hence F_{2x} sigma = 4^x F_x F_{h+x}.
Proof. Over Z[1/2], (2x)! = prod_{i=1}^x (2i)(2i-1) = 2^x x! prod (2i-1) = 4^x x! prod_{i=1}^x (2i-1)/2.
Reduce mod p (2x <= p-1, so nothing vanishes). The second form follows from Lemma A. []

Proof of Theorem 1. Put y = 2^j x. Then 2y = 2^{j+1}x <= p-1, so y <= h, and y is even.
4^y = (4^x)^(2^j) = 1. Lemma B gives F_{2y} = F_y T_y, so F_{2y} = F_y iff T_y = 1. Lemma A gives
F_{h+y} = sigma T_y, so T_y = 1 iff F_{h+y} = sigma. Lemma A with y even gives F_{h-y} = sigma/T_y, so
T_y = 1 iff F_{h-y} = sigma. []

Proof of Corollary 2. By Theorem 1 (the T-congruences give the chain conditions), F_{h +- 2^j x} = sigma
for j < r, and F_x = F_{2x} = ... = F_{2^r x}. With x! = sigma, all of these equal sigma, and F_h = sigma.
Distinctness: p = 3 (mod 4) makes h odd. The indices h +- 2^j x are odd and the indices 2^j x are even, so
the two families are disjoint. Since 2^{j} x <= 2^{r-1} x <= h-2 for j < r, we get 2 <= h-2^j x and
h+2^j x <= p-3. So the 2r+1 odd indices h, h +- 2^j x are distinct and differ from 1 and p-2. The chain
indices satisfy 2 <= 2^j x <= p-5, so they are distinct and differ from p-1. Free members: F_1 = 1 and
F_{p-2} = 1 (Wilson), and F_{p-1} = -1. So class(sigma) has >= 3r+2+2 elements if sigma = 1 and
>= 3r+2+1 if sigma = -1. With R = r+2: 3r+4 = 3R-2 and 3r+3 = 3R-3. Without x! = sigma, the 2^j x
(j <= r) form a class of size r+1. Their mirrors p-1-2^j x satisfy F = (-1)^{2^j x+1}/F_{2^j x} = -1/F_x
(Wilson reflection F_n F_{p-1-n} = (-1)^{n+1}, applied to even n), which gives another class of size r+1. []

Proof of Theorem 3. Each y counted by D(p) satisfies 2y <= p-1 and 4^y = 1. By Theorem 1 with r = 1,
h-y and h+y lie in class(sigma). Since 2 <= y <= h-2, these indices lie in [2, p-3]. Distinct y give
distinct indices, all different from h. If p = 3 (mod 4): add 1 and p-2 when sigma = 1, or p-1 when
sigma = -1. If p = 1 (mod 4), count only h and the pairs. []

Checks (scripts in this folder): chains.py checks Lemma B at random x for all p < 40000 (0 failures). It
also lists all chain hits and the sigma statistics (output saved in chains_40000.txt). verify_ex.py checks
the two examples above.

STILL MISSING (why the unconditional target was not reached):
The following points explain the gap. They are barrier-type facts, not counted as results.
(a) Cyclotomic or Zsigmondy input p | 4^x-1 (or 2^x+1, Phi_m(2)) forces no coincidence among the explicit
    labels a, p-1-a, h+-t by itself, for p > 257. The ratio of two such factorials is
    +- sigma^e * 2^k exactly only in two cases. One is the adjacent pairs (2^k-1, 2^k) and their mirrors;
    there a coincidence would need 2^k = 1 (mod p) with 1 < 2^k < p, which is impossible. The other is
    finitely many pairs with |k| <= 6, listed by pow2ratios.py; the list is provably complete, using the
    odd parts of a! and (2t-1)!!. A coincidence in that finite list needs p | 2^j +- 1 or p | 4^j + 1 with
    j <= 6, so p <= 241. So 2^m = 1 can only work together with T-congruences. Then Corollary 2 gives 3R-2,
    against the 2R+3 given by R independent T-congruences. That is better only for R >= 6, consistent
    with the formal bound max(2R, 3R-5).
(b) With one explicit divisibility (one relation), a 5-element class at explicit labels needs sigma = +1
    (this is Theorem A / Hinojosa's pentad criterion). With sigma = -1 the free classes are {h, p-1},
    {1, p-2}, {2, h-1} and {h+1, p-3}. One relation adds at most 2 (this is the third round's formal
    bound b(u)+2), so the ceiling is 4.
    sigma = +1 means h(-p) = 3 (mod 4) (Mordell). In the Theorem-A family (p = 3 mod 4 with
    F_{h+d} = sigma for some d = 6 mod 12), primes below 40000 give sigma = +1 in 41 cases and -1 in 39.
    No unconditional input controls this sign on a divisor family.
(c) Free roots (Chebotarev or Schur) give clusters at unknown values. Lemma (proved; elementary): for any
    complex alpha not a negative integer, |(alpha+1)(alpha+2)...(alpha+s)| = 1 holds for at most 3 values
    s >= 0. Proof sketch: |alpha+i|^2 - 1 is a real quadratic in i. So c_i = log|alpha+i| is > 0, then
    <= 0 on one interval (vanishing only at its at most 2 integer endpoints), then > 0. The partial sums
    g(s) = c_1 + ... + c_s therefore rise strictly, then weakly fall, then rise strictly, with flat steps
    only at the <= 2 zero terms. A case check (first block empty or not; zero terms adjacent or not) gives
    at most 3 zeros of g, counting g(0) = 0. Hence no exact algebraic identity forces more than 3 points
    in one cluster. A gcd computation (exact_gcd.py) found no exact 3-point identity
    gcd((x+1)_a - 1, (x+1)_b - 1) != 1 with a < b <= 70.
(d) Chains through the other centres fail outright. For p = 1 (mod 4), F_{(p-1)/4} != F_h always: by
    Gauss's binomial congruence, equality would force 2b = +-1 (mod p) with |2b| < sqrt(4p). This was
    checked for all p < 20000. Chains near such centres need a Gauss or Jacobi coordinate (a, b, L, ...)
    to be fixed, which is a Bunyakovsky-type prime problem. Numerically, among the centres k*p/m with
    m <= 12, only h has a power F^e (e <= 12) that is a small rational (+-a/b, a, b <= 12) for all primes
    in a residue class (centers.py, primes 200-2500).
What would finish: an unconditional supply of primes satisfying either (A) one T-type congruence together
with sigma = +1 (for example, infinitely many p = 3 mod 4 dividing some (2d-1)!! - 2^d, d = 6 mod 12,
p >= 2d+5, with h(-p) = 3 mod 4, which gives pentads); or (B) two independent congruences, for example
gcd((2d-1)!!-2^d, (2e-1)!!-2^e) having a prime factor >= 2max(d,e)+5 for infinitely many even d < e
(K >= 6), or D(p) >= 1 together with a T-congruence. For unbounded K one needs D(p) -> infinity, or many
T-congruences on one prime.
