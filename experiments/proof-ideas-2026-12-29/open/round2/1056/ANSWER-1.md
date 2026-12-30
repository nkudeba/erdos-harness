VERDICT: partial

RESULT:
Notation: p prime, h=(p-1)/2, sigma_p = h! mod p, K(p)=max_u #{1<=n<=p-1 : n! = u (mod p)}
(k consecutive intervals with product 1 <=> k+1 equal factorials; the problem is "K(p) unbounded").
For p = 3 (mod 4), sigma_p = +-1 and (Mordell) sigma_p = +1 iff h(-p) = 3 (mod 4).
N_d := (2d-1)!! - 2^d.

Theorem A (half-way triples; unconditional). (i) If d>=2 is even and p is a prime dividing N_d, then
p >= 2d+1 and (h-d)! = h! = (h+d)! (mod p).
(ii) For every d = 6 (mod 12) there is a prime p = 3 (mod 4), p >= 2d+5, p | N_d; for every such p
  - if h(-p) = 3 (mod 4): 1, h-d, h, h+d, p-2 all have factorial = 1, so K(p) >= 5 (k = 4 intervals
    [2,h-d],[h-d+1,h],[h+1,h+d],[h+d+1,p-2]);
  - if h(-p) = 1 (mod 4): h-d, h, h+d, p-1 all have factorial = -1, so K(p) >= 4.
  The primes obtained tend to infinity with d. Hence: either there are infinitely many pentads at value 1,
  or infinitely many primes whose class of -1 has >= 4 elements (unconditionally, at least one holds).
(iii) (Mordell-type criterion, the degenerate case d=(p-3)/2) For a prime p = 3 (mod 4), p>3:
  h(-p) = 3 (mod 4)  <=>  p | (p-4)!! - 2^{(p-3)/2}.

Theorem B (rank-one barrier; new limitative theorem). Every "explicit" coincidence that is forced by ONE
multiplicative relation r = 1 (mod p) (r rational, r != +-1, e.g. p | q!-1, p | N_d, p | q!+1, any free
common value), together with Wilson reflection, the half-way formula and the value of sigma_p, involves at
most 5 positions, and at most 4 if sigma_p = -1 (h(-p)=1 mod 4). Precisely: in the formal model below every
r-linked set of labels has <= 5 elements if sigma=+1 and <= 4 if sigma=-1; both bounds are attained.
("Explicit" positions = n, p-1-n, h+n with n small: the only positions whose factorials are known for a
general prime.) Consequences: (a) no single-divisibility construction on explicit positions ("one seed",
including the "free value" escape) can give an unconditional pentad: one needs either sigma_p=+1
(class-number input) or two multiplicatively independent relations; (b) a hexad can never be forced by one
relation.

Theorem C (two-relation sigma-robust pentads; easy). Let p = 3 (mod 4), q>=3 odd, d>=2 even,
p > 2(q+d)+1. If p | gcd(q!-1, (2d-1)!!+2^d) or p | gcd(q!+1, (2d-1)!!-2^d), then K(p) >= 5 whatever
h(-p) is. If p | gcd(N_d, N_d') (d != d' even, p > 2max(d,d')+1, any p) then h, h+-d, h+-d' have equal
factorials, K(p) >= 5. (Examples: p=199 [q=81,d=10]: class of 1 = {1,81,89,109,117,197};
p=619 [q=111,d=120].)

Comparison with what is known: tetrads (K>=4) infinitely often, pentads only conditionally, and a
limitative theorem "classical identities stop at tetrads at value 1". Theorem A is a second, independent
infinite family (prime divisors of N_d instead of q!-1) with the same "4 always, 5 whenever h(-p)=3 mod 4"
behaviour, and new 4-classes at value -1. Theorem B extends the limitative theorem to all common values and
to one arbitrary extra relation, and proves the brief's suggested "free value escape" cannot work with one
seed; it identifies exactly what an unconditional pentad needs (Theorem C lists sufficient two-relation
criteria). Unboundedness of K(p) is NOT proved.

KEY IDEA:
Besides Wilson reflection n!(p-1-n)! = (-1)^{n+1}, the only factorial values known for a general prime are
those near p/2: since h = -1/2 (mod p), (h+d)! = sigma_p * gamma_d with gamma_d = prod_{j<d}(j+1/2), and
gamma_{-d} = (-1)^d/gamma_d. One divisibility p | (2d-1)!!-2^d makes gamma_d = 1 and, by the symmetry
gamma_{-d}gamma_d = (-1)^d, puts h-d, h, h+d in the class of sigma_p (Theorem A). For the barrier, a single
relation r = 1 means the forced class is a coset of r^Z among explicit rational values; the exponent
vectors of these values must then lie on a line. Looking at the largest prime P below the largest
argument, the P-adic exponent of every label is in {-1,0,1}, so either the line has at most 3 points, or
all labels live in a short window [P,M] where Sylvester's theorem, a 2-adic/geometric-mean argument and an
auxiliary prime in (M/3,P/2] kill all but 2 labels. Adding the few exact identities (1!=(p-2)!=1, and
for sigma=-1: (h+1)!=(p-3)!, (h-1)!=2!, h!=(p-1)!) gives 5 resp. 4.

PROOF:

1. Half-way formula. Let p be an odd prime, 0<=d<=h. Since 2h = p-1 = -1, h+i = i-1/2 and h-j = -(j+1/2)
(mod p). Hence (h+d)! = h! prod_{i=1}^d (i-1/2) = h! (2d-1)!!/2^d and h! = (h-d)! prod_{j=0}^{d-1}(h-j)
= (h-d)! (-1)^d (2d-1)!!/2^d (mod p).

2. Theorem A(i). Odd primes l <= 2d-1 divide (2d-1)!!, so N_d = -2^d != 0 (mod l); N_d is odd. So every
prime factor of N_d is >= 2d+1, i.e. d <= h, and step 1 applies. p | N_d gives (2d-1)!!/2^d = 1, so
(h+d)! = h! and h! = (-1)^d (h-d)! = (h-d)! (d even).

3. Theorem A(ii). Let d = 6 (mod 12), so d = 2 (mod 4), d>=6. Among 1,3,...,2d-1 exactly d/2 are 3 (mod 4),
so (2d-1)!! = (-1)^{d/2} = -1 (mod 4); 4 | 2^d; so N_d = 3 (mod 4), and N_d >= 10395-64 > 1 (N_d increases).
Hence N_d has a prime factor p = 3 (mod 4). By step 2, p >= 2d+1; p != 2d+1 because 2d+1 = 1 (mod 4);
p != 2d+3 because 3 | 2d+3 > 3. So p >= 2d+5, h >= d+2, and 1 < h-d < h < h+d <= p-3 < p-2 < p-1.
By step 2 the three middle factorials equal sigma_p = h!. Wilson: (p-1)! = -1, (p-2)! = 1, 1! = 1.
If sigma_p = +1 the five positions 1,h-d,h,h+d,p-2 have factorial 1; if sigma_p = -1 the four positions
h-d,h,h+d,p-1 have factorial -1. Mordell's theorem gives sigma_p = (-1)^{(h(-p)+1)/2}. Every prime factor
of N_d is >= 2d+1, so infinitely many distinct primes occur. (Numerically: d=6, p=10331, sigma=+1, class
of 1 = {1,4736,5159,5165,5171,10329}; d=20, p=971, sigma=+1; d=14, p=1187, sigma=-1; scripts work/triple.py,
work/verify.py.)

4. Theorem A(iii). p = 3 (mod 4) => d := (p-3)/2 is even and d < h. By step 1, p | N_d <=> (h+d)! = h!
<=> (p-2)! = sigma_p <=> sigma_p = 1, and (2d-1)!! = (p-4)!!. Conclude with Mordell.

5. Formal model for Theorem B. Fix sigma in {+1,-1}. Labels and values (in Q^x):
A_n (n>=1): n!;  B_m (m>=0): (-1)^{m+1}/m!;  C_d (d in Z): sigma*gamma_d, gamma_d = prod_{j=0}^{d-1}(j+1/2)
for d>=0, gamma_d = (-1)^d/gamma_{-d} for d<0. Size s(A_n)=n, s(B_m)=m, s(C_d)=max(2|d|-1,0).
For r in Q^x, r != +-1, a set S of labels is r-linked if its values lie in one coset u r^Z.
Link with primes: if p = 3 (mod 4), sigma = sigma_p and all labels have size <= B with p > 4B+4, then
A_n -> n, B_m -> p-1-m, C_d -> h+d are distinct positions whose factorials are the values mod p (Wilson
reflection and step 1; denominators only contain primes < p). So if r = 1 (mod p), each r-linked set is
contained in one class mod p; Theorem B bounds every class that one relation can force.

Lemma E (exact coincidences). Distinct labels with equal values are exactly: A_1=B_1=1; C_0 = sigma equals
1 (sigma=+1) or B_0 = -1 (sigma=-1); and, only for sigma=-1, C_{-1} = 2 = A_2 and C_1 = -1/2 = B_2.
Proof: n! (n>=1) are distinct; B-values are distinct (-1, 1, then |.| strictly decreasing); n! = +-1/m!
forces n=1, m in {0,1}, and only B_1 = +1. v_2(gamma_d) = -d for all d, so C-values are distinct.
sigma*gamma_d = n! needs v_2 >= 0, so d<=0: d=0 gives sigma=1,n=1; d<0 needs (2|d|-1)!! = 1, so d=-1,
gamma_{-1} = -2, sigma=-1, n=2. sigma*gamma_d = +-1/m! needs d>=0: d=0 gives (m,sigma)=(1,+1) or (0,-1);
d>0 needs (2d-1)!! m! = 2^d, so d=1, m=2, B_2 = -1/2 = C_1 requires sigma=-1.

Lemma T. An r-linked set S has at most 3 distinct values.
Proof. Write E(x) for the exponent vector of |value(x)|. Since value(x) = u r^{k(x)} and |r| != 1, there is
e = E(r) != 0 with E(x) = E_0 + k(x)e, and labels with equal k have equal values. Let M = max size in S.
(a) M <= 22: exhaustive computation (work/lemmaT.py with work/onecond_core.py): all 68 labels of size <= 22;
every relevant r is a rational root of a ratio of two label values (1682 candidates, both signs of sigma);
for each r the labels are split into cosets of r^Z and distinct values counted: maximum 3. (Re-run with all
labels of size <= 40: still 3.)
(b) M >= 23. Let P be the largest prime <= M; P > M/2 (Bertrand) and P odd. Every label of size >= P has
P-adic exponent +1 (A_n; C_d with d>0) or -1 (B_m; C_d with d<0): for A_n use n < 2P; for C_d the odd
multiples of P up to 2|d|-1 <= M < 3P are only P. Labels of size < P have exponent 0.
 Case e_P != 0: k(x) = (E_P(x)-E_0(P))/e_P with E_P(x) in {-1,0,1}: at most 3 values of k. Done.
 Case e_P = 0: all labels share the P-exponent of a label of size M, which is +-1, so all have size in
[P,M] and the same orientation. Replacing every value v by 1/v (which maps cosets of r^Z to cosets of r^Z,
B_m to +-A_m, C_d to +-C_{-d}, and is injective) we may assume all labels are A_n (P<=n<=M) or C_d
(d>0, P<=2d-1<=M). We show |S| <= 2. By Lemma E, distinct labels of size >= 23 have distinct values,
hence distinct k.
 - Only A's: suppose A_{n1},A_{n2},A_{n3}, n1<n2<n3, with k-values k1,k2,k3. L := n3-n1 <= M-P < P <= n1,
   so the L consecutive integers n1+1,...,n3 all exceed L and (Sylvester's theorem) their product has a
   prime factor Q > L, which divides exactly one of them, m, with v_Q(m)=f>=1. Since E(n_i!/n1!) =
   (k_i-k1)e: if m<=n2 then (k2-k1)e_Q = (k3-k1)e_Q = f != 0, so k2=k3; if m>n2 then (k2-k1)e_Q = 0 while
   (k3-k1)e_Q = f, so e_Q != 0 and k2=k1. Either way two distinct labels have equal k: contradiction.
 - Only C's: suppose C_{d1},C_{d2},C_{d3}, 0<d1<d2<d3. The 2-adic coordinate gives -d_i = E_0(2)+k_i e_2,
   so e_2 != 0 and k_i-k_1 = -(d_i-d_1)/e_2. Applying the linear map E -> sum_l E_l log l:
   log gamma_{d_i} - log gamma_{d_1} = sum_{j=d1}^{d_i-1} log((2j+1)/2) = (d_i-d_1) mu with mu independent
   of i. So the averages of the strictly increasing sequence log((2j+1)/2) over j in [d1,d2-1] and over
   j in [d1,d3-1] are both mu: impossible.
 - Both types: take a prime Q with M/3 < Q, 2Q <= P, Q^2 > M (it exists for every M>=23: checked by
   computer for 23<=M<=2*10^5, work/qcheck.py; for M>=75 Nagura's theorem [prime in (x,6x/5] for x>=25]
   gives P > 5M/6 and Q in (M/3,2M/5]). Then v_Q(n!) = 2 for every A-label (2Q<=P<=n<=M<3Q) and
   v_Q((2d-1)!!) = 1 for every C-label (only odd multiple of Q up to M is Q). For an A-label x and a
   C-label y, (k_x-k_y)e_Q = 1, so e_Q != 0; then two A-labels (or two C-labels) have equal E_Q, hence
   equal k, hence are equal. So S has one label of each type.
 In all cases |S| <= 2 when e_P = 0. QED.

Theorem B. Let S be r-linked. By Lemma T it has t<=3 values, and |S| = t + sum (multiplicity-1) over
values occurring with multiplicity, which by Lemma E are only:
 sigma=+1: the value 1 (A_1,B_1,C_0), so |S| <= 3+2 = 5.
 sigma=-1: the values 1 (A_1,B_1), -1 (B_0,C_0), 2 (A_2,C_{-1}), -1/2 (B_2,C_1), each multiplicity <=2.
 If at most one of them occurs in S, |S| <= 4. If two occur, their ratio lies in r^Z\{1}; the ratios of
 these four values are -1, +-2^{+-1}, -4^{+-1}, and r^k = -1 is impossible, so r in {+-2^{+-1}, -4^{+-1}}.
 Then every value in S is +- a power of 2, so S is inside {A_1,A_2,B_0,B_1,B_2,C_0,C_1,C_{-1}} (n!, m! and
 (2|d|-1)!! are powers of 2 only for n,m<=2, |d|<=1), with values 1,2,-1,1,-1/2,-1,-1/2,2. A coset of
 2^Z meets {1,2,-1,-1/2} in {1,2} or {-1,-1/2}; of (-2)^Z in {1,-1/2} or {-1,2}; of (-4)^Z in {1},{-1}
 or {2,-1/2}. So |S| <= 4.
Sharpness: r = q! (q>=3 odd): {A_1,B_1,A_q,B_q} (+C_0 if sigma=+1) is r-linked (values 1,1,q!,1/q!,(1)):
the known tetrad (+ h). r = gamma_d (d even): {A_1,B_1,C_0,C_d,C_{-d}} (sigma=+1) and {B_0,C_0,C_d,C_{-d}}
(sigma=-1): Theorem A. Exhaustive search (work/onecond.py, labels of size <= 40) finds no r beating 5/4.

6. Theorem C. q odd: (p-1-q)! = 1/q!. If q! = 1 and (2d-1)!!/2^d = -1 then, by step 1, (h+-d)! = -sigma
and (h-d)! = -sigma: if sigma=+1 the class of 1 contains 1,q,p-1-q,p-2,h; if sigma=-1 it contains
1,q,p-1-q,p-2,h-d,h+d. If q! = -1 and (2d-1)!!/2^d = 1: sigma=+1 gives {1,p-2,h,h-d,h+d} in the class of 1,
sigma=-1 gives {p-1,q,p-1-q,h,h-d,h+d} in the class of -1. p > 2(q+d)+1 makes the positions distinct
(q < h-d, h+d < p-1-q). If p | N_d and p | N_d', step 2 twice puts h, h+-d, h+-d' in the class of h!.

STILL MISSING:
- Unboundedness of K(p) (the actual problem) is not proved; not even infinitely many pentads.
- By Theorem B, an unconditional pentad from explicit positions needs either (i) a prime p = 3 (mod 4) in
  the family of Theorem A (or of the tetrad family) with h(-p) = 3 (mod 4) - a class-number statement about
  prime divisors of N_d or q!-1 that we cannot prove (numerically both signs occur: among non-degenerate
  p | N_d found, 4 have sigma=+1, 7 have sigma=-1) - or (ii) a prime dividing two multiplicatively
  independent explicit numbers as in Theorem C (examples exist, infinitude open).
- Theorem B is only for one relation and p = 3 (mod 4) (or rational relations when p = 1 (mod 4), where the
  same proof gives <= 4). For p = 1 (mod 4) with a relation of type h! = s (s rational) only computational
  evidence (max 4, robust max 3; work/iota.py). A rank-r version ("each extra pair costs one independent
  relation") is conjectural.
- Special primes p = Phi_m(t) (m = 3,4,5,6,8,12) were tested for extra identities: none beyond
  1! = (p-2)! (work/cyclo.py).
