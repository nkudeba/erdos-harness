VERDICT: unsure

RESULT: I did not prove non-universality of any super-lacunary sequence (1/n!, 2^{-n^2} and 2^{-2^n} are all still open).
What I did prove is a barrier theorem, rigorous inside an explicit model. It says that every proof of the
"independent random tests + union bound over t" kind cannot handle 1/n!, nor any sequence with
log(a_n/a_{n+1}) >= theta*ln n (theta>0 fixed). These are the proofs of OpenAI, Jiang-Xi and Kawane, and every
refinement of them that keeps independent, homogeneous tests and a first-moment certificate.

Theorem (certificate barrier). Let C be a random 1-periodic open set with E dens(C) <= eta. Let (a_n) be decreasing with
q := sup a_{n+1}/a_n < 1. Fix x. A certificate for x is a finite family of tests j, at most one per scale n_j. Each test
has a random open S_j subset of C that does not meet the component of C containing x (A6). Write
X_j(s) = 1[x + s a_{n_j} in S_j] for s in [1,2]. Assume:
 (A1) the processes X_j are independent across j;
 (A2) homogeneity: P(X_j(s)=1) = pi_j does not depend on s;
 (A4) no two tests can switch at the same s;
 (A5) the number of tests R_x <= e^{M_x}, where M_x := sum_j -ln(1-pi_j).
Call x certified if E[N_x] <= 1/2. Here N_x is the number of maximal subintervals of [1,2] on which every X_j = 0.
(Any union bound over representative t-values bounds E[N_x] from above.) Then
   m{certified x} <= 25*eta + 2.78*eta*( sup_s K(s) + 2.89/(1-q) ),
   where K(s) := int_{ln 2}^{inf} N(s,u) u^{-2} du and N(s,u) := #{n : a_n > s, ln(a_n/s) <= u + ln 20}.
Consequences.
 (i) For a_n = 1/n!: sup_s K(s) = 5.77 (computed), so m{certified} <= 57.1*eta. For eta < 1/115, more than half of
     the centres x stay uncertified. An exceptional set that large cannot be repaired, so no such scheme proves
     that 1/n! is non-universal, at any small density. The same holds for 2^{-n^2} and 2^{-2^n}, where K is even
     smaller, and for any sequence with log-gaps >= theta*ln n, where K -> about (1+1/theta)/ln 2 stays bounded.
 (ii) When the log-gaps are about g on the stretch used, K(s) ~ (1/g)*ln(#levels above s). Such a certificate
     therefore needs about exp(g/(6*eta)) consecutive scales (for eta small). This is consistent with OpenAI's span
     (2M)^{2^M}. It does not rule out log-gaps o(ln n), so the limit of the paradigm lies between Kawane's o(ln ln n)
     and o(ln n). 1/n! sits exactly at the threshold ln n.
How it goes beyond what is known: the brief lists only positive results. Kawane's barrier claim (unchecked) is about
routing trees at gaps ~ ln ln n. My theorem covers every independent homogeneous first-moment certificate, whatever
the routing, and pins the obstruction at ln n, which explains why 1/n! is out of reach. It is a barrier, not a solution.

KEY IDEA: Bound the "mass" each centre gets from its tests, at each reading resolution, in two ways.
Supply: translation invariance gives E_x m{s: x+s a_n in I} = |I| for each component I. A component of length l can
be read at scale n at a cost ln(a_n/l), and only a few scales can afford it. When the gaps grow like ln n, about
one scale per budget-doubling can.
Demand: for independent tests, E[N] >= e^{-M} * sum_j E[#down-switches_j]. This "telegraph" bound is nearly sharp in
simulation. So a test that reads components 1/e^kappa as long as its scale can be used only if the budget
M >= kappa - O(1), and M <= 1.39 * mass.
A layer-cake integral over the budgets then gives P(certified) <~ eta * sup K. For 1/n!, K stays bounded because the
per-level cost ln n grows as fast as the log of the number of levels. Near-certain tests (pi > 1/2) are removed by
the rising-sun maximal inequality.

PROOF.
Notation: annulus A_n(x) = (x+a_n, x+2a_n). mu_j = E m{s : X_j(s)=1} = pi_j by (A2), and mass_x = sum_j pi_j.
"Cost" of a component J of S_j: kappa(J) = ln(a_{n_j}/|J|).

Lemma 1 (first moment). E[N_x] >= e^{-M_x} sum_j E[#down_j]. Here a down-switch is s with X_j(s-)=1 and X_j(s+)=0.
Proof. Write F(s) = prod_j (1 - X_j(s)). Every episode starts either at s=1 or at an s with F(s-)=0 and F(s+)=1. At
such an s, by (A4) only one test i switches. By (A1), and by (A2) for j != i (X_j(s-)=X_j(s+) a.s.):
P(F(s-)=0, F(s+)=1) = prod_{j!=i}(1-pi_j) * P(down_i at s) >= e^{-M} P(down_i at s).
Summing over s gives the lemma, together with P(F(1)=1) = e^{-M}. []
(telegraph.py: the ratio E[N] / (e^{-M} sum E#down) is 1.03-1.24 in four test configurations.)

Corollary. If x is certified then M_x >= ln 2 (because e^{-M} = P(F(1)=1) <= 1/2) and sum_j E#down_j <= e^{M_x}/2.

Lemma 2 (near-certain tests). Let X_high = {x : some pi_j(x) > 1/2}. Then m(X_high) <= 24 eta.
Proof. Fix x in X_high with test j at scale n. Then S_j subset C and Y := m(C cap A_n(x))/a_n has E Y >= pi_j > 1/2 and
Y <= 1, so P(Y > 1/4) > 1/3. If Y > 1/4 then (1/2a_n) int_x^{x+2a_n} 1_C > 1/8, so M_+1_C(x) > 1/8, where M_+ is the
one-sided maximal function. The Riesz rising-sun lemma (periodic version) gives m{M_+1_C > 1/8} <= 8 dens(C).
Hence (1/3) m(X_high) <= 8 E dens(C) <= 8 eta. []
For x not in X_high, all pi_j <= 1/2, so -ln(1-pi) <= 1.3863 pi and M_x <= 1.39 mass_x.

Lemma 3 (cheap mass). Let mass^<_x be the expected mass coming from components of the S_j with cost <= M_x + ln 20.
If x is certified and x is not in X_high, then mass^<_x >= mass_x/2 >= M_x/2.78.
Proof. Components of S_j lying inside A_n(x) each give one down-switch, and at most 2 more touch the ends. So the
mass of test j from components of cost > kappa is at most (#down_j + 2) e^{-kappa}. Summing, and using the Corollary
and (A5): tail <= (e^M/2 + 2e^M) e^{-M-ln 20} = 0.125, while mass_x >= M_x/1.39 >= 0.49, so mass^< >= mass - 0.125 >= mass/2. []

Lemma 4 (supply). For every u, E_x[ mass^<_x ; M_x <= u ] <= E_omega sum_I |I| N(|I|, u) + 2 eta/(1-q),
where the sum runs over the components I of C in one period.
Proof. A component of S_j lies inside a component I of C, and by (A6) I is not x's own component, so x is not in I.
Its cost is >= ln(a_n/|I|). So on {M_x <= u} the cheap mass is at most sum_n sum_I w_n(x,I) 1[ln(a_n/|I|) <= u + ln 20],
with w_n(x,I) = m(I cap A_n(x))/a_n.
 - If |I| < a_n: int_0^1 w_n(x,I) dx = |I| (Fubini).
 - If |I| >= a_n and x is not in I: w_n > 0 forces x in (left(I) - 2a_n, left(I)), so the integral is <= 2a_n.
   Summing over n with a_n <= |I| gives <= 2|I|/(1-q).
Summing over I and n gives the bound. []

Proof of Theorem. Let x be certified, outside X_high, and not counted in the eta term. By Lemma 3,
1 <= 2.78 mass^<_x / M_x, and 1/M_x = int_{M_x}^inf u^{-2} du. So
P(certified, not high) <= 2.78 int_{ln2}^inf u^{-2} E[mass^<_x ; ln2 <= M_x <= u] du
                       <= 2.78 [ E sum_I |I| K(|I|) + 2 eta/((1-q) ln 2) ]
                       <= 2.78 eta (sup K + 2.89/(1-q)).
Add 24 eta for X_high (Lemma 2), plus eta as a margin for the set where x lies in C. []
Values of K (kfact.py, kgen.py, ksup.py):
 - 1/n!: sup K = 5.77 (at level 4) with the ln 20 shift; it decreases towards about 2.5 at high levels.
 - 2^{-n^2}: K is about 1.45. Gaps 0.3 ln n: K is about 5.
 - Geometric: K grows like ln L / g. Gaps ln ln n or sqrt(ln n): K grows slowly but without bound.
 So only gaps o(ln n) escape the barrier.
GAP (scope, not validity): to say that the published routing proofs fit the model is an informal remark. They satisfy
(A1) (disjoint table entries), (A2) (success p/2 at every t), the first-moment certificate (a union bound over
representative t's dominates E[N]), one test per scale, and (A5) for large windows. (A4) can fail at finitely many
coincident grid points; that only costs a factor k_max inside E[N]. (A6) needs a trivial modification, removing x's
own component from S_j. Proofs that use dependent tests, inhomogeneous intensities, or a deterministic covering lie
outside the theorem.

Also derived (heuristic, not proved): a "routing trilemma" (notes.md, Obs 8). If each point gets a single
B-decision, then:
 - shallow decisions kill the zones that test points deviate into, or
 - repeated decisions blow up the density, or
 - deferred decisions force geometric compression of the window lengths.
With P(rich per generation) <= 2^{-K} and K ~ 4g/p, this gives span >= (CK)^{2^K}. That is consistent with
Kawane's claimed ln ln n barrier for trees.

COMPUTATION (Python scripts in this folder):
 - kfact.py, kgen.py, ksup.py: K(s) for 1/n!, 2^{-n^2}, gaps theta*ln n, sqrt(ln n), ln ln n, and geometric.
   Bounded for the first three; unbounded, growing like log, for the others. sup K = 5.77 for 1/n!, which gives the
   constant 57.1.
 - telegraph.py: Monte Carlo check of Lemma 1 (E[N] >= e^{-M} sum E#down). It holds with ratio 1.03-1.24, so it is
   nearly sharp.
 - notes.md: the derivations, including the supply/demand accounting and why naive designs fail (Obs 1-8).

STILL MISSING:
 - A proof for any explicit sequence with liminf a_{n+1}/a_n = 0 beyond Kawane/Zhang.
 - The theorem says such a proof must leave the independent-test first-moment paradigm. It needs strongly dependent
   tests, t-inhomogeneous intensities, or a genuinely deterministic covering of the t-line. Dependence across
   super-separated scales looks hard: coupling the boundaries of C at scales a_n and a_m forces intervals of length
   about a_n into C (notes).
 - Open sub-question suggested by the barrier: is there an independent-test design with span exp(O(g/eta))? That
   would prove non-universality for all log-gaps o(ln n), far beyond o(ln ln n), and make 1/n! exactly the threshold.
   Every routing design I could analyse has span doubly exponential in g/eta.
