# Triage 2: picking one-day targets from 30 open Erdős problems (2026-12-30)

Sources read: the cached forum JSON for all 30 (`atlas-data/forum/<n>.json`: claims text and thread). Topic searches were run for the step-1 survivors (677, 889, 307, 1082, 1060, 1056, 188), and per-number GitHub repository counts were taken for all 30.

**Bottom line.** Every survivor has a lot of 2026 work on it: GitHub repos, Zenodo notes, arXiv papers, and the trackers erdosproblemaday.com ("epad") and erdosproblems.ai. Two of these trackers were not on the search list. Nothing was claim-free. The four picks below have a clear open core that nobody has claimed, as far as I found. Each pick says which sub-target is still open.

Context: OpenAI posted unrefereed manuscripts on 2026-12-11 claiming proofs of abc, strong Vojta, Schanuel and ERH for Dedekind zeta functions. At least one repo already uses "OpenAI's abc theorem" for #367. Treat anything conditional on these as conditional.

---

## 1. Erdős #1060: multiplicity of kσ(k)

**Statement (verbatim from the site):**
Let $f(n)$ count the number of solutions to $k\sigma(k)=n$, where $\sigma(k)$ is the sum of divisors of $k$. Is it true that $f(n)\leq n^{o(\frac{1}{\log\log n})}$? Perhaps even $\leq (\log n)^{O(1)}$?
(Guy B11. The site has no notes beyond the reference. OEIS A327153, A212490.)

**Known (site thread and external claims, all 2026):**
- $k\sigma(k)$ is injective on squarefree $k$. This is Noppakaew–Pongsriiam, JIS 26 (2023), Thm 12, re-proved in the thread. Solutions in the same fibre have distinct powerful parts, so $f(n)\le\#\{d\mid n \text{ powerful}, d<\sqrt n\}$.
- Upper bounds of the form $\exp((c+o(1))\log n/\log\log n)$, by constant $c$:
  - $\log 3/3$ (Kominers, thread)
  - $0.36327$ (Gyulev, Rankin's trick)
  - $0.265$ (AfwAllah, github srfahd/erdos-1060, epad VERIFIED partial)
  - $0.2674$ (cubres/erdos-1060-research)
  - $0.249$ (Javi Lopez, Javilop/erdos-1060-divisor-fibers)
  - For odd $n$: $0.1816$ (Osman), $0.15346$ (AfwAllah), $0.1528$ (Koch, Zenodo 10.5281/zenodo.25696903, 2026-12-27).
- **Conditional disproof:** Brian Yu, 2026-12-25 (spiderduckpig/erdos-1060-conditional, Lean in spiderduckpig/erdos-1060-lean). It assumes Bateman–Horn for one admissible tuple of 60 integer polynomials and gives $\limsup \log f(n)\log\log n/\log n\ge \log 2/248$, so both proposed bounds would fail. He also says infinitely many simultaneous prime values alone would already imply a disproof.
- Computation:
  - $f(n)\le7$ for $n\le10^{22}$; $a(7)=106345074572730040320<a(6)=7089671638182002688000$ (backlands420; Kominers).
  - Complete histogram to $10^{18}$; $f(n)\le1$ for odd $n\le10^{32}$ (rolottr/erdos-1060-divisor-fibers-1e18).
  - $a(8)\le 1.78\cdot10^{38}$.
- epad lists 8 partial submissions dated 2026-12-21 to 12-26. erdosproblems.ai says "Open. No claim settles this problem."

**One-day target:** an **unconditional** disproof. That means replacing Yu's 60-polynomial prime tuple with unconditionally available primes. Candidates are shifted primes with smooth $p+1$ or $q^2+q+1$ (Baker–Harman style), or almost-primes where exactness of $\sigma$ allows them. A fallback is the odd case: is $f(n)\le1$ for every odd $n$ (injectivity of $k\sigma(k)$ on squares)?
No unconditional disproof was found anywhere searched. The positive direction looks doomed given Yu's result.

**Queries run:**
- palomar recent.json regex over title+abstract: `sum of divisors|sigma\(k\)|k\s*\\sigma|divisor function`, plus a scan of all "Erdős Problem N" titles. 0 hits.
- arXiv API:
  - `abs:"sigma(k)" AND abs:"number of solutions"`
  - `all:"sum of divisors" AND all:"number of solutions" AND all:Erdos`
  - `ti:"k sigma(k)" OR ti:"n sigma(n)" OR abs:"n sigma(n)"`
  - `abs:"sum of divisors" AND abs:"multiplicity"`
  - `abs:sigma AND abs:divisors AND abs:fiber`
  - `abs:Erdos AND abs:problems AND abs:divisors AND abs:solutions`
  - No relevant hits.
- Zenodo: `"sum of divisors" AND ("k sigma(k)" OR "ksigma(k)" OR "kσ(k)" OR multiplicity) AND Erdos`; `"Erdos" AND "1060"`. Hit: Koch, chains note.
- GitHub repos: `erdos 1060`, `erdos-1060`, `ksigma divisor sum fibers`. 11 repos, listed above.
- GitHub issues: `"erdos 1060" OR "ksigma" OR "k sigma(k)"`; `1060 sigma divisors erdos`. Noise only (PR numbers).
- Web search: `"k\sigma(k)" OR "k σ(k) = n" OR "kσ(k)=n" number of solutions Erdős Guy B11`. Hits: the formal-conjectures page and unrelated σ(n)=σ(n+k) papers.
- Domain-restricted web search on conjectures.io, hexagonmath.org and starfleetmath.com. None for 1060. conjectures.io returned HTTP 522 on direct fetch.
- Tracker pages fetched: erdosproblems.ai/problems/1060 and erdosproblemaday.com/problem/1060.

---

## 2. Erdős #1056: consecutive intervals with product ≡ 1 (mod p)

**Statement (verbatim from the site):**
Let $k\geq 2$. Does there exist a prime $p$ and consecutive intervals $I_1,\ldots,I_k$ such that\[\prod_{n\in I_i}n \equiv 1\pmod{p}\]for all $1\leq i\leq k$?
The question is whether this holds for every $k$.
Site notes:
- Guy A15. Erdős gave $3\cdot 4\equiv 5\cdot 6\cdot 7\equiv 1\pmod{11}$.
- Makowski gave $2\cdot3\cdot4\cdot5\equiv 6\cdots11\equiv 12\cdots15\equiv1\pmod{17}$.
- Noll–Simmons ask more generally about $q_1!\equiv\cdots\equiv q_k!\pmod p$.

**Known:**
- The problem is equivalent to the maximal factorial multiplicity $K(p)=\max_u\#\{n<p:n!\equiv u\}$ being unbounded (Lean reduction by Luccioli). Wilson reflection gives $n!(p-1-n)!\equiv(-1)^{n+1}$.
- **Tetrads** (Agustín-Aquino & Hernández Santiago, 2026-06-03, github octavioalberto/tetrads, Lean): take $q\equiv1 \pmod 6$ and $p\mid q!-1$. Then $(1,q,p-1-q,p-2)$ all have factorial $\equiv1$, so there are infinitely many primes with $k=3$. Related: Hardy–Subbarao (Amer. Math. Monthly).
- **Pentads** (jeffhino/erdos-1056-pentads, 2026-07): $(p-1)/2$ joins a tetrad iff $h(-p)\equiv3 \pmod 4$. The repo also has:
  - a "multi-seed shape theorem" reducing hexad infinitude to $\gcd(q_1!-1,q_2!-1)>1$ infinitely often;
  - two *conditional* pentad-infinitude theorems;
  - a "limitative theorem" saying classical identities stop at tetrads at value 1.
- Average-over-primes results: $\#\{p\in(X,2X]:K(p)\ge M\}=O(X^4/M^5)$ (Rusakiewicz, jrusakie/erdos-1056, 2026-12-23).
- Other partial notes:
  - adjacent-block resultant obstruction (Abelli, Zenodo 25724030, 12-28);
  - three-interval infinitude notes (Zenodo 24730143, 24730214, 24714399, 12-01);
  - Lean structural theorems and explicit witnesses to $k=13$ (rolottr/erdos-1056-unit-intervals);
  - prime divisors of $n!+f(n)$ (Puniru01, convarianceco-create).
- Computation:
  - $K(p)$ census for $p\le10^6$, max 13 (davidbp87-droid);
  - OEIS A060427 to $a(16)=169{,}916{,}011$ (Paulee314);
  - explicit $k=14$ witness, $p=10428007$ (thread).
- Literature: Cobeli–Zaharescu conjecture Poisson statistics (arXiv 2011.07582). Grebennikov et al. prove at least $(\sqrt2+o(1))\sqrt p$ distinct residues (arXiv 2204.01153). Nothing on unbounded multiplicity.

**One-day target:**
- Main: prove $K(p)$ is unbounded.
- Weaker: infinitely many pentads unconditionally. Force $h(-p)\equiv3\pmod 4$ for some prime factor $p\equiv3\pmod4$ of $q!-1$, or use the "free value" (common value $\ne1$) escape.
- Alternative: infinitely many $q_1<q_2$ with $\gcd(q_1!-1,q_2!-1)$ having a prime factor $>q_2$ in the right shape.

Not found claimed: unboundedness, or unconditional pentad/hexad infinitude.

**Queries run:**
- palomar regex `factorial|Wilson|consecutive intervals|Noll|Simmons`. Hits were unrelated (Brocard–Ramanujan, quantum loops).
- arXiv:
  - `abs:"factorials modulo" OR ti:"factorials modulo" OR ti:"factorials mod"`
  - `abs:"factorials" AND abs:"congruent" AND abs:"Erdos"`
  - `all:"products of consecutive integers" AND all:"modulo p" AND all:"congruent to 1"`
  - `abs:factorials AND abs:residues AND abs:prime AND cat:math.NT`
  - `abs:"Erdos problem" AND (abs:"factorial" OR abs:"factorials")`
  - Hits: 2204.01153, 1505.01198, 2508.12127, 2011.07582, 1603.04086. None on multiplicity.
- Zenodo: `factorials AND ("modulo p" OR "mod p") AND (congruent OR "consecutive intervals" OR Noll)`; `"Erdos" AND "1056"`.
- GitHub repos: `erdos 1056`, `erdos-1056`, `tetrads factorial`. 10+1 repos.
- GitHub issues: `erdos 1056 factorial`. Noise.
- Web search: `factorials congruent modulo p "consecutive intervals" OR "equal factorials" OR "q_1! ≡ q_2!" Noll Simmons Guy A15 arbitrarily many`. Hits: primepuzzles prob_027 and the formal-conjectures page.
- Domain-restricted search: conjectures.io lists #1056 as an open problem, with no claim visible. conjectures.io returned 522 on fetch.
- epad page fetched: 2 partial submissions (Dec 20 and 23).

---

## 3. Erdős #951: Beurling primes with 1-separated products vs π(x)

**Statement (verbatim from the site):**
Let $1<a_1<\cdots$ be a sequence of real numbers such that\[\left\lvert \prod_i a_i^{k_i}-\prod_j a_j^{\ell_j}\right\rvert \geq 1\]for every distinct pair of non-negative finitely supported integer tuples $k_i,\ell_j\geq 0$. Is it true that\[\#\{ a_i \leq x\} \leq \pi(x)?\]
Site notes:
- [Er80] also asks whether equality holds iff the $a_i$ are the primes.
- Beurling's conjecture: $N(x)=x+o(\log x)$ forces the $a_i$ to be the primes.
- The "for all $x$" version is false by finite calculation (ChatGPT-5.2 Pro / Leeham, $x=10$).

**Known:**
- Thread:
  - Integer $a_i$ is trivial: multiplicative independence means rank at most $\pi(x)$.
  - Tao: $\sum_i\sum_j \frac1{j a_i^{js}}\le\log\zeta(s)$, which gives a Mertens-type bound only.
  - Sothanaphan (+ChatGPT): $n$ generators below $p_n$ for $3\le n\le7$, so the inequality fails at $x=5^-,7^-,11^-,13^-,17^-$. Also rational generators $101/42$, $367/103$, $113/24$.
  - Tao/AlphaEvolve: numerically plentiful small-$x$ counterexamples. Tao expects randomised constructions to get harder as $x$ grows (birthday paradox).
  - Bloom: the asymptotic intent is likely; perhaps $\le(1+o(1))\pi(x)$ is the real spirit.
- External:
  - exact $m(3..6)$ (Bitmatico, Zenodo 25561351, epad VERIFIED partial);
  - Beurling variant holds for finite modifications of the primes (Yi Yu, Zenodo 24767570, 24739876). That note mentions "a recent preprint" claiming an unconditional disproof of the *Beurling* variant, which I did not locate.
  - epad: 2 partial submissions.
  - Only 2 GitHub repos match `erdos-951`.
- My own observation (simple; check whether it is known): if $a_i\le p_i$ for all $i$, then $a_i=p_i$. Proof:
  - Pointwise domination gives a sorted generalised-integer sequence $g_{(j)}\le j$.
  - 1-separation with $g_{(1)}=1$ gives $g_{(j)}\ge j$.
  - So the generalised integers are exactly $\mathbb N$, freely generated, which forces the generators to be the primes.
  - Consequence: $\#\{a_i\le x\}\ge\pi(x)$ for all $x$ forces the classical system, which is the converse direction of the [Er80] question.

**One-day target:**
- Either an infinitely-often counterexample at arbitrarily large $x$,
- or a proof of $\#\{a_i\le x\}\le(1+o(1))\pi(x)$, or even a Chebyshev-type $\ll x/\log x$ bound, from 1-separation at all scales. Tao's Dirichlet-series bound only controls averages.

Not found claimed: the asymptotic version in either direction.

**Queries run:**
- palomar regex: no Beurling or generalised-prime entries among the 200 recent.
- Zenodo: `("Beurling" OR "generalized primes" OR "generalised primes") AND (separated OR "1-separated" OR "differ by at least")`; `"Erdos" AND "951"`.
- GitHub repos: `erdos-951 in:name` (2 repos); `beurling separated primes erdos` (0).
- GitHub issues: `erdos 951 beurling`. Noise.
- Domain-restricted search on conjectures.io, hexagonmath.org and starfleetmath.com. None.
- epad page fetched.
- arXiv:
  - `abs:Beurling AND abs:primes AND abs:separated`
  - `abs:Beurling AND abs:"generalized integers" AND abs:"integer-valued"`
  - `abs:Beurling AND abs:"prime number theorem" AND abs:discrete`
  - No relevant hits.
  - Two further queries were rate-limited (HTTP 429): `"generalized primes" AND "generalized integers" AND Erdos`, and `"generalized integers" AND "well-spaced"`. Re-run them before starting.

---

## 4. Erdős #677: equal lcm of two disjoint blocks of equal length

**Statement (verbatim from the site):**
Let $M(n,k)=[n+1,\ldots,n+k]$ be the least common multiple of $\{n+1,\ldots,n+k\}$.
Is it true that for all $m\geq n+k$\[M(n,k) \neq M(m,k)?\]
Site notes:
- Thue–Siegel gives finitely many solutions for each fixed $k$.
- Known unequal-length coincidences: $M(4,3)=M(13,2)$ and $M(3,4)=M(19,2)$ (thread adds $M(8,4)=M(43,2)$ and $M(153,3)=M(1363,2)$).
- Erdős's stronger conjecture is about equal prime-factor sets of the two products. Guy B35.

**Known (very crowded: about 40 GitHub repos, many Zenodo notes):**
- $M(n,k)=M(n+d,k)$ implies $n+1\mid d(d+1)\cdots(d+k-1)$ (thread).
- Lean results:
  - all $k\le4$, and adjacent blocks $m=n+k$ for every $k$ (tanoy2k/erdos-677-lean4-bounds);
  - separation bound $d>\frac k2(m/k)^{1/\sqrt3}$ (adriangmweb/erdos-677-lcm-separation).
- Other partial results:
  - $m-n>9k$ unconditionally, plus a $(19/21-\varepsilon)k\ln k$ asymptotic bound (Mauricio-Leyva, epad VERIFIED);
  - $k=6$ proved via integral points on rank-3 cubics (MaxwellLaw; Zenodo 24836249);
  - $k=5$ searched to $n=2\cdot10^8$;
  - $k=8$ reduced to 13 genus-3 quartics;
  - Zenodo series claiming "uniform effective finiteness for all $k\ge7$" (25231841) and "Zone 1 exclusion for $\ln k\ge30{,}000$" (25294912).
- My quick observation (likely already in the crowd's notes):
  - $\prod(m+i)/\prod(n+i)=D_m/D_n\le\operatorname{lcm}(1,\dots,k)$, where $D_x=\prod(x+i)/M(x,k)$. So $m+k\le e^{\psi(k)/k}(n+k)<2.83(n+k)$.
  - Hence the block $(m,m+k]$ contains no prime.
  - If $(n,n+k]$ contains a prime $P>k$ and $n>23k$, then $2P\in(m,m+k]$, so $m\in[2n+2-k,2n+2k)$.
  - This kills $n\le Ck$ for large $k$ (Bertrand-type), and $k\ge n^{0.525}$ (Baker–Harman–Pintz, ineffective constant).
  - The core case $k\ll n^{0.525}$ remains.

**One-day target:** a uniform-in-$k$ argument for the case $k$ small relative to $n$. Not found claimed as a full proof. Partial results abound, so check novelty against the repos and Zenodo notes listed above.

**Queries run:**
- palomar regex `least common multiple|lcm of consecutive|consecutive integers`. 0 hits.
- arXiv:
  - `abs:"least common multiple" AND abs:"consecutive integers" AND abs:"equal"`
  - `abs:"lcm" AND abs:"consecutive integers" AND abs:"Erdos"`
  - `abs:lcm AND abs:consecutive AND abs:integers AND cat:math.NT`
  - `ti:"least common multiple" AND ti:consecutive`
  - Only classical lcm-growth papers.
- Zenodo: `("least common multiple" OR lcm) AND "consecutive integers" AND (equal OR disjoint)`; `"Erdos" AND "677"`. About 10 relevant notes.
- GitHub repos: `erdos 677`, `erdos-677`. 40 repos.
- GitHub issues: `erdos 677 lcm`. Noise.
- Domain-restricted search on conjectures.io, hexagonmath.org and starfleetmath.com. None.

---

## Dropped candidates (reason)

- **Step 1, famous, equivalent, or hopeless:**
  - 7: notorious (odd covering systems)
  - 68, 249: irrationality
  - 264: the remaining $n!$ case would imply #68
  - 628: Erdős–Lovász Tihany. A GitHub repo, max-ng/jsp-000509-erdos-628, claims a *negation* via double-critical graphs; flag this.
  - 855: second Hardy–Littlewood
  - 218: prime tuples
  - 913: needs prime values such as $8p^2-1$ (Bunyakovsky-type)
  - 779: Polignac-type
  - 17: prime patterns
  - 313: primary pseudoperfect, Znám-type
  - 406: notorious ternary digits
  - 412: hopeless
  - 1108: contains Brocard
  - 828: Lehmer-totient-type
  - 1093: ELS binomial, hard
  - 647: hopeless
  - 409: Collatz-like
- **367: resolved.** Its page *does* carry a "Recent developments" note: "The resolution of [935] also resolves this problem." This contradicts the candidate-list premise.
- **Heavily worked:**
  - 686 (effective Siegel needed)
  - 878: most sub-questions claimed Lean-proved by Kitamura, Sep 2026
  - 951 kept at rank 3 despite this
- **After search:**
  - 307: crowded. Equivalent to 2-cycles of the arithmetic derivative. Lean barriers $|P\cup Q|\ge145$, etc. (palomar PALOMAR-2026-12-24-000117; Bonfioli, Phillips, Qiao, Ye–Tao).
  - 1082: hard. arXiv 2611.25148 gives $\lfloor n/3\rfloor+1$; arXiv 2612.37958 gives $(1/3+1/200)n$; still far from $n/2$.
  - 889: needs short-interval almost-prime results. A $v_0(n)\ge3$ census exists to $10^{13}$; effective finiteness of $v_l(n)=1$ is claimed (FGK666).
  - 188: crowded, and progress is by constructions/checkable objects. Bounds are now $8\le k\le 32$–$42$: Hu–Liu coloring; Hoff–Hu–Liu arXiv 2611.14131; plasma-ai Lean $8\le K^*\le42$. arXiv 2606.17194 gives 6330; GitHub claims 286.
  - 930: hard Diophantine; epad has 3 partial submissions.
