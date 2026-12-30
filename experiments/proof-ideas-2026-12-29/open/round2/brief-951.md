# An open research problem

This is an open problem (Erdős problem #951), and many people worked on it in December 2026. Below is what they claim. Make real
progress beyond it: settle the problem if you can, otherwise prove the strongest NEW result you can, beyond everything listed.
A result already in the list below does not count. Spend real effort: a good attempt takes many steps of thinking and computation.
The claims below come from preprints and repositories; treat them as reported, not certain.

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

**Suggested target (from a literature triage; you may choose another):**
- Either an infinitely-often counterexample at arbitrarily large $x$,
- or a proof of $\#\{a_i\le x\}\le(1+o(1))\pi(x)$, or even a Chebyshev-type $\ll x/\log x$ bound, from 1-separation at all scales. Tao's Dirichlet-series bound only controls averages.

Not found claimed: the asymptotic version in either direction.

## Rules

- Work only inside this folder. You may write and run Python here (standard library, plus numpy, scipy, sympy and mpmath if installed).
- Do not use the web, a browser, or any search tool, and do not read any file outside this folder.
- Write `ANSWER.md` in this folder early, and keep it up to date. If you run out of time, what is in it counts.
- A false claim is worse than none: audit every step before you call it proved.

## ANSWER.md format

```
VERDICT: true | false | partial | unsure
RESULT: the strongest statement you proved, stated precisely, and how it compares with what is known.
KEY IDEA: 3-5 sentences: the idea that makes the proof work.
PROOF: the complete proof, with every step you could not finish marked GAP.
STILL MISSING: what would be needed to finish.
```
