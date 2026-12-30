# An open research problem

This is an open problem (Erdős problem #1056), and many people worked on it in December 2026. Below is what they claim. Make real
progress beyond it: settle the problem if you can, otherwise prove the strongest NEW result you can, beyond everything listed.
A result already in the list below does not count. Spend real effort: a good attempt takes many steps of thinking and computation.
The claims below come from preprints and repositories; treat them as reported, not certain.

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

**Suggested target (from a literature triage; you may choose another):**
- Main: prove $K(p)$ is unbounded.
- Weaker: infinitely many pentads unconditionally. Force $h(-p)\equiv3\pmod 4$ for some prime factor $p\equiv3\pmod4$ of $q!-1$, or use the "free value" (common value $\ne1$) escape.
- Alternative: infinitely many $q_1<q_2$ with $\gcd(q_1!-1,q_2!-1)$ having a prime factor $>q_2$ in the right shape.

Not found claimed: unboundedness, or unconditional pentad/hexad infinitude.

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
