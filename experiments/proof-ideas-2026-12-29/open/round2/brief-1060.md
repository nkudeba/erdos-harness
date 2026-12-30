# An open research problem

This is an open problem (Erdős problem #1060), and many people worked on it in December 2026. Below is what they claim. Make real
progress beyond it: settle the problem if you can, otherwise prove the strongest NEW result you can, beyond everything listed.
A result already in the list below does not count. Spend real effort: a good attempt takes many steps of thinking and computation.
The claims below come from preprints and repositories; treat them as reported, not certain.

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

**Suggested target (from a literature triage; you may choose another):** an **unconditional** disproof. That means replacing Yu's 60-polynomial prime tuple with unconditionally available primes. Candidates are shifted primes with smooth $p+1$ or $q^2+q+1$ (Baker–Harman style), or almost-primes where exactness of $\sigma$ allows them. A fallback is the odd case: is $f(n)\le1$ for every odd $n$ (injectivity of $k\sigma(k)$ on squares)?
No unconditional disproof was found anywhere searched. The positive direction looks doomed given Yu's result.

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
