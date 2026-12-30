# An open research problem

This is an open problem (Erdős problem #677), and many people worked on it in December 2026. Below is what they claim. Make real
progress beyond it: settle the problem if you can, otherwise prove the strongest NEW result you can, beyond everything listed.
A result already in the list below does not count. Spend real effort: a good attempt takes many steps of thinking and computation.
The claims below come from preprints and repositories; treat them as reported, not certain.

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

**Suggested target (from a literature triage; you may choose another):** a uniform-in-$k$ argument for the case $k$ small relative to $n$. Not found claimed as a full proof. Partial results abound, so check novelty against the repos and Zenodo notes listed above.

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
