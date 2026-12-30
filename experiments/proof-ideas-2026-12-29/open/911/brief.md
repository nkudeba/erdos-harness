# An open research problem

This is an open problem (Erdős problem #911). Decide it: prove it or disprove it. If you cannot, prove the strongest new
partial result you can. Spend real effort: a good attempt takes many steps of thinking and computation.

## Problem

Let $\hat{R}(G)$ denote the size Ramsey number of a graph $G$: the minimal number of edges $m$ such that there is a graph
$H$ with $m$ edges that is Ramsey for $G$ (every 2-colouring of the edges of $H$ contains a monochromatic copy of $G$).

Is there a function $f$ with $f(x)/x\to\infty$ as $x\to\infty$ such that, for all large $C$, if $G$ is a graph with
$n$ vertices and $e\ge Cn$ edges, then
\[ \hat{R}(G) > f(C)\, e \;? \]

## What is known

Nothing is stated on the problem's page. It is from Erdős (1982). Known general facts you may use with proof or a precise
citation: $\hat R(G)\ge e(G)$ trivially; $\hat R(K_m)=\binom{R(m,m)}{2}$ (Chvátal); bounded-degree graphs can have linear
size Ramsey numbers in some cases and not in others.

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
