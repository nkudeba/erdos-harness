# An open research problem

This is an open problem (Erdős problem #1131). Make real progress on it: prove the main open statement below if you can,
and otherwise prove the strongest new partial result you can. Spend real effort: a good attempt takes many steps of
thinking and computation.

## Problem

For $x_1,\ldots,x_n\in [-1,1]$ (distinct) let $l_k(x)=\prod_{i\neq k}(x-x_i)/\prod_{i\neq k}(x_k-x_i)$ be the Lagrange basis
polynomials, and let
\[ I(x_1,\ldots,x_n)=\int_{-1}^1 \sum_k \lvert l_k(x)\rvert^2\,dx . \]
Determine $\min I$ asymptotically.

## What is known

- Erdős–Szabados–Varma–Vértesi (1994): $2-O((\log n)^2/n)\le \min I \le 2-\frac{2}{2n-1}$.
- Numerics (Brutman–Toledano 1997, and certified computations for n ≤ 10): $\min I = 2 - c/n$ with $c\approx 1.0942$; the
  guess $c=1$ is false. The nodes $\pm1$ together with the roots of the derivative of the Legendre polynomial (the
  Fekete/Legendre–Lobatto type nodes) give $2 - (1+o(1))/n$, so they are not optimal.

## The open statement

Prove the sharp-order lower bound: there is an absolute constant $C$ with $\min I \ge 2 - C/n$ for all $n$ (removing the
$(\log n)^2$). Better still, prove that $c=\lim n(2-\min I)$ exists, or locate it.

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
