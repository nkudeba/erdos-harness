## What the problem asks

Take the product of the first k primes (the "primorial", written p_k#) and list the whole numbers below it that share no
factor with it. Look at the gaps between neighbours in that list. Erdős asked how the smallest even number that never
occurs as such a gap, called F(k) here, grows with k, and whether many even numbers below the largest gap are missing.
The question is about growth, so it is about all k at once.

## What we tried

In December 2026 we computed F(k) at single, large k. For each even number g we looked for a starting point x where
the gap g occurs, using many short runs of a local search, each started from a different random seed or from the
solution for the neighbouring gap. Every gap we found was checked from the definition by a separate program, and every
one at k = 46 was also checked by the Lean proof checker, with no extra assumptions.

## What we found

- **F(46) = 662.** Every even gap from 2 to 660 occurs below 199# (k = 46). A published computation (Hagedorn, 2009)
  shows that no gap reaches 662 there; we did not redo that computation. The best public value before was F(46) ≥ 636.
- **F(47) is 682 or 688.** At 211# (k = 47) every even gap up to 680 occurs, and so does 684; 686 is the largest gap
  (published). Whether gap 682 occurs decides it. Fourteen search runs did not find it, which proves little, since one
  run also missed the known gap 686.
- Published at https://github.com/nkudeba/christmas-2026-result (folder `erdos-854`), with all witnesses and checkers.

## What would move it

The growth question needs new mathematics, not more values. For the values, the next step is gap 682 at 211#: either a
witness from more search, or a proof that it cannot occur, which needs an exhaustive method like Ziller's (2020, k ≤ 44).
