# Tool cards

One line per tool: what it takes, what it gives. Written once, for every problem, without reference to any particular
problem. A tool that seems far from your problem is the point: the useful imports are often distant.

## Primes and arithmetic
1. Explicit prime bounds (Chebyshev, Bertrand, Nagura, Dusart, Ramaré): a prime in (x, (1+ε)x] for all x ≥ x0(ε), with explicit x0; θ(x), π(x) with explicit errors.
2. Brun–Titchmarsh: primes in an arithmetic progression up to x number at most 2x/(φ(q) log(x/q)).
3. Large sieve: a set avoiding ω(p) residue classes mod p for many p has at most (N + Q²)/L elements, L = Σ_{q≤Q} μ²(q) Π ω(p)/(p − ω(p)).
4. Selberg / Brun sieve: upper bounds of the right order for integers free of small prime factors in a set; lower bounds with a parity barrier.
5. Smooth numbers (Dickman ρ): the count of n ≤ x with all prime factors ≤ x^{1/u} is ρ(u)x(1+o(1)); explicit versions exist.
6. Legendre / Kummer: v_p(n!) = Σ ⌊n/p^i⌋; v_p(C(n,k)) = number of carries adding k and n−k in base p.
7. Zsigmondy / Bang: a^n − b^n has a prime factor not dividing a^m − b^m for m < n, with few explicit exceptions.
8. Linear forms in logarithms (Baker, Matveev): |b1 log α1 + … + bn log αn| > exp(−C log B) unless it is 0; makes S-unit and exponential equations effective.
9. Subspace Theorem (Schmidt, quantitative versions): solutions of S-unit equations lie in finitely many proper subspaces.
10. Thue–Siegel–Roth: |α − p/q| > q^{−2−ε} for algebraic α and all but finitely many p/q.
11. Irrationality criteria: Σ 1/a_n is irrational when a_n grows fast enough and the tails are small relative to the denominators (Erdős; Badea; Hančl); a series is rational iff its tails become eventually periodic in a suitable expansion.
12. Continued fractions and Pell: best approximations, the structure of solutions of x² − Dy² = N.
13. Chinese remainder constructions: choose residues prime by prime to force a local property at once for many moduli.
14. Covering systems: congruence classes covering ℤ (Erdős, Hough's minimum-modulus theorem, the distortion method of Balister–Bollobás–Morris–Sahasrabudhe–Tiba).
15. Erdős–Kac / Turán–Kubilius: ω(n) is concentrated around log log n with variance log log n.
16. Multiplicative functions in mean (Halász, Wirsing): mean values of bounded multiplicative functions are controlled by their pretentious distance to n^{it}.
17. Divisor-sum and anatomy-of-integers estimates (Hall–Tenenbaum, Ford): distribution of divisors, the multiplication-table problem, τ(n) concentration.
18. Exponential sums (Weyl differencing, van der Corput, Vinogradov): cancellation in Σ e(f(n)) for polynomial or smooth f.

## Combinatorics
19. Probabilistic method with alterations: a random object, then delete a few bad parts.
20. Lovász Local Lemma: if each bad event has probability p and depends on at most d others, and ep(d+1) ≤ 1, none happens with positive probability.
21. Second moment / Janson: concentration of counts of substructures; lower tail of counts of copies.
22. Martingale concentration (Azuma–Hoeffding, Talagrand): Lipschitz functions of independent choices concentrate.
23. Dependent random choice: in a dense bipartite graph a large set in which every small subset has many common neighbours.
24. Hypergraph containers: independent sets of a hypergraph with good co-degrees lie in few small containers; counts and random-set thresholds.
25. Kahn–Kalai / Park–Pham: the threshold of an increasing property is within O(log ℓ) of its expectation threshold.
26. Szemerédi regularity and counting lemmas; removal lemmas.
27. Kővári–Sós–Turán and Zarankiewicz bounds; algebraic constructions (norm graphs, projective planes).
28. Ramsey and Erdős–Szekeres arguments: monotone subsequences, pigeonhole on ordered structures, canonical Ramsey.
29. Sperner / LYM / Kruskal–Katona: extremal set families, shadows.
30. Hall's marriage theorem, König, Dilworth, Menger: matchings, chains and antichains, disjoint paths, by duality.
31. Linear-algebra method (Frankl–Wilson, Ray-Chaudhuri–Wilson, oddtown): set families with restricted intersections are bounded by dimension.
32. Polynomial method, Combinatorial Nullstellensatz, slice rank: a low-degree polynomial vanishing on a structured set forces a bound.
33. Entropy (Shearer's lemma, Han's inequality): counting via projections.
34. Additive combinatorics: Cauchy–Davenport, Kneser, Plünnecke–Ruzsa, Freiman, Balog–Szemerédi–Gowers, polynomial Freiman–Ruzsa.
35. Sidon sets and B_h sets: Singer and Bose–Chowla constructions, counting representations, the Erdős–Turán and Lindström bounds.
36. Fourier density increment (Roth, Meshulam): a dense set without a pattern correlates with a character, and densifies on a substructure.
37. Spectral graph theory: expander mixing lemma, Hoffman's bound on independent sets, interlacing.
38. Discharging and potential-function arguments: assign charges, redistribute by local rules, reach a contradiction.
39. Compression and shifting: push a set family toward a canonical form without losing the property.

## Analysis, probability, geometry
40. Duality and LP / SDP bounds (Delsarte, Lovász theta, flag algebras): a feasible dual certificate proves the bound.
41. Compactness: König's lemma, ultrafilters, the compactness theorem of first-order logic; turn "for all finite" into "infinite".
42. Baire category and measure: generic and almost-every statements; a set of measure zero or meagre misses the typical object.
43. Equidistribution (Weyl's criterion), discrepancy (Erdős–Turán inequality, van der Corput), Koksma–Hlawka.
44. Extremal polynomials (Chebyshev, Markov and Bernstein inequalities, Remez): how large a polynomial can be given its size on a set.
45. Complex analysis: Jensen's formula, Rouché, the argument principle, Phragmén–Lindelöf; zeros and growth of analytic functions.
46. Fourier analysis on ℝ and ℤ: Fejér and Beurling–Selberg majorants, Poisson summation, uncertainty principles.
47. Rearrangement and isoperimetric inequalities (Hardy–Littlewood, Pólya–Szegő, Brunn–Minkowski, Prékopa–Leindler).
48. Convexity and Jensen-type inequalities, majorization (Karamata), Schur convexity.
49. Ergodic and dynamical methods: Furstenberg correspondence, recurrence, entropy of shifts.
50. Random walks and Markov chains: hitting times, mixing, the reflection principle, renewal theory.

## Logic and computation
51. Exhaustive search of small cases, then an induction or a "minimal counterexample" argument whose base is the search.
52. SAT / ILP encodings: UNSAT is a proof of non-existence in a finite range; a solution is a witness.
53. Automata and regular structure: properties of digit expansions or sequences recognised by finite automata are decidable (Büchi; Walnut).
54. Invariants and monovariants: a quantity that a process cannot change, or can only move one way.
