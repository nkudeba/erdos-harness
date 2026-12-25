# R1 target scout: problems where a new, machine-checked result looks reachable today

Scout run on 2026-12-25, about 03:05 to 03:40 Toronto time. Nothing was computed. Every probability below is my own estimate.

Each claim is tagged with how I know it:
- **[page]**: I read it on a web page or in a PDF today.
- **[page, aligned]**: read in a table whose extracted columns were shifted, and realigned by me.
- **[memory]**: I remember it and did not check it.
- **[inference]**: my own deduction from statements I read.

## 0. How the ranking was made, and what the field looks like in December 2026

**Base rates [page].** Tran & Hamid (Meta), arXiv 2612.19445 (11 Dec 2026), gave AI agents 90 minutes and 8 cores per entry on 388 standing records from 13 public tables:
- Linear and constant-weight code entries improved 17% of the time. By attention quintile the rate ran from 6% (Q1) to 38% (Q5), and Q5 entries had the largest gap to the proven bound.
- Covering arrays improved 19/40 and covering designs 32/80.
- Degree-diameter 2/43, matrix multiplication 1/46, LABS 1/48.
- Ramsey 0/64, sorting networks 0/43, circle packings 0/48.
- Best predictor: the gap to the proven bound, plus dips below neighbouring entries (AUC 0.83).
- Three quarters of all records came within 30 minutes. With no record after 45 minutes, only 5.5% later succeeded.
- 58 of 446 records were matched or beaten by others within weeks.

**Rule I applied.** Prefer tables with a wide gap between the proven bounds and with no visible AI sweep. Stop any entry after about 45 minutes without progress.

**The sweep is real [page].** In December 2026 alone, independent researchers working with Claude, Gemini or GPT posted certified results on:
- SAW connective constants for all Archimedean lattices and Z^d (J. Hernandez, Zenodo 24986341, 8 Dec; Z^3 lower bound raised again in 25551371, 22 Dec);
- degree-3 Archimedean bond percolation (Hernandez, Zenodo 25114722, 12 Dec);
- honeycomb site percolation (R. Patel, Zenodo 25162106, 13 Dec);
- square-lattice site percolation (four arXiv papers, 2611.00065 to 2612.01556);
- Z^4, BCC and FCC SAW lower bounds (anonymous, Zenodo 25523287, 22 Dec);
- qubit stabilizer codes, covering designs, MOLS, permutation and subspace codes, difference triangles.

**Shared registries searched today, as an exclusion list [page]:**
- GitHub `lefttosolve2/open-math-agents` (54,956 problems);
- GitHub `OpenRSI-Foundation/physics-commons`, which now has issues numbered above 7,100 and gets new ones daily, including on 25 Dec;
- GitHub `elder-plinius/V3R1T4S`, a "known-unknowns" bank with about 670 open claim PRs.

The ranking assumes anything listed in those registries is being worked on by someone.

---

## 1. Ranked shortlist

Score = P(new verified result in about 6 h) × interest (1 to 5).

| Rank | Target | Kind | P(6 h) | Interest | Score | Start? |
|---|---|---|---|---|---|---|
| 1 | Bond percolation p_c on the degree-5 Archimedean lattices (3³,4²), (3²,4,3,4), (3⁴,6) and their duals | science (stat-phys) | 0.6 | 3.5 | 2.1 | **START A** |
| 2 | SAW connective constants on the eight Laves lattices | science (stat-phys) | 0.65 | 3 | 1.95 | **START B** |
| 3 | (n,r)-arcs in PG(2,19) and PG(2,16) | combinatorial record | 0.3 | 3 | 0.9 | **START C** |
| 4 | Linear-code table entries in the top quintile (codetables.de) | record, fallback | 0.8 | 1 | 0.8 | fallback |
| 5 | Number of LC orbits of graph states on 13 qubits (OEIS A090899, n=13) | science (quantum info) | 0.1 | 5 | 0.5 | ambitious background run |
| 6 | Site percolation p_c on the remaining Archimedean lattices | science | 0.3 | 2.5 | 0.75* | after A (same code) |
| 7 | SAW upper bounds for BCC, FCC and diamond | science | 0.3† | 2 | 0.6 | after B (same code) |
| 8 | Common quartets: h(4) lower bound, or h(5) | phylogenetics combinatorics | 0.15 | 3 | 0.45 | optional |
| 9 | EAQECC table entries | quantum-code record | 0.3 | 1 | 0.3 | no |
| 10 | Busy-beaver variants (BBµ sizes 14 and 15, gBBi(14)) | logic | 0.1 | 3 | 0.3 | no |
| 11 | Racks and quandles of order 14 (A181769, A181770) | algebra | 0.05 | 3 | 0.15 | no |
| 12 | Involutive set-theoretic YBE solutions of size 12 | algebra | 0.03 | 4 | 0.12 | no |
| 13 | Kochen–Specker sets in dimension 3 (lower bound) | logic and quantum | 0.02 | 5 | 0.1 | no |
| 14 | Kagome bond percolation | science | contested | — | — | no; possible judge task |

\* Rank 6 is placed below rank 5 despite its higher score: it shares rank 1's program, so it costs almost nothing once A runs, but the Wierman 2022 site paper has to be read first and it may already supersede the old table.
† The probability depends on prior art I could not check (see C7).

---

## 2. Candidates in detail

### C1. Bond percolation thresholds of (3³,4²), (3²,4,3,4) and (3⁴,6) — START A

**Statement.** For independent bond percolation, prove rational numbers p_lo < p_c < p_hi that beat the best rigorous bounds, for:
- the elongated triangular lattice (3³,4²);
- the snub square lattice (3²,4,3,4);
- the snub hexagonal lattice (3⁴,6);
- their Laves duals, through p_c(G) + p_c(G\*) = 1.

**Current best.**
- [page] (3³,4²) and (3²,4,3,4): **0.3472 < p_c < 0.5000**. These come only from the inclusions (4⁴) ⊂ L ⊂ (3⁶).
  - Source: Wierman & Parviainen, *Ordering bond percolation critical probabilities*, manuscript dated 28 May 2003 (U.U.D.M. Report 2002:44), Table 1 and §2. URL: https://www.ams.jhu.edu/~wierman/Papers/Bond-Pc-ordering.pdf
  - Their text: "The authors are not aware of any previous non-trivial bounds for the (3,4,6,4), (3⁴,6), (3³,4²), and (3²,4,3,4) lattices and their duals."
- [page, aligned] Parviainen's PhD thesis (Uppsala 2004, diva2:164546), Table 4.2, has the same intervals, and **(3⁴,6): [0.3472, 0.5526]**.
- [inference] Hernandez proved (3,4,6,4) ≤ 0.5418416 (Zenodo 25114722, 12 Dec 2026). Wierman–Parviainen state the inclusion (3,4,6,4) ⊂ (3⁴,6). Together these already give **(3⁴,6) ≤ 0.5418416**, and that is the bar to beat.
- [page] Estimates, not proofs:
  - (3³,4²) ≈ 0.419640358864 and (3²,4,3,4) ≈ 0.414137856592 (Scullard–Jacobsen, arXiv 1910.12376);
  - (3⁴,6) ≈ 0.4343062 (Parviainen 2007);
  - Riordan–Walters 2007 (math/0702232) give 99.9999% *confidence* intervals, which are not proofs: [0.4194, 0.4199], [0.4139, 0.4144], [0.4341, 0.4345].

**Maintainer.** No live table. The literature is J. C. Wierman (Johns Hopkins) and coauthors; R. Parviainen. In 2026, J. Hernandez is the active competitor.

**Evidence the bounds are untouched.**
- [page] Hernandez's December bond paper treats only (4,8²), (4,6,12) and (3,4,6,4). A grep for the degree-5 lattices finds nothing.
- [page] No hits for these lattices on arXiv, Zenodo, Hexagon, physics-commons, open-math-agents or V3R1T4S (all searched today).
- [page] A web search for rigorous bounds on the snub square or elongated triangular lattices found only Riordan–Walters.

**Why it should be beatable.**
- Lower bounds only need to reach 0.3472/0.4196 ≈ 83% of the true p_c.
- Upper bounds, done on the dual, need 0.5/0.5804 ≈ 86% of the dual's true p_c.
- [page] In Nov–Dec 2026, finite-size methods on square-lattice site percolation reached 94–95% of p_c (0.56275 ≤ p_c ≤ 0.6275 against p_c ≈ 0.5927, arXiv 2612.00400). So the margin we need is modest.

**Method (first program).** `perc_phi.c`, an exact evaluator for the Duminil-Copin–Tassion quantity

  φ_p(S) = Σ over boundary edges (x,y) of S of p · P_p(0 ↔ x inside S).

- If φ_p(S) < 1 at a rational p, then p < p_c. This gives the lower bound.
- On a quasi-transitive dual, take the maximum over vertex classes; a short written lemma is needed for that case.
- Upper bounds on L come from lower bounds on L\* and duality.
- Implementation: sweep S with a frontier transfer matrix whose states are non-crossing connectivity partitions of the frontier, with the block containing 0 marked. Each boundary vertex adds to φ when it is finalised, so one pass gives φ.
- Arithmetic: outward-rounded doubles to search; exact rationals (Python `fractions` or __int128) to certify.

**Compute.**
- A box of about 12 × 12 cells has a frontier of w ≈ 14 vertices and at most about 10⁶ states (Motzkin-type growth, about 3^w / poly(w) [memory]).
- About 600 edge insertions, each giving at most 2 successor states: roughly 10⁹ state operations per evaluation, 10–30 s in C.
- 15 bisection steps make about 5 min per box size. Growing the box until the bound stalls takes at most 1–2 h on 6 threads.
- Memory is a few hundred MB.

**Verification.**
1. Run the same code on lattices with known thresholds. Every certified bound must fall on the correct side of triangular 0.347296, honeycomb 0.652704, square 0.5 and bowtie 0.404518. A violation means a bug.
2. Compare against brute-force enumeration of φ_p(S) as a polynomial on small S. A second, independently written evaluator should do this.
3. Recompute φ at the certified p in exact rational arithmetic, in a separate Python checker run with `-I`.
4. Write out the theorem hypotheses: the DCT lemma for transitive and quasi-transitive graphs, and the duality theorem for each lattice. (3⁴,6) is chiral, so check which symmetry the duality proof needs [inference: possibly an issue].

**How we would learn someone did better.**
- Zenodo: `"percolation" AND (snub OR "elongated triangular" OR "3^3,4^2")`.
- Hexagon API: `q=percolation snub`.
- arXiv: `abs:percolation AND abs:Archimedean`.
- GitHub issue search in the three registries.
- Hernandez's Zenodo uploads, which arrive about daily.

**Collision risk.** Moderate: Hernandez's substitution and max-flow code is public under MIT. He could add these lattices any day.

---

### C2. SAW connective constants on the eight Laves lattices — START B

**Statement.** Give certified upper and lower bounds on μ for self-avoiding walks on the eight non-regular Laves lattices, beating Alm 2005:
- Cairo D(3²,4,3,4), prismatic pentagonal D(3³,4²), floret D(3⁴,6);
- deltoidal trihexagonal D(3,4,6,4), dice D(3,6,3,6);
- tetrakis square D(4,8²), kisrhombille D(4,6,12), triakis triangular D(3,12²).

**Current best.** [page, aligned] S. E. Alm, J. Phys. A 38 (2005) 2055–2080, as tabulated in Parviainen's thesis Table 4.1. The alignment is confirmed by Hernandez's Table 2, which quotes Alm for the Archimedean rows.

| Lattice | Lower | Upper | Estimate |
|---|---|---|---|
| D(3²,4,3,4) | 2.09257 | 2.16832 | 2.132 |
| D(3³,4²) | 2.11289 | 2.18672 | 2.152 |
| D(3⁴,6) | 2.15481 | 2.23507 | 2.193 |
| D(3,4,6,4) | 2.69342 | 2.82818 | 2.763 |
| D(3,6,3,6) | 2.70423 | 2.81774 | 2.761 |
| D(4,8²) | 4.30471 | 4.56537 | 4.442 |
| D(4,6,12) | 4.46305 | 4.78723 | 4.624 |
| D(3,12²) | 5.37715 | 5.79621 | 5.595 |

The intervals are 3–9% wide. Compare Hernandez's Archimedean intervals after improvement: 0.6–2%.

**Maintainer.** No table: Alm 2005, plus Jensen's tables [memory].

**Evidence nothing newer exists.**
- [page] Zenodo "Laves lattice(s)" has one hit, Hernandez 24986341. He cites Alm's title but reports no Laves results.
- [page] arXiv `Laves AND self-avoiding`: none. Hexagon "Laves": 0.
- [page] GitHub: no physics-commons or open-math-agents issue. V3R1T4S has only a 4.8² claim (PR #534, Oct 2026, Archimedean).
- Caution: OEIS "Laves graph" sequences (A046944, A344040, A344071) are the 3D srs net, a different object.

**Why it should be beatable.** [page] Hernandez beat Alm's Archimedean upper bounds with Pönitz–Tittmann/Couronné memory k = 13, 14, 14, 18, 28, 30. His 4.6.12 run at k = 36 used 96.7 M states, about μ^k/12. The Laves intervals are wider than the Archimedean ones were, so smaller k should suffice.

**Compute (states ≈ μ^k/10, [inference] from his numbers).**

| Lattices | μ | k | States |
|---|---|---|---|
| Cairo, prismatic, floret | ≈ 2.15 | 24 | about 10⁷ |
| Deltoidal, dice | ≈ 2.76 | 17 | about 3 × 10⁶ |
| D(4,8²), D(4,6,12) | ≈ 4.5 | 12 | about 7 × 10⁶ |
| D(3,12²) | ≈ 5.6 | 11 | about 2 × 10⁷ |

- Each run: power iteration of 100–300 sparse mat-vecs in minutes, then an exact integer Collatz–Wielandt check.
- Lower bounds (Kesten irreducible bridges, strip transfer matrix) are harder: [page] his kagome span-21 strip was 290 M states, 43 min and 3.3 GB. Start with upper bounds.
- Laves lattices are not vertex-transitive. Automaton states must carry the vertex class (2 or 3 classes), and the certificate is a vector over all (class, state) pairs.

**Verification.**
- Separate checker: rebuild the automaton from its definition and check M·x ≤ λ·x entrywise in integers.
- Sanity checks:
  - (a) Reproduce Alm's or Hernandez's Archimedean upper bounds at small k with the same code.
  - (b) The honeycomb bracket must contain √(2+√2).
  - (c) Raw SAW counts must match OEIS A326743, A326744 and A326745 (kisrhombille SAWs from degree-12, 6 and 4 vertices, i.e. D(4,6,12)) [page]. Compute other Laves walk counts by brute force.

**Possible extra result.** Strict orderings, such as μ(dice) vs μ(deltoidal trihexagonal), whose estimates differ by only 0.002.

**How we would learn.** Zenodo `"Laves" AND ("self-avoiding" OR "connective")`, Hexagon `q=Laves`, arXiv, GitHub search, Hernandez uploads.

**Collision risk.** Moderate to high: he knows Alm's Laves rows exist, and his code (Zenodo 24625408, MIT) handles periodic lattices.

---

### C3. (n,r)-arcs in PG(2,19) and PG(2,16) — START C

**Statement.** m_r(2,q) is the largest n such that some n points of PG(2,q) have no r+1 collinear. Equivalently, the largest length of a [n,3,n−r]_q code. Find an arc one point larger than the table's lower bound.

**Current best.** [page] Simeon Ball, "Table of bounds on three dimensional linear codes or (n,r) arcs in PG(2,q)", page dated 14 Dec 2026 (latest entry: (185,12) in PG(2,17), Daskalov, Dec 2026). Open ranges, lower–upper:

| q | r = 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 19 | 68–77 | 87–96 | 105–115 | 126–134 | 147–153 | — | — | 204–210 | 225–230 | 244–250 | 267–270 | 286–290 |
| 16 | — | — | 93–97 | — | — | 144–148 | 159–164 | — | 195–199 | 210–214 | — | — |

**Maintainer.** Simeon Ball (UPC). Active contributors are R. Daskalov and, in Dec 2026, Dospayev.

**Weakness evidence.**
- [page] Dospayev, Zenodo 25132303 (12 Dec 2026): 29 new arcs for q = 17, 23, 25, 27, 29, 31, but **none for q = 16 or 19**. Whether he tried those is unknown.
- [page] m_9(2,11) = 89 was settled 6 Dec (Zhang), so small q is closed.
- Gaps of 3–10 at q = 19 sit in the "large gap" regime that Meta found most yielding.

**Compute.**
- Tabu or simulated-annealing search over unions of orbits of a prescribed group: a Singer subgroup (q²+q+1 = 381 = 3·127 for q = 19; 273 = 3·7·13 for q = 16), or stabilisers of a conic, a triangle or a subplane.
- Each move updates the q+1 line counts of the touched points: about 10⁷ moves/s/core.
- One hour on 6 cores is about 10¹⁰ to 10¹¹ moves per entry.

**Verification.** A 20-line independent checker: count points on all q²+q+1 lines, exactly.

**How we would learn.** Ball's page date, Zenodo `"arcs" AND "PG(2"`, arXiv `abs:arc AND abs:"projective plane"`.

**P.** About 0.3 for at least one new arc in 6 h. This is my guess: Dospayev's batch shows q ≥ 17 still yields, but q = 19 may have resisted him.

---

### C4. Linear-code table entries in the top quintile (fallback)

**Statement.** Improve a lower bound on d for some [n,k]_q entry of codetables.de (M. Grassl), choosing entries with a large gap and a dip below their neighbours.

**Current best.** Per entry, on the live table.

**Evidence and P.** [page] Meta measured 38% of Q5 entries improved per 90-minute session. About 4,500 of 29,185 checkable entries are expected to yield. With 4 attempts, P ≈ 0.85.

**Interest.** Low: one-off records, and 58 of 446 were overtaken within weeks.

**Compute.** 45 minutes per entry, quasi-cyclic or constructions X/XX.

**Verification.** Independent minimum-distance computation (Brouwer–Zimmermann; no Magma here, so a C implementation).

**How we would learn.** The codetables.de entry history page, and Zenodo or arXiv searches for "new linear codes".

---

### C5. LC orbits of 13-qubit graph states (OEIS A090899(13)) — ambitious background run

**Statement.** Count the local-complementation orbits of connected graphs on 13 vertices. These are the indecomposable self-dual additive GF(4) codes of length 13 up to equivalence, the entanglement classes of 13-qubit graph states under local Clifford operations.

**Current best.** [page]
- OEIS A090899: 1, 1, 1, 2, 4, 11, 26, 101, 440, 3132, 40457, **1274068** (n = 12). References: Danielsen, Glynn–Maks.
- A web search finds databases only "up to 12 vertices".
- The Zenodo record dated 25 Dec 2026 (Jung, 25616542) counts orbits only for distance-hereditary graphs with prime leaves, up to n = 14. It is not the general count.
- The pivot-orbit analogue A156800 (keyword `hard`) also stops at n = 12 [page].

**Maintainer.** OEIS. Classification by L. E. Danielsen and M. G. Parker, about 2005–2006 [memory].

**Compute (arithmetic).**
- Every orbit on 13 vertices contains a graph G with G − v in a 12-vertex orbit representative. LC at w ≠ v commutes with deleting v [inference, elementary].
- Candidates: 1,274,068 × 2¹² = 5.2 × 10⁹ extended graphs, reduced by the automorphism group of each representative.
- An LC-invariant hash at about 10 µs per graph is 5.2 × 10⁴ s, about 2.4 h on 6 cores. Collisions then need full orbit comparison.
- Expected answer: about 10⁸ orbits. The growth ratio rose from 13.5 to 31 between n = 10→11 and 11→12 [inference].
- Storage: about 10⁸ × 16 bytes = 1.6 GB.

**Verification.** Mass formula: Σ over all classes of 6ⁿ n!/|Aut(C)| = Π_{i=1}^{n} (2^i + 1) [memory: check the exact form]. This is an independent global check, and it needs |Aut| for each class.

**How we would learn.** OEIS A090899 b-file and edit history; arXiv `abs:"self-dual additive" AND abs:"13"`; Zenodo "local complementation".

**P(6 h).** About 0.1; about 0.3 in 18 h. Interest is high.

---

### C6. Site percolation on the remaining Archimedean lattices (follows A)

**Current best.**
- [page] Honeycomb (6³): **0.677795 < p_c < 0.717330** (Patel, Zenodo 25162106, 13 Dec 2026). The abstract says this beats "Wierman's 2022 interval". **Honeycomb is swept.**
- [page, aligned] Parviainen's thesis Table 4.3:

  | Lattice | Lower | Upper | Estimate |
  |---|---|---|---|
  | (4,8²) | 0.707101 | 0.799971 | 0.729724 |
  | (4,6,12) | 0.721731 | 0.818981 | 0.747806 |
  | (3,4,6,4) | 0.5209 or 0.5 | ? | 0.621819 |

  Several other rows have lower bound 0.5. These numbers predate Wierman 2022, which I have **not** read and which may supersede them.

**Method.** The site variant of `perc_phi.c` (a flag change). Site duality uses the matching lattice, not the planar dual.

**Next check.** Find Wierman 2022 (site bounds, Archimedean) before spending compute.

**Collision.** Patel's code is public, and the square-site authors are active.

---

### C7. SAW upper bounds for BCC, FCC and diamond (follows B)

**Current best.**
- [page] Lower bounds μ(BCC) > 6.43788637 and μ(FCC) > 9.85876670 (anonymous, Zenodo 25523287, 22 Dec 2026). Estimates quoted there: 6.530511501(84) and 10.03705785(14). Its abstract gives no bulk upper bounds.
- [page] A web search found no published upper bounds.

**Prior art, unchecked.** Fisher–Sykes (1959) or Alm (1993) may have printed upper bounds for these lattices [memory, uncertain]. The trivial bounds are Δ−1 = 7, 11, 3.

**Compute.** Small for diamond (μ ≈ 2.88 [memory]; k = 18 is about 2 × 10⁷ states). BCC and FCC only reach k ≈ 8–9.

**Use.** Only after reading Alm 1993's table.

---

### C8. Common quartets of several phylogenetic trees: h(4) and h(5)

**Statement.** h(k) is the least n such that any k binary trees on the same n leaves display a common quartet.

**Current best.**
- [page] h(3) = 14 (Jandhyala, v2, Zenodo 24406672; also Yorke & Valyu DeepResearch).
- [page] h(4): 22 ≤ h(4) ≤ 55, or < 41 using an error-free form of a cited theorem.
- [page] Yorke & Valyu *state* 23 ≤ h(4) ≤ 28, by four trees on 22 leaves and a dynamic programme. Jandhyala writes: "We have not checked these proofs."
- [page] h(5) ≥ 34 from the 33-leaf caterpillar family F5. A 41-leaf symmetric search was undecided after 20 minutes.

**Targets.**
- (a) Four trees on 23 or more leaves with no common quartet: SAT with an order-4 symmetry, on 6 threads for hours.
- (b) Independent verification of the 22-leaf example and of the claimed upper bound of 28, which is valuable even if not novel.

**P.** About 0.15. SAT is hard here: the author's 22–25-leaf runs were undecided after 10–20 minutes.

**Verification.** Check all C(n,4) quartets directly. LRAT proofs for any UNSAT claim.

---

### C9 to C14 (brief)

- **C9. EAQECC tables** [page]: 11,043 entries with k ≥ 1, unchanged since 15 Oct 2026 per arXiv 2611.32126. Partly swept by VerifyHash (15 Dec) and arXiv 2610.41183. P 0.3, interest 1.
- **C10. Busy-beaver variants** [page, bbchallenge wiki via WebFetch]:
  - BBµ over M(PRF): size 14 ≥ 32 (109 holdouts), size 15 ≥ 32 (589 holdouts);
  - gBBi(14) ≥ 9,874,580;
  - MBB(8) ≥ 3,394, with two cryptids.
  - The community is very active, so holdouts get closed within days. P 0.1.
- **C11. Racks and quandles of order 14** [page]: OEIS A181769 and A181770 stop at n = 13. Vojtěchovský–Yang (arXiv 1911.04991) Problem 6.1. Their n = 13 case took about two weeks. P 0.05.
- **C12. Involutive YBE solutions** [page]: size 11 was enumerated (arXiv 2501.14363), though OEIS A290887 still stops at 10. Only size 12 would be new. P 0.03.
- **C13. Kochen–Specker sets in dimension 3** [memory]: minimum size between 24 and 31, via SAT (Li–Bright–Ganesh). Raising the lower bound needs CPU-years. P 0.02.
- **C14. Kagome bond percolation** [page]: Wierman 2017 has 0.522551 < p_c < 0.526490. physics-commons issue #2409 claims 0.52425005 < p_c < 0.52459190. Contested. A useful *judge* exercise for the harness (verify someone's certificate), not a new result.

---

## 3. Swept or dead in 2025–26: do not start

Each item carries the evidence I saw.

- **Ramsey lower bounds**: arXiv 2603.09172 sweep; Meta 0/64.
- **Covering designs, covering arrays, difference triangle sets**: Dec 2026 posts by VerifyHash, Garcia-Milà and Vander Galien.
- **Subspace and permutation codes**: Vander Galien, 21 Dec.
- **MOLS**: de Messieres, 21 Dec.
- **No-three-in-line, including 3D.**
- **Snake-in-the-box, dimensions 9–13**: Jul 2026.
- **Superpermutations, n ≥ 9**: Sep–Oct 2026.
- **Schur numbers.**
- **Scholz addition-chain conjecture**: Hexagon, 15 Dec.
- **Matrix multiplication and degree-diameter**: Meta 1/46 and 2/43.
- **SAW constants**:
  - square: Tomar μ₂ < 2.6586513, Nov 2026;
  - triangular, cubic, all Archimedean lattices, Z^d: Hernandez, Dec;
  - Z⁴, BCC and FCC lower bounds: anonymous, 22 Dec.
- **Percolation**:
  - degree-3 Archimedean bond: Hernandez, 12 Dec;
  - honeycomb site: Patel, 13 Dec;
  - square site: arXiv 2611.00065, 2611.01212, 2612.00400, 2612.01556;
  - oriented site percolation and Stavskaya: Hernandez.
- **Other Hernandez topics**: Hamiltonian-cycle, acyclic-orientation, hard-core Z³ and Bak–Sneppen constants.
- **Qubit stabilizer code table**: Turgut, Zenodo 25108366 (112 codes, 11 Dec), plus many VerifyHash records on 19–20 Dec.
- **Phylogenetics h(3)**: settled.
- **The open-math-agents physics list (77) and biology list (49)** act as exclusions. They include:
  - Bell-polytope facets;
  - kagome, cubic and square percolation; oriented bond percolation;
  - poly-omino, -hex, -iamond and -cube growth;
  - the cubic dimer and honeycomb monomer–dimer constants; diamond ice entropy;
  - Hénon entropy and attracting orbit; Lorenz dimension and exponent;
  - central configurations; four-state perfect-phylogeny obstructions;
  - tanglegram crossing number; transposition diameter of S18; ranked SPR diameter.
- **The physics-commons square-SAW problem (#97) and the V3R1T4S SAW and percolation banks** are taken as claimed territory.

---

## 4. The three starts: first programs

**START A: `perc_phi.c` plus `check_phi.py`.**
1. Input: a periodic planar lattice as a unit cell (vertex classes; edges with translation offsets), a finite set S (m × n cells around a chosen root), and a rational p.
2. Frontier transfer matrix over non-crossing partitions with the root's block marked. Accumulate p · P(root ↔ x) as each boundary vertex x is finalised. Output φ_p(S) with outward rounding.
3. Bisect p to the largest value with φ < 1. Lower bound on p_c(L) = that p. Upper bound = 1 − (the same quantity on L\*).
4. Validate against triangular, honeycomb, square and bowtie (exact thresholds), and against brute force on 3 × 3 boxes.
5. Run (3³,4²), (3²,4,3,4) and (3⁴,6), then the Laves duals.
6. `check_phi.py` recomputes φ in exact `Fraction`s for the final S and p. It shares no code with the C program.

First milestone: any p_lo > 0.3472 for (3³,4²).

**START B: `laves_saw.c` plus `check_cw.py`.**
1. Periodic graph with vertex classes. Build the Pönitz–Tittmann/Couronné memory-k automaton (states = walk suffixes that can still close a loop of length ≤ k, keyed by vertex class and relative geometry).
2. Sparse power iteration. Round the vector to integers; certify λ = max_i (Mx)_i / x_i as an exact fraction.
3. Validate: (a) the honeycomb bracket contains √(2+√2); (b) reproduce one of Hernandez's Archimedean upper bounds at the same k; (c) walk counts against OEIS A326743–5.
4. Run Cairo, prismatic and floret first (μ ≈ 2.1–2.2, k up to 24), then dice and deltoidal (k ≈ 17), then the high-μ three (k ≈ 11–12).

First milestone: any upper bound below Alm's, e.g. D(3²,4,3,4) < 2.16832.

**START C: `arcs_search.c` plus `check_arc.py`.**
1. PG(2,q) for q = 19 (prime field) and q = 16 (GF(16) tables).
2. Choose a group G (a Singer subgroup, or the stabiliser of a conic, triangle or Baer subplane for q = 16). Search unions of G-orbits by tabu, maximising |set| subject to every line meeting the set in ≤ r points.
3. Targets: q = 19 with r = 5 (69 needed), 9 (148), 12 (205), 13 (226), 15 (268), 16 (287); q = 16 with r = 7 (94), 10 (145), 13 (196).
4. Stop each target after 45 minutes without progress (Meta rule).
5. `check_arc.py`: independent field arithmetic, all lines, exact counts.

---

## 5. Venue checks before claiming anything

Tools are in the scratchpad (`C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\tools\`). Run them with the real `python.exe -I -X utf8`.

- `zen.py '<query>'`: Zenodo, newest first.
- `hexq.py '<words>'`: Hexagon `/api/v1/works?q=`. robots.txt allows this path.
- `arx.py '<arXiv query>'`.
- `oeis.py A…` and `oeisq.py '<query>'`.
- GitHub issues: `curl -G https://api.github.com/search/issues --data-urlencode "q=repo:OpenRSI-Foundation/physics-commons <words>"`, and the same for `lefttosolve2/open-math-agents` and `elder-plinius/V3R1T4S`. Unauthenticated: 10 queries per minute.
- Also check Ball's arcs page date, codetables.de, and Hernandez's latest Zenodo records.

---

## 6. Verified on a page today vs remembered

**Verified on a page today:**
- the Meta base rates;
- the Wierman–Parviainen 2003 statement and Table 1;
- Parviainen's thesis Tables 4.1 to 4.3 (with alignment caveats);
- Hernandez's SAW and bond papers and their scope;
- Patel's honeycomb site bounds;
- the anonymous BCC/FCC lower bounds;
- Ball's arcs page (14 Dec) and Dospayev's 25132303;
- Jandhyala's h(3)/h(4) paper, including the Yorke–Valyu claim;
- OEIS A090899, A156800 and A326743–5; A181769 and A181770; A290887;
- the bbchallenge wiki values;
- the registry search results;
- Scullard–Jacobsen estimates and Riordan–Walters intervals (as quoted in Hernandez's references and earlier reads).

**Remembered or inferred, not checked:**
- the frontier state-count growth;
- the mass formula for self-dual additive codes;
- Danielsen–Parker as the source of n = 12;
- Fisher–Sykes or Alm 1993 upper bounds for 3D lattices;
- the diamond μ estimate;
- the KS dimension-3 bounds;
- whether the duality theorem's hypotheses cover the chiral (3⁴,6);
- the implied (3⁴,6) ≤ 0.5418416 (an inference from two read statements);
- every probability and timing estimate in this file.
