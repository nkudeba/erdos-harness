# Referee report on RESULTS.md (upper bounds, eight Laves lattices)

Written 2026-12-25, 19:14 to 19:39 and 20:15 to 20:25 Toronto time. The upper-bound tables were the same in the versions of 19:13 and 20:17.

## Verdict

**All eight upper bounds hold, and so do the eight plain ones.** My own checker accepts every certificate behind the tables. I read the proof step by step and
found no error. The weakest point is the source of the published values (a thesis table, not Alm's paper). The two lower bounds that beat the published ones hold as well.

| Lattice | Plain bound (no cited theorem) | Bound with the theorem on extendable walks | Independent checker | My estimate of mu (counts to n) | Published upper bound, as quoted |
|---|---|---|---|---|---|
| D(3^2,4,3,4) Cairo | 2.1609107 | 2.1535751 | both confirmed | 2.1307 (24) | 2.16832 |
| D(3^3,4^2) prismatic pentagonal | 2.1804754 | 2.1752522 | both confirmed | 2.1505 (23) | 2.18672 |
| D(3^4,6) floret | 2.2260336 | 2.2180058 | both confirmed | 2.1927 (23) | 2.23507 |
| D(3,4,6,4) deltoidal trihexagonal | 2.8083428 | 2.7980406 | both confirmed | 2.7616 (17) | 2.82818 |
| D(3,6,3,6) dice | 2.8051302 | 2.7993425 | both confirmed | 2.7574 (17) | 2.81774 |
| D(4,8^2) tetrakis square | 4.5279310 | 4.5184299 | both confirmed | 4.4360 (12) | 4.56537 |
| D(4,6,12) kisrhombille | 4.7375804 | 4.7146779 | both confirmed | 4.6231 (11) | 4.78723 |
| D(3,12^2) triakis triangular | 5.7033970 | 5.7017833 | both confirmed | 5.5971 (10) | 5.79621 |

Proof: **correct**. Interest: **1 of 3** (eight apparently new rigorous bounds with checkable certificates, but the method is known and the gain is 0.5 to 1.6%).

## Findings, worst first

1. **The published values are second-hand.** I could not see Table 4.1 either: the thesis is only a PDF, and I was not to download files. The IOP abstract gives no numbers.
   The rows fit: my estimates from exact counts agree with the quoted "Estimate" column to within 0.006, row by row. That separates all rows except
   D(3,4,6,4) and D(3,6,3,6), whose estimates are 2.763 and 2.761. If those two were exchanged, both new bounds would still be better than either old value.
   So I am fairly sure of the comparison (about 95%, a judgement), but someone should look at Alm's paper before this is published.
2. **The certificate format was missing** from the version I started with (19:13), so nobody could have written a checker from the text. I took it from the parsing lines of
   `check_small.py` and from nothing else. The author has since added a paragraph, and it agrees with my decoder. Two things are still unsaid: the numbering starts at 0 with the
   walks of no steps, and the format of the lattice tables (number of classes; then for each class its degree and, in cyclic order, class and cell shift of each neighbour).
3. **"The least X" is not what the programs compute.** RESULTS.md says T(S,v) is the image with the least X. Both checkers take W if it is stored, otherwise the longest
   stored suffix of each candidate, and then the least of those. This is harmless: every image is sound, so the sum can only be larger. The text should say it.
4. `check_cw` accepts a file with up to 11 stray bytes at the end (it reads whole records only). The bound is not affected. `check_small.py` rejects such a file by an `assert`,
   and all its safety checks, the start condition included, are `assert`s: `python -O` would switch them off.
5. A stale sentence in the validation table says that no lower-bound program was written. The section on bridges says otherwise.
6. K and H are described loosely ("distance" is not defined). A checker does not need them.

## The proof

| Step | Judgement |
|---|---|
| 1 Step | Right. (b) keeps v off S, (c) keeps v off P. |
| 2 Refusal | Right. A valid W gives each end its own infinite path. The search refuses only when a component is exhausted, so a refusal is never wrong. Planarity is not used. |
| 3 Forgetting | Right. The new P runs back along the dropped piece. |
| 4 Blocked vertices | Right. The two exclusions (not adjacent to s_m, not adjacent to s_0) are both needed and both present. |
| 5 Short cuts | Right. S' contains only vertices that the future and P avoid, and it has the same ends, so S' is valid. A state can forbid a vertex the walk never visited, but only one that the walk cannot use later. |
| Automaton, symmetries | Right. The rules are statements about the graph alone, so every automorphism, reflections included, carries (I) from one walk to its orbit. Vertex classes are part of the walk. |
| Counting | Right. Paths are counted with the step v, so two steps into the same state count twice. M need not be irreducible. |
| Start condition | Enough. The first m_0 steps of an extendable walk are valid, hence never refused, hence stored. |
| Statement (E) | Right. Theorem 1(i) of arXiv:1307.7132 needs an infinite, locally finite, strongly connected, quasi-transitive directed graph. Undirected graphs are a special case. "Doubly extendable" means part of one two-way infinite walk, as used here. The constants are defined with a supremum over start vertices, which is what (E) needs. I read this in the abstract and in an HTML copy, through a summarising reader, not the proof. |
| Plain bounds | Right. (a) and (b) suffice for every finite walk, and no theorem is needed. |

## My checker

`chk.cpp`, written before I opened the author's checkers. Everything that decides is in exact integers.

- **Lattices.** `lat.py` grows each Archimedean tiling from its vertex type with regular polygons and exact coordinates in Z[zeta_24], finds the periods, takes the dual, and
  verifies the result as a map on the torus. All ten tables used (the eight, square and honeycomb) are isomorphic to mine, and no two of the lattices are isomorphic.
- **Walks** are named by the orbit of their first flag and their turns, not by the author's code. Two records with the same name are refused.
- **Images.** It allows every one- or two-step short cut that rule 5 allows, a larger set than the author's.
- **Result.** 19 of 19 files in `certs/`, 8 of 8 large plain ones and 8 of 8 headline ones: ACCEPTED. For all 16 large files the numbers of states, steps and refusals are the author's exactly.

I also read `check_cw.cpp` and `check_small.py` line by line and found no unsound step.

## Attacks

- **Damaged files** (98 damaged copies of two certificates, both C++ checkers; the Python checker on four of them). Rejected by both: a value lowered by 0.1%, swapped values, a repeated record, zero,
  negative, infinite or NaN values, a missing start state, a doubled denominator, and a fraction smaller by 3e-7 or more (relative).
- **Accepted, and rightly so:**
  - with one state removed (5 of 6 copies): the image is then another stored walk and the inequality still holds, so the smaller file is a valid certificate too;
  - with one value lowered by 3e-6 (7 of 12): that state had this much room.
  - My checker also accepts some files that `check_cw` refuses (a value raised by 1%, one changed code), because it knows more images or does not ask for sorted codes.
- **Wrong lattice:** the Cairo certificate is rejected by both on five other lattices.
- **Wrong rules:** four certificates made with refusals are rejected by my checker under the plain rules, as they must be.
- **Known value:** honeycomb, 1.8712215 is above sqrt(2+sqrt 2) = 1.8477591.
- **Short walks:** exact counts from every vertex class, by my own program, to the n in the table. Every bound is above the estimate.
- **Long walks:** 40,000 random doubly extendable walks of 40 steps on each of the eight lattices and the honeycomb, followed through the small certificates (12.2 million steps): never refused, never
  without an image, and the next vertex was never forbidden. Two plain certificates passed the same test, and their states held only visited vertices.

## Later improvements

A few searches found no bound for a Laves lattice after 2005. For the square lattice there are two: Couronné (arXiv:2211.16146, 2.66234) and, according to MathWorld only, a 2026 paper by Tomar with
2.65866, which I did not see. Q. He (arXiv:2508.01993) has software for Alm's method, applied to the square, cubic, triangular and hexagonal lattices, not to Laves lattices.
The author also lists two Zenodo records of late 2026 on Archimedean lattices, which I did not open. A failed search proves nothing.

## Lower bounds from bridges (not asked for)

The proof (joining, uniqueness, growth) is right. My own program (`irb.cpp`) counted the irreducible bridges again, and I checked the inequality in exact fractions with my own vector:

| Lattice | Lower bound | N | My counts equal the stored ones | F_N(x) y >= y |
|---|---|---|---|---|
| D(3,4,6,4) deltoidal trihexagonal | 2.6947504 | 25 | yes, all 310 | holds |
| D(3^3,4^2) prismatic pentagonal | 2.1137769 | 34 | yes, all 252 | holds |

I did not check the bound for D(4,6,12), which does not beat the published one.

## Not done

- Table 4.1 of the thesis and Alm's paper were not seen.
- The proof of the theorem of Grimmett, Holroyd and Peres was not read. The plain bounds do not need it.
- The large certificates that are not in the tables (K28 Cairo, K15-H3 triakis and others) were not checked.
- The Python checker was not run again on `certs/`.
- My checker is tested, not formally verified. It shares the rules of the proof with the author's checkers, but no code.

## Files

In `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\ref-saw`: `lat.py` (lattices), `chk.cpp` (checker), `cnt.cpp` (walk counts), `irb.cpp` (bridges), `dmg.py` and `atk.sh` (attacks),
and the outputs `out_small.txt`, `out_big.txt`, `out_atk.txt`, `out_cnt.txt`, `out_walk.txt`, `out_low.txt`. `out_sha.txt` holds the sha256 of the 16 large certificates. That folder is temporary: copy what should be kept.
