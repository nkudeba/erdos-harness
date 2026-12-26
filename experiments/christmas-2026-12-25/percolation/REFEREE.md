# Referee report on RESULTS.md (bounds for (3^3,4^2), (3^2,4,3,4), (3^4,6))

Referee: a second AI session, 2026-12-25, started 20:36 Toronto time. Steps 1 and 2 were done without opening `check_cert.py` or `subst2.c`.
Programs: `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\ref-perc` (temporary) and WSL `~/refperc`.

## Step 1. The proof (section 2)

I looked for a false step and found none. What I re-derived by hand, and what I did not:

| step | verdict |
|---|---|
| Lemma 1 | Correct. Needs: every edge at an interior vertex belongs to R (checked with my own lattices, step 2), translates disjoint, state = partition by connection inside R. Planarity is not needed. |
| Lemma 2, count | Correct. #{(g Lambda, lambda): g lambda e = f} = #{g in G: ge = f} = abs(Stab f), and Gamma acts freely on unoriented edges, so abs(Stab f) = abs(G/Gamma)/n_t. The weights stay Lambda-periodic after each move because Lambda is normal in G, so "changed in the same way" holds. |
| Lemma 2, steps | Correct. Order of constants: tau, then c0 and C' (both independent of K), then C with C c0 >= 2C', then K, then rho, then eps. Convexity of e^{Ks} gives the room for kappa. Up-sets with a constant event contribute exactly 0 in the finite step too, so they need no strictness. |
| Overlapping patches, negative delta | No problem: moves are successive, and each is compared with the base point w(s) with an error O(rho e^{Ks} + eps). |
| Ends with a weight 0 | Correct, but the order must be: fix sigma, take K(sigma), then rho -> 0 depending on sigma, then sigma -> 0. The text says only "small sigma, rho". |
| Lemma 3 | Correct (standard iteration; zero edges are part of the graph and enter phi as a polynomial variable). |
| Lemma 4, eta, Bernstein | Correct. The nodal bound h^{m+1} m!/4 and the lower bound of m_f are right; every bracket in "Consequence" is >= 0. |
| Certificate for one coefficient | Correct (c - d takes mass out of the finest partition only). |
| Solved ends | The isoradial angles and the three polynomial conditions are right. Weights strictly below (above) a canonical triple are dominated by p_e - nu (dominate p_e + nu) with nu = the smallest gap, which is what Theorem 3.2 (c), (e) needs. |

Small defects in the text (none changes a bound):
1. The theorem says "rational rows w^0 <= ... <= w^M". The rows are not monotone (one weight falls while another rises). It should say "a sequence of rows".
2. The one-orbit claim for the S edges of (3^3,4^2) is true but not by a map that is affine in the Z^2 drawing: affine maps give two orbits.
   The map (x,y) -> (-x + c(y), y), c(y) = number of triangle rows below y, joins them and normalises Gamma. The text does not name it.
3. The file format of the flows is not described in 2.7 or 3 (binary layout, how "up to symmetry" is encoded). A reader cannot check the flows from the text alone.
   I did not need them (step 2).

Not re-proved, taken from the literature: Kesten 1980, sharpness, Strassen, Grimmett-Manolescu Theorem 3.2 and the square-grid property of periodic
isoradial graphs. I had no web access and did not reread the last paper.

Attempt to refute Lemma 2 by computation: on the triangular lattice with three weights the critical surface a + b + c - abc = 1 is known. An admissible
direction at a critical point must not point into the subcritical side. A linear program over all delta (patches with 6 and 8 terminals, 6 weight
triples) found the minimum 0 (to 1e-9), as the lemma demands. **The test is weak:** at equal weights it still gives 0 when I falsify n_c by a factor 2.5, because small patches are far from tight.

## Step 2. Own check of the certificates: all four bounds pass

Own programs (`lat.py`, `run.py`, `up.cpp`), written from sections 2 and 3 of RESULTS.md and `cert.json` only. They ignore the author's flow files.

- **Lattices** built from my own definitions. Face tracing gives the vertex configurations 3.3.4.3.4, 3.3.3.4.4 and 3.3.3.3.6 at every vertex, degree 5, and
  n_t = (s 8, d 2), (H 2, V 1, S 2), (h 6, t 6, m 3). Every patch edge is a lattice edge of the stated type, every orbit has one type, and all lattice edges at
  interior vertices are in the patch (SS_7, EU_10, SU_8, SU_18). One orbit per type: yes (for S by the map in defect 2, tested).
- **Condition (a)**: c = sum delta_e D_e by my own sweep with integer lower and upper bounds (unit 2^-60), then an integer max-flow on all non-crossing partitions
  (16,796 or 208,012 nodes) for the lower bound of c. The flow found is re-checked for its divergence. For full degree I use the Bernstein form with the two segment
  ends directly (no interpolation, so no Lemma 4 for (3^2,4,3,4) and segment 0 of (3^4,6)); for m = 8 I use Lemma 4 with my own exact eta.
- **Condition (b)** and the ends: exact fractions.

| bound | segments | coefficients upward | smallest budget slack | verdict |
|---|---|---|---|---|
| (3^2,4,3,4) p_c >= 0.4030 | 0-7, all | 8 x 30 of 8 x 30 | 1.0e-4 | confirmed |
| (3^2,4,3,4) p_c <= 0.4254 | 0-7, all | 8 x 30 of 8 x 30 | 2.3e-4 | confirmed |
| (3^3,4^2) p_c >= 0.40873 | 0-5, all | 6 x 9 of 6 x 9 | 8.0e-7 (segment 1) | confirmed |
| (3^4,6) p_c <= 0.44266 | 0-18, all | 33 + 18 x 9, all | 5.2e-8 (segment 15, type h) | confirmed |

Tests of my own program: 5,984 values against direct enumeration of all configurations with fractions (12 random small patches), none outside the bounds.
Lowering one delta of (3^2,4,3,4), segment 3, by 1000 units (0.5%) makes 4 of 30 coefficients fail; larger changes make up to all 30 fail.

## Step 3. The author's checker `check_cert.py`

**Finding (serious for the checker, harmless for the four bounds): it certifies false statements if the certificate is malformed.** Two forgeries were accepted:
1. `"U": -10000000` (negative unit). All budgets change sign, and a flow "1 from the finest partition to every other one" passes.
   Output: `CERTIFIED SS lower p = 9/20 = 0.45`.
2. `"m": -1`. The loop over coefficients is empty, so no flow is read. Output: `CERTIFIED EU lower p = 9/20 = 0.45`, without a single flow file.

Both contradict the numerical thresholds (0.414, 0.420), and the first contradicts the confirmed upper bound 0.4254. The four real certificates have U = 10^7 or 10^8, D = 10^4 or 10^5
and m = 29, 8 or 32, so they do not use these holes. Repair: `assert U > 0 and D > 0 and m >= 1` before anything else. The sentence in section 3
"A wrong flow or a wrong delta is rejected" needs that repair.

Refused as they should be (14 damaged copies): delta changed by -1000 and +20000, one flow amount tripled, one move reversed, solved end at exactly 1/2,
homogeneous end uneven, lattice renamed (two ways), a terminal declared interior, an interior edge removed, a missing segment, two segments exchanged, one path row moved, the same patch used twice (budget).
Segments cannot fail to join, because the checker takes both ends from one list of rows. I read the rest of the program and found no other hole:
symmetrised flows, carries and overflow bounds, orbits, interior edges and the eta bound are sound.

## Step 4. Solved lattices

My program confirms all 6 validation certificates (96 segments): triangular 0.26795 < 0.347296 < 0.4332, square 0.4038 < 1/2 < 0.59498, honeycomb 0.5465 < 0.652704 < 0.74887.
This is weak evidence: the intervals are 0.17 to 0.20 wide, so an error of a few hundredths in the method would not show. The case for the bounds is the proof plus the two checks.

## Verdict

- All four bounds are right in my view, given the cited theorems.
- Not checked: the author's flow files (not needed), the cited theorems themselves, the literature values 0.3472, 0.5, 0.5418, and priority. The unread Chen-Wierman abstract
  (section 4 of RESULTS.md) must be read before anyone calls this new or best.
- Interest for a specialist: 2 of 3. The intervals shrink by a large factor, and the path version of the substitution method is the real contribution; the numbers are not sharp, two of six bounds are missing.
