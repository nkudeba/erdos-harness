# Sketch: the hexagonal constant is an upper bound for the second term, 0 < s < 2, with a power saving

Written by the loop's main agent, 2026-12-25 03:32. Status: KNOWN, dropped the same morning (`prior-art.md`). Never proved in full here.
The same construction with the same N^(11/10) error at s = 1 was posted on 20 Dec 2026 (Physics Commons issue 4425), and issue 6864 (24 Dec)
claims O(N), better than the stretch below. The o() version for all 0 < s < 2 is claimed by two preprints of Oct and Dec 2026.

Setting. S^2, normalised area sigma. For s in (0, 2) let k(x, y) = |x - y|^(-s); for s = 0 let k = log(1/|x - y|).
E_s(N) = min over N-point sets of the sum of k(x_i, x_j) over ordered pairs i != j. I_s = the energy of sigma.
Lambda = the hexagonal lattice with |v| = 1 minimal vectors, zeta_Lambda(s) = sum' |v|^(-s), continued: 6 zeta(s/2) L_{-3}(s/2).

**Target.** For 0 < s < 2 there is C_s with, for all N >= 2,

    E_s(N) <= I_s N^2 + (sqrt(3)/2)^(s/2) zeta_Lambda(s) (4 pi)^(-s/2) N^(1+s/2) + C_s N^(1+s/2 - 2/5),

and the matching statement for s = 0 (constant C_BHS, error N^(3/5)). For s = 1 this is N^2 - 1.10610... N^(3/2) + O(N^(11/10)) over
ordered pairs. arXiv:2607.08049 (July 2026) does s = 2 with error n^(11/6) log n. The conjecture is that the constant is sharp.

**Step 1, an identity.** Partition S^2 into cells Omega_i of area sigma(Omega_i) = 1/N, one point x_i in each. mu_i = N sigma restricted to
Omega_i (mass 1), rho_i = delta_{x_i} - mu_i (neutral), mu = sum mu_i = N sigma. The potential of mu is constant, so k(rho_i, mu) = 0, and

    sum_{i != j} k(x_i, x_j) = I_s N^2 + sum_{i != j} k(rho_i, rho_j) + sum_i [ k(mu_i, mu_i) - 2 k(delta_{x_i}, mu_i) ].

**Step 2, bad cells cost nothing on average.** If x_j is uniform in Omega_j, independent of the rest, E rho_j = 0, so every pair term with j
has expectation 0, and its self term has expectation -k(mu_j, mu_j) (< 0 for s > 0). So a bad cell never hurts; choosing the points one
at a time by conditional expectation makes this deterministic.

**Step 3, patches.** Cut S^2 into about K regions of diameter about K^(-1/2) with piecewise smooth boundary, each of area an integer
multiple of 1/N. In each, use the area-preserving (Lambert azimuthal) map from the tangent plane at its centre and the hexagonal lattice
with cell area matching 1/N. Good cells: images of the lattice's Voronoi hexagons that lie inside the region. The rest of the
region has area an integer multiple of 1/N and lies within O(N^(-1/2)) of the boundary: cut it into cells of area 1/N, all bad.

**Step 4, good cells.** A hexagon with its centre has no dipole, and its second moment is isotropic, so in the plane two such neutral
cells at distance r (in units of the spacing) interact like r^(-s-4), which is summable. Hence the sum over a full lattice gives a constant per cell, equal to the
zeta value (prove this: the Epstein zeta function at s < 2 is the energy of the lattice with its neutralising background).
- Strain: at distance u from the patch centre the map differs from an isometry by a trace-free strain of size O(u^2) = O(1/K).
  The hexagonal lattice is a critical point under area-preserving strain (3-fold symmetry), so the cost is O(K^(-2)) relative.
- The map's second derivatives give each cell a dipole of relative size O(N^(-1/2) K^(-1/2)); chord against tangent distance: also small.
- Interactions missing or added near the patch boundary: a cell d spacings inside misses O(d^(-s-2)), so O(1) per boundary cell.

**Step 5.** Total excess O(K^(-2) N^(1+s/2)) + O((K N)^(1/2) N^(s/2)). K = N^(1/5) balances them: N^(1+s/2-2/5).

Points to check hardest: Step 4's uniformity (all error terms with explicit dependence on K, N and r, including far pairs on the
sphere, where the planar expansion no longer applies); the area bookkeeping in Step 3 (cells of bounded diameter for the leftover);
that the self terms of good cells vary only at second order in the strain together with the pair terms; and s = 0.

Possible extensions: S^d with 0 < s < d and any lattice whose shape is critical; s = d; other surfaces of constant equilibrium density.
Low-angle grain boundaries instead of independent patches might lower the error to about N^(1/2 + s/2) (up to a logarithm).

## Stretch: error N^((1+s)/2) log N (added 03:34, sketch only)

Independent patches pay O(1) for every boundary cell. Aligned ones need not. Take rows along circles of latitude, in bands of m = N^(1/4) rows
with a constant number of points per row inside a band and half-shifts between rows.
- Inside a band the strain from the change of sin(theta) is O(m N^(-1/2)) = O(N^(-1/4)); its square costs O(N^(-1/2)) relative.
- Between bands the count changes by O(N^(1/4)), one dislocation every N^(1/4) spacings. A displacement field that locks the two lattices
  away from the cores has strain about (spacing / distance to the core), so each dislocation costs O(log N) cells, plus O(1) bad cells.
- There are O(N^(1/2)) dislocations in all, so the excess is O(N^(1/2) log N) cells' worth: N^((1+s)/2) log N.
To do: an area-preserving displacement field with these dislocations (compression couples to the long range for s < 2), and the poles.
Without locking, the same bands cost N^(1+s/2-1/3) at best (m = N^(1/3)), which is worse than independent patches.
