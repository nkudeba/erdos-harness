# Rigorous bounds for bond percolation on (3^3,4^2), (3^2,4,3,4) and (3^4,6)

## 1. Certified bounds (kept current; last update 22:15)

"Certified" means that `python -I check_cert.py <certificate folder>` accepted every segment: exact integers and fractions, no code shared with the search.
Section 2 has the proof that such a certificate gives the bound. Nobody outside this session has reviewed it. These bounds improve on the bounds we found (section 4).

| lattice | published lower | **certified lower** | **certified upper** | published upper | numerical estimate (not a proof) |
|---|---|---|---|---|---|
| (3^3,4^2) | 0.3472 | **0.40873** | **0.43093** | 0.5 | 0.41964 |
| (3^2,4,3,4) | 0.3472 | **0.403** | **0.4254** | 0.5 | 0.41414 |
| (3^4,6) | 0.3472 | **0.42765** | **0.44266** | 0.5418416 (implied), 0.5526 (stated) | 0.43431 |

Checker output for these bounds (all verdicts: `check_logs/CERTIFIED.txt`; full logs: `check_logs/<NAME>.txt`):

    CERTIFIED EU lower p = 40873/100000 = 0.40873  cert.json sha256 969b33cbb16f7ecf
    CERTIFIED SS lower p = 403/1000 = 0.403  cert.json sha256 00c97853e0dad95e
    CERTIFIED SS upper p = 2127/5000 = 0.4254  cert.json sha256 094f1afa8fec1fed
    CERTIFIED (ranges together cover segments 0..18) SU upper p = 22133/50000 = 0.44266  cert.json sha256 c90d016489f63e2a
    CERTIFIED EU upper p = 43093/100000 = 0.43093  cert.json sha256 845101c04b50b87e
    CERTIFIED SU lower p = 8553/20000 = 0.42765  cert.json sha256 6855822d3dd3107c

The last two (22:15) were also checked by the referee's own program (`referee/`, its own lattices, sweep and max-flow, ignoring our flow files): all 6 and all 20 segments
accepted. `SU_18_lower` needed two repairs before our checker accepted it, both of segments only, no change to the checker: segment 17 had less slack than its rounding cost
(an older build of the search lacked the rounded-budget test) and was recomputed with the unit 1e-8, as for `SU_18_upper`; segment 19 had damaged flow files (refused also
on the certificate before any repair, probably from a restart) and was recomputed the same way.

**Validation on solved lattices** (same two programs, patches with 8 terminals, so wide intervals). Every bound is on the right side:

| lattice | known p_c | certified lower | certified upper |
|---|---|---|---|
| triangular | 0.347296 | 0.26795 | 0.4332 |
| square | 0.5 | 0.4038 | 0.59498 |
| honeycomb | 0.652704 | 0.5465 | 0.74887 |

## 0. Prediction (written 2026-12-25 03:48, before any program was run)

Method chosen: *differential substitution*. Move the edge weights along a path from the homogeneous model on L to an exactly
solved model on the same vertex set (Z^2 at 1/2, or the triangular lattice at 2 sin(pi/18)). At every point of the path the
direction of motion must be stochastically increasing on the connection partitions of a finite patch R. That is a finite linear
program / max-flow on the lattice of non-crossing partitions of the terminals of R. Patches may overlap, because the moves are
infinitesimal; this is the difference from the classical one-step substitution method.

| lattice | known bounds | numerical estimate (not a proof) | predicted certified interval |
|---|---|---|---|
| (3^3,4^2) | 0.3472 .. 0.5 | 0.41964 | 0.412 .. 0.427 |
| (3^2,4,3,4) | 0.3472 .. 0.5 | 0.41414 | 0.405 .. 0.423 |
| (3^4,6) | 0.3472 .. 0.5418 | 0.43431 | 0.420 .. 0.450 |

Reason for not using phi_p(S) < 1: its deficit decays like (log n / n)^(3/4), and published runs with n about 15 stop near 95% of p_c
(0.399 here). The substitution error is second order in the distance to the solved model.

Probabilities: at least one bound better than the known one, certified twice: 90%. All six: 75%. Every interval narrower than 0.03: 55%.

## 0a. Status note, 2026-12-25 17:05 (after the outage 04:35-17:00)

This note records where the work stood when the session went down. Later sections supersede it.

- **Certified for the three target lattices: nothing yet.** Every number in the table below is floating-point search output.
- **Certified so far:** one validation bound on the triangular lattice, p_c <= 2161/5000 = 0.4322 (true value 2 sin(pi/18) = 0.34730),
  from the certificate `TR_a_upper` written by `subst2.c` and confirmed in exact integer arithmetic by `check_cert.py`
  (`python -I check_cert.py <dir>/TR_a_upper`, 10 segments, 190 flows). The matching lower certificate `TR_a_lower` failed on 7 of 20
  segments (path too coarse for the margin) and is not a bound.
- **Method:** differential substitution, section 0. Search: `subst2.c` (C, floating point). Checker: `check_cert.py` (Python, integers and
  fractions, own lattice definitions, no shared code).
- **Not done yet:** square and honeycomb validation, brute-force comparison, the written proof, certificates for the targets.

| lattice | patch (terminals, interior vertices, edges) | solved model at the other end | lower (search) | upper (search) |
|---|---|---|---|---|
| (3^3,4^2) | EU_10 (12, 10, 41) | isoradial, H=.47 V=.53 S=.2846 | 0.411459 | 0.427965 |
| (3^2,4,3,4) | SS_12 (12, 12, 45) | Z^2 at 1/2 | 0.4105 at step 3 of 4, interrupted | 0.418858 |
| (3^2,4,3,4) | SS_7 (10, 7, 30) | Z^2 at 1/2 | 0.404955 | 0.423934 |
| (3^4,6) | SU_18 (12, 18, 60) | isoradial (3,4,6,4) | 0.430893 | interrupted at the start |
| (3^4,6) | SH_d (12, 7, 42) | triangular at 2 sin(pi/18) | 0.409358 | 0.458798 |

## 2. The argument

### 2.1 Setting

L is one of the three lattices, drawn on the vertex set Z^2. (Every vertex of an Archimedean lattice looks the same, so L is
vertex-transitive.) E is its edge set, sometimes with extra "auxiliary" edges that have weight 0 in L. Edges have types t. Gamma ~ Z^2 is a
group of period translations; n_t is the number of type-t edges per period cell. G is a group of type-preserving automorphisms that contains
Gamma with finite index, normalises it, and **acts transitively on the edges of each type**. A weight vector w = (w_t) gives the product
measure P_w in which a type-t edge is open with probability w_t. "Percolates" means: an infinite open cluster exists almost surely
(probability 0 or 1 by ergodicity).

`check_cert.py: check_counts` verifies n_t, that the listed maps are automorphisms, and that each type is one orbit.

| code | lattice | types (n_t) | period |
|---|---|---|---|
| EU | (3^3,4^2) | H horizontal (2), V square rows (1), S slanted (2) | (1,0),(0,2) |
| SS | (3^2,4,3,4) | s edges of Z^2 (8), d diagonals (2) | (2,0),(0,2) |
| SU | (3^4,6) | h hexagon (6), t triangle with no hexagon neighbour (6), m between two hexagon-adjacent triangles (3) | (7,0),(4,1) |
| TR, TQ, HC | validation: triangular; square inside triangular; honeycomb inside Z^2 | | |

Removing the m edges from (3^4,6) leaves (3,4,6,4): each m edge separates two triangles whose union becomes a square with sides h,t,h,t.

A **patch** R is a finite subgraph with interior vertices I(R), all of whose edges belong to R, and terminals T(R). The state of R is the
partition of T(R) by connection inside R. pi <= sigma means sigma is coarser. For edge weights u on R let P_u be the law of the partition and

  D_e(u) = d P_u / d u_e = P_u( . | e open) - P_u( . | e closed).

A signed measure mu on partitions is **upward** if mu(all) = 0 and mu(A) >= 0 for every up-set A. These measures form a closed convex cone. If
mu = nu1 - nu2 for probability laws, upward means that nu1 stochastically dominates nu2. Moving nonnegative mass from a partition to a coarser one is upward.

### 2.2 Lemma 1 (finite substitution)

*Let Lambda be a finite-index sublattice of Gamma so sparse that the translates R + lambda are vertex-disjoint. Change the edge weights in
each R + lambda in the same way, from u to u', and nothing else. If P_{u'} - P_u is upward, then "percolates" is preserved from u to u'.*

Proof. Given the states of all R + lambda and the edges outside them, whether an infinite cluster exists is determined, and it is increasing in
both: an infinite cluster has infinitely many vertices, each patch has boundedly many, and a cluster can leave a patch only through its
terminals, so the cluster is infinite iff it is infinite after every patch is replaced by the partition of its terminals. The patches are
independent of each other and of the outside. By Strassen's theorem on a finite poset, couple each patch state under u below its state under u',
independently over lambda. QED

### 2.3 Lemma 2 (path)

*Let w(s), 0 <= s <= 1, be piecewise linear with all weights in [tau, 1-tau], tau > 0. Suppose that on each linear piece there are patches R_i
and numbers delta_{i,e} (e in R_i) with*
*(a) sum_e delta_{i,e} D_e(w(s)) is upward for every s in the piece and every i;*
*(b) sum_i sum_{e in R_i of type t} delta_{i,e} <= n_t dw_t/ds for every type t.*
*Then there is K such that for all small rho > 0: if w(0) + rho percolates, then w(1) + rho e^K percolates (rho added to every edge weight).*

Proof. *Symmetrisation.* Let Lambda = N Gamma with N large, so that Lambda is normal in G and Lemma 1 applies to gR for each g in G. For g in G/Lambda
let M_{g,eps} add eps delta_e/|G/Gamma| to the weight of g lambda e for all lambda in Lambda, e in R. After all g have been used once, an edge f of
type t has gained (eps/|G/Gamma|) sum_{e of type t} delta_e #{g in G : ge = f} = eps (|Stab f|/|G/Gamma|) sum_{e of type t} delta_e. G/Gamma acts
transitively on the n_t classes of type-t edges and Gamma acts freely on edges, so |Stab f| = |G/Gamma|/n_t. The gain is
(eps/n_t) sum_{e of type t} delta_e, and by (b) the gains of all patches together are at most eps dw_t/ds. Raising weights further is always allowed.

*Strictness.* Let A be an up-set of partitions whose event is not constant on configurations of R. By Russo's formula sum_e D_e(w)(A) is the
derivative of P(A) when all weights grow together. It is positive for weights in (0,1), and by compactness it is >= c0 > 0 for all such A and all
weights in [tau/2, 1-tau/2]. If the event is constant, every D_e(A) = 0.

*Steps.* Run u(s) = w(s) + rho e^{Ks}, that is, use delta_e + kappa with kappa = C rho e^{Ks}. Moving the base point from w(s) to a point at
distance O(rho + eps) changes sum delta_e D_e(A) by at most C'(rho e^{Ks} + eps), and the finite step differs from its linear part by O(eps^2).
The extra kappa contributes at least kappa c0. Fix C with C c0 >= 2C', then K large enough that the extra direction kappa fits into the
derivative K rho e^{Ks} of the added term, then rho small enough that u stays in [tau/2, 1-tau/2], then eps small compared with rho. Every one of the
finitely many moves then satisfies the hypothesis of Lemma 1 exactly. QED

Patches of different moves may overlap: the moves are done one after another. That is the difference from the classical substitution method.

### 2.4 Lemma 3 (strictly subcritical is an open condition)

*Let w be periodic weights whose clusters have exponentially decaying size, on a locally finite periodic graph; edges of weight 0 may be present.
Then some r > 0 exists such that w + r (added to every weight, the zero ones included) does not percolate.*

Proof. For a finite set S containing v let phi_w(v,S) = sum over edges xy with x in S, y not in S of w_{xy} P_w(v <-> x inside S). By exponential decay, for each of
the finitely many vertex classes there is a box S_v with phi_w(v,S_v) <= 1/2. phi is a polynomial in finitely many weights, so phi <= 3/4
persists for w + r with r small. If v is joined to distance k*l, where l bounds the reach of all S_v, explore the cluster C of v inside S_v: some
open edge xy leaves S_v with x in C, and y is joined to distance (k-1)l from itself off C. The edges off C and xy are independent of C, so the
probability is at most (3/4)^k (Duminil-Copin and Tassion, Comm. Math. Phys. 343 (2016) 725-745, use the same iteration). QED

### 2.5 Theorem (what a certificate proves)

*Let a certificate consist of rational rows w^0, ..., w^M in the order of the path (not monotone in general), with weights in (0,1) except that some may be 0 at one end row.*

**Lower bound.** *If w^0 = p on L (auxiliary edges 0), (a) and (b) hold on every segment, and w^M is strictly subcritical, then p <= p_c(L).*
Proof. Fix small sigma first, then rho small depending on sigma, and apply Lemma 2 on [sigma, 1-sigma], where all weights are bounded away from 0 and 1. As sigma, rho -> 0 the end w(1-sigma) + rho e^K tends to
w^M, so by Lemma 3 it does not percolate. Hence w(sigma) + rho does not percolate. It dominates L at p - O(sigma), so p - O(sigma) <= p_c(L).
(If no weight vanishes at an end, sigma = 0 works.) QED

**Upper bound.** *If w^0 is strictly supercritical, (a) and (b) hold, and w^M = p on L, then p >= p_c(L).*
Proof. Suppose p < p_c(L). L is vertex-transitive, so clusters of L at p decay exponentially (sharpness: Menshikov; Aizenman and Barsky;
Duminil-Copin and Tassion, cited above, for every locally finite infinite transitive graph). By Lemma 3 the points w(1-sigma) + rho e^K do not
percolate for small sigma, rho. By Lemma 2 neither does w(sigma) + rho, but that is within O(sigma) of a strictly supercritical model: a contradiction. QED

No planar duality is used, and neither is planarity of the patches.

### 2.6 The solved models

**Z^2 at 1/2** (H. Kesten, Comm. Math. Phys. 74 (1980) 41-59). Bond percolation on Z^2 has exponential decay for s < 1/2 and percolates for s > 1/2. Used for
(3^2,4,3,4) with d = 0. The end row has s = 1/2 -+ 2/10000. For the upper bound d >= 0 only helps.

**Isoradial models** (G. Grimmett and I. Manolescu, *Bond percolation on isoradial graphs: criticality and universality*, Probab. Theory Related
Fields 159 (2014) 273-327, arXiv:1204.0505, Theorem 3.2, read in the arXiv version). G is planar, drawn with straight edges, and every bounded
face is inscribed in a circle of radius 1 whose centre is inside the face. theta_e is the angle that e subtends at that centre and
p_e/(1-p_e) = sin((pi-theta_e)/3)/sin(theta_e/3). *If G has the bounded-angles property (all theta_e in [c, pi-c]) and the square-grid property, then for
every eps > 0 the weights p_e - eps give exponential decay of cluster size (part c), and p_e + eps give an infinite cluster (part e).* Section 4.3.2 there
proves the square-grid property for every isoradial embedding of a connected periodic planar graph. Two embeddings are used.

- *(3,4,6,4)*, end of the (3^4,6) paths. Regular hexagons, triangles and rectangles, all of circumradius 1: theta_h = pi/3 (hexagon), theta_t = 2pi/3
  (triangle), and a rectangle with sides h, t has theta_h + theta_t = pi. All faces contain their centres, two angles occur, the graph is periodic
  and connected. The formula gives h = sin(2pi/9)/(sin(2pi/9)+sin(pi/9)) = 1 - 2 sin(pi/18) = 0.652703... and t = 2 sin(pi/18) = 0.347296..., the root in
  (0,1) of 3q - q^3 - 1 = 0. That polynomial increases on (0,1), so the checker decides h < 1 - q or h > 1 - q, and the same for t, by its sign.
- *(3^3,4^2)* with angles theta_H, theta_V = pi - theta_H, theta_S = pi - theta_H/2, for any theta_H in (0, pi). Rows of rectangles alternate with rows of isosceles
  triangles, all inscribed in unit circles. The triangles are acute, so all centres are inside the faces. Three angles occur, all in (0, pi). The formula
  gives H + V = 1 (rectangle) and H + 2S - H S^2 = 1 (the star-triangle condition, because the angles of the triangle sum to 2pi). Conversely each H in
  (0,1) occurs. If H + V < 1 and H + 2S - H S^2 < 1, raise H slightly to a critical triple that is larger in all three coordinates, so (H,V,S) is
  strictly subcritical. With both signs reversed it is strictly supercritical. The checker tests these two rational inequalities.

### 2.7 Checking (a) on a whole segment

On a segment put w_t(z) = mid_t + z h_t, -1 <= z <= 1. For an edge e and a configuration f of the other edges, D_e moves the mass
m_f(z) = product over f of w or 1-w from the partition with e closed to the coarser one with e open. So sum_e delta_e D_e has polynomial
coefficients of degree at most |E(R)|-1 in z.

**Lemma 4.** *Let x_e = |h_e|/min(mid_e, 1-mid_e) < 1, and let J m_f be the interpolant of m_f at m+1 equally spaced points of [-1,1]. Then
|m_f - J m_f| <= eta m_f with eta = (2/m)^{m+1} (m!/4) e_{m+1}(x) prod_e (1+x_e)/(1-x_e), where e_{m+1} is the elementary symmetric polynomial. If m >= |E(R)|-1, eta = 0.*
Proof. m_f(z) = m_f(0) prod(1 + y_e z) with |y_e| <= x_e. So |m_f^{(m+1)}|/(m+1)! <= m_f(0) e_{m+1}(x) prod(1+x_e), and m_f(z) >= m_f(0) prod(1-x_e). The nodal
polynomial of m+1 points with spacing 2/m is at most (2/m)^{m+1} m!/4 in absolute value. QED

**Consequence.** If the interpolant of sum_e delta_e D_e is upward on the segment, then so is sum_e (delta_e + eta|delta_e|) D_e. The difference is
sum_e sum_f [delta_e (m_f - J m_f) + eta |delta_e| m_f] (move from e closed to e open), and every bracket is >= 0. The interpolant is upward on the whole
segment if its m+1 Bernstein coefficients are, because these are combined with nonnegative weights. Budget (b) is charged with delta_e + eta|delta_e|.

**Certificate for one coefficient c.** A list of moves (pi, sigma, amount > 0) with sigma coarser than pi has a divergence d. If d <= c at every partition except the
finest one, and c has total mass 0, then c - d moves mass out of the finest partition only. So c - d is upward, d is upward, and c is upward. The moves are listed up to the
symmetry group of the patch: c is invariant because delta is constant on orbits, and averaging the moves over the group gives an invariant list.
A partition that the patch cannot realise has c = 0 and is allowed as an intermediate station.

### 2.8 What is computed twice

- `subst2.c` (floating point) finds the path, the delta and the flows. Nothing it says is trusted.
- `check_cert.py` (run with `python -I`) shares no code with it: own lattice definitions, own sweep over partitions in exact integers (base 2^28 limbs
  with asserted bounds), own Bernstein matrix and eta in fractions, own test of every move. It rejects if any partition, any budget or any end condition fails.
- `brute_check.py` compares that sweep with direct enumeration of all 2^|E| configurations on six small patches.

## 3. How to recheck

`cert/<NAME>/cert.json` holds everything the checker needs except the flows: the rational path, the patches with their symmetries, and the integers delta (in units
of 10^-7). The flows are 1-2 MB for each coefficient (up to 300 MB for one bound), so they are not stored here. They are rebuilt deterministically from `cert/<NAME>/path.txt`:

    # in WSL, folder ~/percA with subst2.c and reg/ copied from here
    gcc -O2 -march=native -o subst2 subst2.c -lm
    ./subst2 PATCH cert <this folder>/cert/NAME/path.txt SEGMENT 8 cert/NAME/f_PATCH 1e-3      # 0 instead of 8 for the patches with k <= 10
    # copy the f.*.bin files next to cert.json, then on any machine with Python 3 and numpy:
    python -I check_cert.py <folder with cert.json and the f.*.bin files> [first last]
    python -I brute_check.py <this folder>

For `SU_18_upper` the unit of delta is 10^-8, and segments 8, 11 and 13 are rebuilt with the environment variable `UNIT=1e8`. The other segments use the default; their flows also fit
the deltas multiplied by 10 in `cert.json`. In this session the flows were in `...\scratchpad\percA_cert\<NAME>` (temporary) and in WSL `~/percA/cert/<NAME>`.
`bash check.sh SU_18_upper 0-10 10-19` is the command that was used for the split check.

The checker's verdict does not depend on how the flows were made. A wrong flow or a wrong delta is rejected.
A referee forged two certificates of false bounds that the version of 20:24 accepted (a negative unit U; m = -1, so that nothing was checked). Both are
refused since 21:00, and so is `python -O`. The four certificates never used these holes and pass the repaired checker.
`python -I check_cert.py DIR a b` checks segments a..b-1 only; a bound counts when the ranges cover all segments of the same `cert.json` (its sha256 is printed).

## 4. Known bounds and where they were read

- (3^3,4^2) and (3^2,4,3,4): 0.3472 < p_c < 0.5. Wierman and Parviainen, *Ordering bond percolation critical probabilities*, U.U.D.M. Report 2002:44, manuscript of
  28 May 2003, Table 1; the same intervals are in Parviainen's thesis (Uppsala 2004), Table 4.2. Read by the author of `judges/r1-targets.md`, section C1, not again by me.
- (3^4,6): [0.3472, 0.5526] in the thesis table. The upper bound 0.5418416 follows from Hernandez's bound for (3,4,6,4) (Zenodo 25114722) and the inclusion
  (3,4,6,4) in (3^4,6). Same source.
- Numerical estimates 0.419640, 0.414138, 0.434306 (Parviainen 2007) are not proofs. They are used here only as a sanity check.

**Venue checks, 2026-12-25 about 04:28** (generic User-Agent, no personal data):
- Zenodo `"percolation" AND (snub OR "elongated triangular" OR "3^3,4^2")`: 2 hits, neither about these thresholds.
- Zenodo `"bond percolation" AND (Archimedean OR "critical probability" OR substitution)`: 21 hits, none visible in the listing about these lattices.
- arXiv abstracts: percolation+Archimedean, percolation+snub (0 hits), bond percolation+bounds+lattice, "percolation threshold"+rigorous. The only recent related item is
  arXiv:2610.31190, thresholds of k-uniform tilings; I read only its title, which does not claim rigorous bounds.
- Hexagon API: `percolation snub` and `bond percolation bounds`, 0 hits each.
- GitHub issues of physics-commons, open-math-agents and V3R1T4S for "snub", "elongated triangular", "bond percolation": no bound for these lattices among the titles shown.

**Repeated 2026-12-25 between 19:35 and 20:25** (same tools): Zenodo 2 and 23 hits, arXiv (percolation with Archimedean or snub), Hexagon `percolation snub` 0 hits, GitHub issues of
the same three registries. No bound for these three lattices among the titles shown. Two uploads of 25 December are neighbours, not overlaps, by title: Zenodo 25643647 (kagome bond threshold, substitution)
and 25643668 (oriented bond percolation on the square lattice).

**Open lead, unread:** Henry Chen and John C. Wierman, "Improvements on the Bounds of Percolation Threshold for Archemedian Lattices of Degree 5", conference abstract,
https://www.math.fau.edu/combinatorics/abstracts/chen-henry-57-access.pdf, found by the search in `../PRIOR-ART-2.md`, section C (probably the 57th Southeastern conference, March 2026).
It describes a "dual stage substitution method" for Archimedean lattices with nodes of degree at least five. Search extracts suggest *site* percolation, but that is not settled, and no numbers were seen.
If it is about bond percolation it covers exactly these three lattices, and the comparison with the 2003 values above would be out of date. Somebody must read that page before any claim of priority.

A failed search is not an absence.

## 5. What failed or was dropped

- **phi_p(S) < 1** was not run. Its deficit was estimated too large (section 0).
- **One long hexagon chord as an extra auxiliary edge for (3^4,6)** (isoradial end model from a linear program): the path is shorter but the bounds were worse, about 0.389 / 0.526 at k = 10.
- **Triangular end model for (3^4,6)** (hub vertices filled in, patch SH_d, k = 12): 0.4094 / 0.4588 in floating point, worse than the (3,4,6,4) end with 18 interior vertices.
- **Several small patches together** gained little over one patch. The number of terminals decides.
- **The extra diagonals of (3^2,4,3,4)** as intermediate edges gained about 0.0015 at equal patch size in the search. Not certified.
- **Constant delta on a segment costs a first-order amount**: the certified values are 0.001 to 0.003 worse than the floating-point path values of section 0a. Delta that
  varies linearly on each segment, or more segments, would recover part of it.
- **Errors that the exact checker caught** (nothing wrong was accepted):
  1. The end model of the (3^3,4^2) paths was entered with S = 0.284645. The critical value at H = 0.47 is S = 0.283947. The first lower certificate therefore ended slightly
     *above* criticality and was rejected ("solved end"). The path was moved to S = 0.28400 at H = 0.4698, V = 0.5298. The floating-point lower values for this lattice in section 0a
     carry that error. For the upper bound a slightly supercritical end is allowed.
  2. A validation certificate whose flow files came from two different paths, after an interrupted run, was rejected ("partitions violate").
  3. Two validation certificates whose auxiliary weight was not exactly 0 at the homogeneous end were rejected ("homogeneous end").
  4. The first complete `SU_18_upper` certificate was rejected at segment 11 ("budget", exceeded by 3e-6). The search called a segment feasible when its floating-point slack was
     positive, but rounding delta costs 2e-7 per patch edge, about 8e-7 per cell edge for this patch; segments 8, 11 and 13 had less slack than that. They were recomputed with the
     unit 1e-8 on the same path (`sh/fine.sh`, merged by `refine.py`), and `subst2.c` now tests the rounded budget. The checker was not changed.
- The machine stopped the session several times on 25 December. Runs were restarted from per-segment checkpoints. The last stop (19:39) left empty flow files for the last segment of
  `SU_18_upper`; that segment was recomputed and `cert.json` came out byte-identical.
- **Not finished, so not claimed:** `EU_6a_upper` ((3^3,4^2), patch with 6 terminals). `SU_18_lower` and `EU_10_upper` were finished and certified at 22:15 (section 1). `bash jobs2.sh EU_6a_upper` resumes it.
  Floating-point path values, not bounds: (3^2,4,3,4) with 12 terminals 0.4100 and 0.41886.

**Prediction against outcome** (section 0, written before the first run):

| lattice | predicted interval | outcome |
|---|---|---|
| (3^3,4^2) | 0.412 .. 0.427 | lower 0.40873, short of the prediction; no certified upper bound |
| (3^2,4,3,4) | 0.405 .. 0.423 | 0.4030 .. 0.4254, both slightly worse than predicted |
| (3^4,6) | 0.420 .. 0.450 | upper 0.44266, inside the prediction; no certified lower bound |

"At least one bound better than the known one, certified twice" (90%) came true. "All six" (75%) did not. "Every interval narrower than 0.03" (55%) did not: only
(3^2,4,3,4) has two certified bounds, and that interval has width 0.0224.

## 6. What is not proved

- Nothing here is a threshold value. The numerical estimates stay unproved.
- The bounds are not claimed to be best possible for the method. Larger patches or finer segments would improve them.
- The argument of section 2 was written and checked by one author (an AI session) and has not been read by a second person. The two places that deserve a reader first are Lemma 2
  (finite steps from infinitesimal ones, with overlapping patches) and the use of Grimmett-Manolescu, Theorem 3.2, for weights that are only bounded by the canonical ones.
- The cited theorems were not re-proved. Kesten 1980, the sharpness theorem and Strassen's theorem were quoted from memory; Grimmett-Manolescu was read in the arXiv version.
