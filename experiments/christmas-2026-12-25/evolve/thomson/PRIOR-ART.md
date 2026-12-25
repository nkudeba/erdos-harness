# Prior art: explicit constructions for the Thomson problem at finite n

Search and runs: 2026-12-25.

Score: c(n) = -(E - n²/2)/n^1.5, with E the sum of 1/|x_i - x_j| over pairs. Higher is better; the conjectured limit is 0.553051.
Energy bounds are in `../../sphere/prior-art.md`. This file is about explicit point sets and their values.

## Verdict

- **From 500 to about 37500 points: I found no published rule for every n that scores as well as p32.** It is above every rival that
  works for any n, at all of the more than 300 sizes tested from 500 to 37511.
- **At a few 10T+2 sizes an equal-area icosahedral mesh ties or just beats it:** 612, 762, 1272 and 2712, by at most 0.00003. With Snyder's
  map as published this happens only at 612; the other three need my vertex-centred version of the map.
- **From about 50000 points: a published rule is better.** TerracedZonal (Kabra et al., arXiv:2611.15783, 11 Nov 2026) beats p32 at
  50021, 60013, 75011 and 100003. Between 40000 and 45000 the two trade places.
- **p32 stops improving, and then breaks.** Its best score in my runs is 0.552684 at n = 42509. It falls to 0.552554 at 75011. At 100003
  two of its points almost coincide and it scores 0.550576. TerracedZonal keeps rising towards the limit; its paper follows
  this to n = 10^9 for the logarithmic energy.
- **The construction is a variant.** The irregular icosahedral net, the equal-area map and dislocations on the icosahedron's edges are
  each published. The combination, used for every n with no relaxation, was not found in what I searched. Neither were the
  shear-reducing flow and the closed-form strip displacement.
- **Relaxed configurations beat p32** at all 13 sizes with a table value, by 0.00014 to 0.00033 in c.

## Measured: one scorer, same sizes

Run with `python rivals.py <names> <sizes>`. "best" is the lowest energy in print (relaxed, arXiv:2610.08122, read from the page).

| n | best | p32 | p31 | p25 | TerracedZonal | icosahedral, equal-area (icoV) | spiral | zonal equal-area | Fibonacci |
|---|---|---|---|---|---|---|---|---|---|
| 522 | 0.552282 | 0.552106 | 0.552156 | 0.552080 | 0.551270 | 0.552080 | 0.550950 | 0.550759 | 0.549721 |
| 972 | 0.552433 | 0.552209 | 0.552269 | 0.552200 | 0.551851 | 0.552200 | 0.550964 | 0.551288 | 0.549833 |
| 2000 | 0.552582 | 0.552402 | 0.552326 | 0.552230 | 0.551992 | - | 0.551043 | 0.551274 | 0.549940 |
| 4352 | 0.552696 | 0.552416 | 0.552365 | 0.552225 | 0.552177 | - | 0.551115 | 0.551084 | 0.550020 |
| 5792 | 0.552731 | 0.552511 | 0.552381 | 0.552236 | 0.552284 | 0.552236 | 0.551133 | 0.551126 | 0.549997 |
| 10242 | - | 0.552523 | 0.552413 | 0.552237 | 0.552406 | 0.552237 | 0.551140 | 0.551228 | 0.550055 |
| 20252 | - | 0.552610 | 0.552531 | 0.552246 | 0.552537 | 0.552246 | 0.551125 | 0.551252 | 0.550039 |

Larger sizes, p32 against TerracedZonal (`tz`):

| n | p32 | tz | higher |
|---|---|---|---|
| 24001 | 0.552629 | 0.552566 | p32 |
| 30011 | 0.552651 | 0.552592 | p32 |
| 35001 | 0.552670 | 0.552617 | p32 |
| 37511 | 0.552657 | 0.552631 | p32 |
| 40009 | 0.552611 | 0.552639 | tz |
| 42509 | 0.552684 | 0.552646 | p32 |
| 45007 | 0.552668 | 0.552650 | p32 |
| 50021 | 0.552575 | 0.552665 | tz |
| 60013 | 0.552630 | 0.552689 | tz |
| 75011 | 0.552554 | 0.552712 | tz |
| 100003 | 0.550576, two points almost coincide | 0.552745 | tz |

Sweeps:

- **500 to 2549, 214 sizes:** p32 is above tz at all of them. The mean lead is 0.0006 up to 713 points and 0.0004 above 1100.
- **3000 to 11712, 29 sizes:** p32 is above tz at all of them. The smallest lead is 0.00007, at 4427.
- **122 to 3162, all 94 sizes of the form 10T+2:** the icosahedral mesh `icoV` is above p32 at 272, 372, 482, 612, 762, 1272 and 2712, and
  Snyder's map `icoO` at 192, 372 and 612. Every margin is under 0.00005.
- **100 to 3000, 160 sizes:** p32 is below tz at seven sizes, all under 172: 100, 104, 116, 124, 138, 144, 171.
- **"0.5522 to 0.5526 for every n from 500" is not quite right.** p32 is below 0.5522 at 49 of 72 sizes from 500 to 713, with a minimum of
  0.55205 at 539, and at 4 of 78 sizes from 713 to 1098. I saw none below 0.5522 from 1100 to 20252.
- **p31 is as good below about 850 points.** It is at or above p32 at 47 of the 72 sizes from 500 to 713.
- **Closest pair of p32, times √n** (a perfect lattice gives 3.81): at least 2.66 on 122 sizes up to 30000, 1.9 to 2.0 at three sizes between
  52981 and 89861, and 0.10 at 93169 and 100003. p31 stays above 2.88 up to 100155.

## What the rivals are

| Rule | n | Source | Ran? |
|---|---|---|---|
| TerracedZonal0 | any | arXiv:2611.15783, Algorithms 1a and 1b | yes |
| Generalized spiral | any | arXiv:1607.04590, section 2 | yes |
| Zonal equal-area (Leopardi) | any | described in 1607.04590 and 2611.15783; collar twist from memory | yes |
| Fibonacci | any | arXiv:1607.04590; I ran the golden-angle form, as in `seeds/` | yes |
| Equal-area icosahedral | 10T+2 | arXiv:1607.04590, section 2 | yes, see below |
| Spherical area coordinates, one and two levels | 10T+2, 30T+2 | Hamilton, arXiv:2107.11265 | yes: at most 0.5507 and 0.5521 from 500 points up |
| Deterministic Diamond-type rings | any | arXiv:2609.27708 | yes: 0.467 to 0.534, far behind |
| HEALPix, octahedral | 12k², 4k²+2 | values in 2611.15783, Table 5 | no: published log excess 0.0079 and 0.0091 per point, worse than the spiral (0.0035) |
| Koay's spiral, radial icosahedral, random Diamond and Pearl | - | - | no |

How far to trust the implementations:

- **TerracedZonal** reproduces the paper's logarithmic excess per point to every printed digit at n = 349, 829, 1000 (0.002429868) and
  4907. At 10000 I get 0.001233017 against 0.001232969, probably a tie in the count repair.
- **It needs no retuning for Coulomb.** Its two constants enter as a ratio: 0.01730 for the logarithm, and 0.01726 for 1/r by my lattice sum.
  Of eight other ratios tried at five sizes, none raised c by more than 0.00004.
- **Spiral and zonal** reproduce the paper's Table 8 at 349, 829 and 4907.
- **Equal-area icosahedral is not reproduced exactly.** The map formula, as I read it on the page, did not preserve area (Jacobian 0.96 to
  1.07). I used three exact equal-area maps instead. At n = 9992 they give a log excess of 0.00235, 0.00158 and 0.00149 per point; the
  published value is 0.00186. The table shows the best of them at large n, `icoV`.

## Is p32's construction published?

| Part of p32 | Closest source | Difference |
|---|---|---|
| Hexagonal sheet on an irregular icosahedral net, 12 five-fold points, n not of the form 10T+2 | Roshal, Myasnikova, Rochal, arXiv:1408.3473 (2014): distorted icosahedral nets given by two lattice vectors, for n that Caspar-Klug excludes | Theirs are trial structures for 600 < n < 1000 with approximate icosahedral symmetry. Whether every n is covered was not checked |
| Net with five-fold symmetry and a free belt vector | Prolate capsids, count 5(T+Q)+2 (Luque, Zandi, Reguera, PNAS 2010); D5 minima with twelve pentamers at n = 137 and 542 (cond-mat/0408355) | Capsid models, and relaxed configurations |
| Lattice carried to unequal spherical triangles | Hamilton, arXiv:2107.11265 | Only 10T+2-type counts evaluated; not equal-area; no energies |
| Equal-area map of the faces | arXiv:1607.04590 | Regular icosahedron only |
| Dropping five-fold sites to reach every n | not found | - |
| Dislocations on the edges between five-fold points | Pérez-Garrido, Dodgson, Moore, cond-mat/9701090 (1997): dislocations placed on those lines at n = 2132 and 5792 | They then relax. p32 places the strips by formula |
| Charts joined modulo the lattice, with punctures in strips | Physics Commons issue #6864 (24 Dec 2026) | An existence bound with error O(n) for Coulomb; the issue page gives no point sets or finite-n scores |
| Flow that reduces shear, `flow` in p32 | not found | - |

Two other programs of this search meet published rules:

- **p5** (latitude rings in bands of constant count) is the TerracedZonal idea. The scores are close: 0.552415 against 0.552406 at 10242,
  and 0.552537 for both at 20252.
- **p25** equals `icoV` to six digits at every 10T+2 size in the table, so there it is an equal-area icosahedral mesh.

## Beaten by

- **Best known minima:** Amore and Wales, arXiv:2610.08122, n up to 5792; Cambridge Cluster Database, n up to 972 on the page read. Small later
  improvements are in arXiv:2611.17776 (912, 1382, 2502) and Physics Commons issue #1040 (2832, 4352). They move c by less than 2e-6.
- **TerracedZonal** at 40009 and at all four sizes tested from 50021 up.
- **Equal-area icosahedral meshes** at the four 10T+2 sizes above, very slightly.
- I found no table of relaxed energies above n = 5792.

## Read, and not read

- **Read as pages, in the relevant parts:** 2611.15783, 1607.04590, 2107.11265, 2610.08122 (tables, through a page summary), 2611.17776, 2609.27708
  (page summary), cond-mat/9701090, cond-mat/0408355, the Cambridge table (page summary), issues #1040, #5816 and #6864.
- **Abstract or search extract only:** 1408.3473 has no HTML version, so its row rests on the abstract and on sentences quoted by the search
  engine. The capsid formula also comes from a search summary.
- **Not opened:** Wales, McKay, Altschuler, PRB 79, 224115 (2009); Pérez-Garrido and Moore, PRB 60, 15628 (1999); Michaels, CAMWA 74 (2017);
  Bendito et al., JCP (2009), which by its search extract is about relaxation cost and starting points; Koay (2011).
- **Refused or empty (not evidence of absence):**
  - mcs.anl.gov answered 403 and PubMed Central asked for a CAPTCHA. I made one request to each and stopped.
  - GitHub's search API hit its rate limit twice. I waited for the stated reset after the first and stopped after the second.
  - The Zenodo search page showed no results to the reader. A hexagonmath.org search for "thomson sphere points" returned 0 works.
- **Searches that found no other explicit rule:** Physics Commons issues (thomson, 34 hits; icosahedral, 12; Coulomb energy points sphere, 10;
  Smale seventh, 1), GitHub repositories (six queries with 0 hits, two refused), and about 20 web searches.
