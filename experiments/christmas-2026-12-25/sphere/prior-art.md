# Prior art: hexagonal upper bound with a power-saving error for Riesz energy on S²

Search date: 2026-12-25. Ordered pairs unless stated otherwise.

**Statement checked.** For 0<s<2 (and s=0, logarithmic energy),

E_s(N) <= I_s N² + (√3/2)^(s/2) ζ_Λ(s) (4π)^(-s/2) N^(1+s/2) + O(N^(1+s/2-2/5)),

by an explicit construction from hexagonal lattice patches.
Write Z(s) = (√3/2)^(s/2) ζ_Λ(s) for the continued zeta function of the covolume-1 hexagonal lattice, so the constant is Z(s)(4π)^(-s/2).
At s=1 the error is N^(11/10); at s=0 it is N^(3/5).

## Verdict

**Routine corollary of a named result**: Titov's s=1 theorem, §§5-6 of the proof in Physics Commons issue #4425 (20 Dec 2026).

- The bound without a rate is already claimed for every 0<s<2 (Kitamura, Oct 2026; Goel, Dec 2026).
- The bound with this exact rate, by essentially this construction, is claimed at s=1 (Titov).
- Better rates are claimed at s=1 (O(N), issue #6864) and at s=0 (O(√N log N), Chandler; O(√N), issue #6864).
- For s in (0,2) other than 1, **I found no source that states a rate.** That Titov's upper bound adapts to those s is my reading of the proof (tails and leftover-point cost stay integrable for 0<s<2). I did not write the adaptation out.

Caveat on all of this: at s=0 the o(N) bound is refereed (Bétermin-Sandier). Every 0<s<2 sphere source with the hexagonal constant is a 2026 preprint or repository, unrefereed and largely AI-produced. I read the parts listed under "What was read" and verified none of the proofs.

## Summary table

| Item | Status | Strongest source found |
|---|---|---|
| (a) hexagonal constant, 0<s<2, o() error | known (unrefereed preprints) | Kitamura Thm 1.1; Goel Thm 1.1 |
| (b) same, s=0 | known (refereed) | Bétermin-Sandier Thm 1.5 |
| (c) explicit rate | partly known: s=0, 1, 2; not found for other s in (0,2) | Titov #4425; #6864; Chandler; Steinerberger (s=2) |
| (d) tori / plane / jellium | known on tori and in the plane; transfer to the sphere found as a remark only in 2026 | Hardin-Saff-Simanek-Su Cor. 3; Petrache-Serfaty Thm 1 |
| (e) explicit sets at s=1 | partly known: hexagonal constant reached, but with leftover points chosen by averaging | Kitamura, Titov, #6864 |
| (f) citing papers | list below; citation lookup incomplete for 1202.4037 | - |

## (a) 0<s<2, o(N^(1+s/2)) error

- **K. Kitamura**, *Next-order Riesz and logarithmic energy on spheres of dimensions 2, 8 and 24*, preprint on GitHub, repository created 14 Oct 2026. <https://github.com/KitaKen1/riesz-energy-spheres>
  - Theorem 1.1: for d in {2,8,24}, -2<s<d, s≠0, E_s(d,N) = I N² + A_d^(-s/d) Z(s) N^(1+s/d) + o(N^(1+s/d)). This is an equality, so it contains the upper bound. For d=2 it is the Brauchart-Hardin-Saff conjecture.
  - Upper bound: exact-area charts, finitely many lattice patches, corrected boundary quadrature, random points in the residual cells. No rate.
  - The repository reports Lean 4 proofs passing its public checks. The lower bound takes a Gaussian minorant theorem as input.
- **D. Goel**, *Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24*, v1 16 Dec 2026, v2 22 Dec 2026. <https://hexagonmath.org/2612.02884>, <https://doi.org/10.5281/zenodo.25542462>
  - Theorem 1.1: for every compact extrinsically homogeneous d-manifold, every covolume-1 lattice Γ and 0<s<d, the limsup of the normalised second-order term is at most Z_Γ(s). There is a log version. Universal optimality is not used for this bound.
  - Credits the sphere case to Kitamura and says its errors carry no rate.
- **Beltrán, Giannitsi, Hardin, Matzke**, arXiv:2612.00172 (30 Nov 2026), Thm 1.4: two-sided bounds of order N^(1+s/D), unspecified constants. <https://arxiv.org/abs/2612.00172>
- **U. Etayo**, arXiv:2610.41660 (30 Oct 2026), Prop. 2.9: an explicit but weaker constant from elliptic Fekete points; does not mention Kitamura. <https://arxiv.org/abs/2610.41660>
- I found no arXiv paper with the hexagonal upper bound on the sphere for 0<s<2.

## (b) s=0

- **Bétermin, Sandier**, arXiv:1404.4485, Constr. Approx. 47 (2018) 39-74, Thm 1.5. <https://arxiv.org/abs/1404.4485>
  - E_log(n) = (1/2 - log 2) n² - (n/2) log n + C n + o(n), and C <= C_BHS = 2 log 2 + ½ log(2/3) + 3 log(√π/Γ(1/3)) = -0.0556053..., with equality iff the triangular lattice minimises the Sandier-Serfaty renormalised energy.
  - The upper bound on C is the lattice's value in that variational problem. No rate.
- Equality C = C_BHS is claimed in 2026 by Kitamura, by Goel, and through the OpenAI preprint *Universal optimality of the triangular lattice* (23 Sep 2026). <https://github.com/openai/math>
- Lower bounds on C, for context: Lauritsen arXiv:2103.07975; Beltrán-Lizarte arXiv:2205.02755; Marzo arXiv:2506.01660.

## (c) Explicit error rates

- **s=1, same construction and exponent. D. Titov**, *A power-saving remainder for the Thomson energy*, Physics Commons PC-13130, issue #4425, 20 Dec 2026, status "AI-checked". <https://github.com/OpenRSI-Foundation/physics-commons/issues/4425>, [proof](https://github.com/DTitovAI/physics-commons-research/blob/3601c4310e94d91eb43ad535c19513b546e3d0e5/pc-13130-thomson-rate/proof.md)
  - Unordered pairs: E_N = N²/2 + Z(1) N^(3/2)/(4√π) + O(N^(11/10) (log N)^(3/2)), two-sided.
  - The upper half (§6) has no logarithm: O(N^(11/10)).
  - Same ingredients as `sketch.md`: patches of side L^(4/5) with L = √(N/4π), area-exact chart, whole Voronoi hexagons, sixfold symmetry cancelling the linear strain, leftover area filled by averaging. The upper half does not need universal optimality.
- **s=1 and s=0, better rates.** Issue #6864, 24 Dec 2026, "AI-checked". <https://github.com/OpenRSI-Foundation/physics-commons/issues/6864>, [materials](https://github.com/JD-AI-Research-Labs/physics-commons-pc90793/tree/29b1e91ba86dc282e9beaba716bdf416ad25e73e)
  - s=1: E_N <= N²/2 + Z(1) N^(3/2)/(4√π) + C N (unordered). s=0: remainder O(√N).
  - Charts are glued modulo the lattice along low-angle grain boundaries, the improvement `sketch.md` mentions.
  - `log-upper.md` §2 sets up the neutral-cell argument for general 0<s<2 but states no energy rate for general s. N^(1/2+s/2) for general s would be my extrapolation from the two cases.
- **s=0. J. Chandler**, *Near-optimal points on the sphere have a growing number of defects*, 18 Dec 2026, Thm B. <https://doi.org/10.5281/zenodo.25401566>, <https://github.com/xttglobal/near-optimal-points-sphere-defects>
  - Minimum minus the BHS formula is at least 2.067e-20·√N - 4817906.772 (N>=3) and at most 293 √N log N (N>=10^18). The upper bound is an explicit rational construction in nearly linear time. The repository says Lean proves both.
- **s=0, conditional. Kabra et al.**, arXiv:2611.15783 (11 Nov 2026): zonal construction with excess about 0.0262 N^(2/3), under an unproved locality assumption. Says the approach should extend to Riesz energies. <https://arxiv.org/abs/2611.15783>
- **s=2. S. Steinerberger**, arXiv:2607.08049 (9 Jul 2026): n² log n/4 + c n² + O(n^(11/6) log n), c = -0.0857684..., hexagonal patches. Nothing on s<2. <https://arxiv.org/abs/2607.08049>. The matching lower bound at s=2 is claimed in issue #1249 (15 Dec 2026), with o(N²). <https://github.com/OpenRSI-Foundation/physics-commons/issues/1249>
- **s>2.** Issue #4424 (Titov) treats 2<s<2+4/5 on S². <https://github.com/OpenRSI-Foundation/physics-commons/issues/4424>

## (d) Tori, plane, jellium

- **Hardin, Saff, Simanek, Su**, arXiv:1511.01552, IMRN 2017(12) 3529-3556. <https://arxiv.org/abs/1511.01552>
  - Thm 1: on flat tori, 0<s<d, the second term is C_{s,d} |Λ|^(-s/d) N^(1+s/d) + o(), with C_{s,d} independent of the torus. Cor. 3: C_{s,d} <= ζ_Λ(s) for every covolume-1 lattice; also log. No sphere remark in the part I read.
- **Petrache, Serfaty**, arXiv:1409.7534 (2017), Thm 1: confining potential, max(0,d-2)<=s<d, second term n^(1+s/d) with a constant given by the minimum of a renormalised energy, o() error. The introduction conjectures that the triangular lattice is minimal for d=2, 0<=s<2, and expects (does not prove) equivalence with the BHS conjecture on the sphere. <https://arxiv.org/abs/1409.7534>
- **Petrache, Serfaty**, arXiv:1908.09714 (2020): crystallization conditional on the Cohn-Kumar conjecture. <https://arxiv.org/abs/1908.09714>
- **Cotar, Petrache**, arXiv:1707.07664: jellium and uniform electron gas have the same next-order constant. <https://arxiv.org/abs/1707.07664>
- **Lauritsen**, arXiv:2103.07975 (2021): floating Wigner crystal and periodic jellium; the sphere enters only through the log energy. <https://arxiv.org/abs/2103.07975>
- **Lee, Rose**, arXiv:2612.24325 (15 Dec 2026): jellium in cubes, d=8 and 24, with a boundary error estimate; not the sphere. **Muratov, Simon**, arXiv:2612.00414 (30 Nov 2026): triangular lattice for the planar Coulomb energy on compatible tori.
- **Passing to the sphere.** For s=0 it is a theorem (Bétermin-Sandier, stereographic projection). For 0<s<2, Goel notes that the torus corollary is the flat counterpart of the homogeneous-manifold bound. I found no earlier remark that the torus bound transfers. The BHS paper itself (arXiv:1202.4037) gives the heuristic.
- I did not open a Lewin-Lieb-Seiringer paper.

## (e) Coulomb energy, s=1: coefficient of N^(3/2)

Values computed from the cited formulas in double precision.

| Point set | Coefficient | Source |
|---|---|---|
| Hexagonal constant | -1.106103 | BHS conjecture; reached by Kitamura (o()), Titov §6 (O(N^(11/10))), #6864 (O(N)) |
| Elliptic Fekete points (upper bound) | -1.002116 | Etayo, arXiv:2610.41660, Prop. 2.9 |
| Zeros of random elliptic polynomials (expected) | -0.970654 | de la Torre-Marzo, arXiv:2211.07599, Cor. 4.1 |
| Spherical ensemble (expected) | -0.886227 | Alishahi-Zamani, arXiv:1407.5832; value rederived from the two-point function, paper not opened |

- Fekete points are minimisers, not an explicit set. The two random sets give expectations.
- In all three hexagonal constructions the leftover points are chosen by averaging. I found no fully deterministic set with a proved hexagonal constant at s=1.
- Deterministic Diamond-type points (Beltrán, Marzo, Ortega-Cerdà, arXiv:2609.27708, 23 Sep 2026): optimal order for -2<s<0 only.

## (f) Papers citing or following

- **arXiv:2607.08049**: 2609.27708, 2610.41660, 2612.00172, Goel's *Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks* (<https://hexagonmath.org/2612.02883>) (these four from Semantic Scholar); also Titov #4425 and issue #1249.
- **arXiv:1202.4037**, from reference lists only: 1404.4485, 1409.7534, 1707.07664, 2103.07975, 2607.08049, 2609.27708, 2609.39825, 2610.41660, 2611.15783, 2612.00172, Kitamura, Goel, Titov #4424 and #4425, issue #1249. The citation lookup failed, so this list is incomplete.
- Only Titov #4425 and #6864 give a rate with the hexagonal constant for some s in (0,2), both at s=1.

## What was read

- Introduction and main theorems, or more: 2607.08049, 1202.4037 (§§3-4), 1404.4485, 1409.7534, 1511.01552, 2609.27708, 2609.39825, 2610.41660, 2611.15783, 2612.00172, 2612.00414, Kitamura, Goel v2, Titov #4425 (proof and review notes), #6864 (`upper.md`, `log-upper.md`).
- Issue text or README only: #4424, #1249, #2264, #7325, Chandler.
- Abstract, opening page or keyword search only: 2103.07975, 1707.07664, 2612.24325, 2606.25938, 1407.8282.
- Not opened; known through other papers: 2205.02755, 2506.01660, 1407.5832.

## Queries

**Web search (9, all returned):** Riesz energy sphere second-order hexagonal upper bound; Steinerberger 2026 s=2; homogeneous manifolds with Epstein zeta; explicit error rate with hexagonal patches; Kitamura title; preprint-server search for a Riesz rate; Coulomb s=1 with N^(11/10); Chandler log energy; general-s rate with grain boundaries. The last one found no general-s rate.

**arXiv API, returned (hits):** "Riesz energy"+sphere (26); Brauchart+Saff+conjecture (8); "Epstein zeta"+Riesz (0); "second-order term"+Riesz (6); "next-order"+Riesz (9); "logarithmic energy"+sphere (27); "universal optimality" (363, first 15 seen); "triangular lattice"+minimiz+energy (0, truncated word probably unmatched); "renormalized energy"+sphere (6); "minimal energy"+sphere+hexagonal (2); hexagonal+lattice+sphere+energy in math.CA (1); "Brauchart-Hardin-Saff" (2); Smale+"logarithmic energy" (6); jellium+sphere (19); Riesz+energy+hexagonal (2); Riesz+energy+triangular (4); "Thomson problem" (71, newest 12 seen); "Coulomb energy"+points+sphere (4); Steinerberger+energy+sphere (4); "spherical cap discrepancy" (11); "Wigner crystal"+sphere (8).

**zbMATH, returned (hits, at most 25 seen each):** Riesz energy sphere (79); logarithmic energy sphere (134); minimal energy hexagonal (23); next-order Riesz (11); Epstein zeta energy (45); renormalized energy sphere (32); jellium Riesz (8); Coulomb energy sphere asymptotic (8). Nothing beyond the papers above.

**Other, returned:** GitHub issue searches in OpenRSI-Foundation/physics-commons (Riesz sphere; Riesz energy; logarithmic energy sphere; Thomson sphere; PC-13130; PC-4435; PC-4436; PC-622; Epstein sphere rate; Kitamura remainder); hexagonmath.org searches (Riesz; logarithmic energy; sphere, first part of the page only); Semantic Scholar citations of 2607.08049 and 2606.25938.

**Failed (not evidence of absence):**
- Semantic Scholar citations of 1202.4037, 1404.4485, 1511.01552: HTTP 429 on every try.
- OpenAlex lookups for 1202.4037, 1404.4485 and 2607.08049: 429 or 503.
- arXiv API: Riesz+"error term"+energy and "universally optimal"+sphere+asymptotic returned 429 and were not repeated.
- openrsi.foundation problem pages: 404 (the GitHub issues were used instead).
- Zenodo: one request was refused with a 403 traffic notice; a second request with a different User-Agent string went through before I had read the notice.
- Hexagon full-text search is unreliable: one earlier query missed Goel's paper, which is hosted there.
