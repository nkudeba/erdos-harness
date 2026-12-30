# Triage C: expert lists (Kourovka, Open Problem Garden, Brass–Moser–Pach, Croot–Lev, West, MathOverflow)

Written 2026-12-30. I checked each problem's status on the web: arXiv 2025–26, OPG pages, MathWorld entries dated 2026, and the Kourovka notebook HTML v41. The arXiv HTML of Kourovka stops at problem 14.6, and I fetched no PDFs, so I could not read the new 21.x problems directly.

**Main finding:** by December 2026, most famous named problems have been crowded by AI-assisted preprints, and many of them say they used GPT or Claude. Crowding was therefore the strongest filter. Most problems in the reject list below were dropped because of 2026 activity, not because they are hard.

## Ranked candidates

### 1. Graham's pebbling conjecture: the test case π(L□L) ≤ 64
- **Source:** OPG "Pebbling a cartesian product", importance High. Graham, 1989.
- **Statement:** π(G□H) ≤ π(G)·π(H). The decisive test takes L, a Lemke graph (8 vertices, π(L)=8), and asks whether π(L□L) ≤ 64.
- **Known:**
  - The conjecture holds for trees, cycles, complete graphs and many other families.
  - Upper bounds for L□L:
    - 108: Kenter–Skipper–Wilson, arXiv 1905.08683.
    - 96, with a checkable MILP certificate built from weight functions: Flocco–Pulaj–Yerger, arXiv 2312.12618.
  - Pulaj–Wood–Yerger (arXiv 2411.19314, Nov 2024) covered all 22 eight-vertex Lemke graphs, but only for pebble placements on at most 4 vertices: the pebbling number of every product is then ≤ 64. This took about 1.9 million bilevel integer programs in floating-point CPLEX. They found no candidate counterexample.
  - Products of Lemke graphs are widely believed to be the most likely counterexample if one exists.
- **Gap:** pebble placements on 5–64 vertices; the best certified bound is 96 against the target 64.
- **Wall:** none.
  - Settling L□L either way is a real result. A counterexample would disprove a 35-year-old named conjecture. A proof would remove its main suspected counterexample.
- **Hooks:**
  - The authors' own next step: prove a bound on how many vertices a counterexample's pebbles can occupy. That leaves a finite integer program, which can be certified exactly with exact SCIP plus VIPR certificates, or posed as a quantified constraint problem.
  - Use the 2-pebbling property and the symmetries of L□L.
  - Search heuristically for unsolvable 64-pebble placements spread over many vertices. Checking one placement is a cheap reachability integer program.
- **Crowding:** nothing found after Nov 2024.
- **Rating:** 3 for deciding L□L. For the full conjecture, 1 unless L□L turns out to be a counterexample.

### 2. Jaeger's planar conjecture, k=2: girth ≥ 8 ⇒ C5-colourable
- **Source:** OPG "Mapping planar graphs to odd cycles", importance High.
- **Statement:** every planar graph of girth ≥ 8 has a homomorphism to C5. Equivalently its circular chromatic number is ≤ 5/2. Dually, every 8-edge-connected planar graph has a mod-5 orientation.
- **Known:**
  - Girth ≥ 10 suffices (Dvořák–Postle, "Density of 5/2-critical graphs", arXiv 1411.6668).
  - The general bound for C_{2k+1} needs girth 6k+1 (Lovász–Thomassen–Wu–Zhang).
  - arXiv 2503.19411 (2025) restates 8 ≤ ζ(5) ≤ 10, where ζ(5) is the least girth that forces a C5-colouring. The same question for series-parallel graphs is settled: ζ_sp(5)=7.
  - The non-planar circular flow conjecture was refuted for k ≥ 3 (Han–Li–Wu–Zhang 2018). The planar k=2 case is untouched by that.
- **Gap:** girth 8 and 9. A girth-9 theorem alone would already be new.
- **Wall:** none known.
- **Hooks:**
  - Dvořák and Postle used the potential method: a density bound for 5/2-critical graphs. Sharpening that bound is a well-defined target.
  - Discharging with computer-checked reducible configurations.
- **Crowding:** I found only restatements in 2025–26. A paper on homomorphisms to C9 appeared in 2024 (arXiv 2402.02689).
- **Rating:** 2.

### 3. Linear Arboricity Conjecture, Δ = 7
- **Source:** Akiyama–Exoo–Harary 1980. On West's list and MathWorld.
- **Statement:** every graph with Δ=7 splits into 4 linear forests. In general the conjecture is la ≤ ⌈(Δ+1)/2⌉. The Δ=7 case reduces to 7-regular graphs.
- **Known:**
  - Proved for Δ = 3, 4, 5, 6, 8, 10 (AEH; Enomoto–Péroche 1984; Guldan 1986).
  - Δ=7 is missing from every list I found from 2022 to 2026 (Chen–Hao–Yu 2022; arXiv 2512.11240).
  - The planar Δ=7 case is done.
  - Asymptotic bounds of the form Δ/2 + o(Δ) are known (Lang–Postle; a 2025 paper).
  - arXiv 2610.02065 shows the conjecture is equivalent to its version for infinite graphs.
- **Gap:** the Δ=8 theorem gives la ≤ 5 for Δ=7; the conjecture says 4.
- **Wall:** none.
- **Hooks:**
  - If a 7-regular graph G has a perfect matching M, then G−M is 6-regular, and the proved Δ=6 case splits it into 4 linear forests. The problem is then to re-route those forests so that M fits in: a concrete recolouring and absorbing problem.
  - Bridged 7-regular graphs, which may lack a perfect matching, need separate handling.
  - Adapt the Enomoto–Péroche path-system method from Δ=5 and Δ=6.
  - Search for a minimal counterexample by computer.
- **Crowding:** none found.
- **Rating:** 2.

### 4. Vizing's planar graph conjecture, Δ = 6
- **Source:** Vizing 1965. On West's list.
- **Statement:** every planar graph with Δ=6 is Class 1, meaning its edges can be properly coloured with 6 colours.
- **Known:**
  - Δ ≥ 8 is Vizing's own result. Δ=7 is due to Zhang (2000) and Sanders–Zhao (2001). For Δ ≤ 5, planar Class 2 graphs exist.
  - Partial results for Δ=6:
    - true for planar graphs with no 7-cycles, and under various 3-, 4-, 5- and 6-cycle restrictions;
    - no 6-critical plane graph has every vertex on at most 3 triangles (arXiv 1702.07559).
  - Called "the only remaining case" in WG 2026 (LIPIcs WG.2026.27) and in arXiv 2608.09787 (Aug 2026).
- **Gap:** this one case.
- **Wall:** none.
- **Hooks:**
  - The conjecture is equivalent to "no planar 6-critical graph exists". Planar graphs have average degree below 6, so any planar-specific density bound of 6 or more for 6-critical graphs settles it.
  - Discharging with machine-checked reducibility, in the style of the Δ=7 proofs.
  - Strengthen the Vizing adjacency lemma.
- **Crowding:** low; I found no direct attack in 2025–26.
- **Rating:** 2, more honestly 1.5.

### 5. Ruskey–Savage conjecture (1993)
- **Statement:** every matching of the hypercube Q_n extends to a Hamilton cycle.
- **Known:**
  - Perfect matchings extend (Kreweras' conjecture, proved by Fink 2007).
  - Every matching extends to a cycle through at least 2/3 of the vertices (arXiv 2401.01769).
  - Matchings whose edges use at most 5 directions extend (Fink–Hotmar, arXiv 2501.19029). This rests on computer-verified extension properties of Q_5 and implies the conjecture for n ≤ 5.
  - Extending linear forests is NP-complete (arXiv 2611.11476, Nov 2026), but that paper leaves the matching case open.
- **Gap:** n ≥ 6. The next rung is matchings using 6 directions, which would settle n=6.
- **Wall:** none. A counterexample for n ≥ 6 cannot be ruled out.
- **Hooks:**
  - Verify the Fink–Hotmar extension properties for Q_6 by SAT.
  - Look for an inductive lemma "d=5 ⇒ every d", which would settle the whole conjecture.
- **Crowding:** low to moderate; it is essentially one group's line of work.
- **Rating:** 4 for the n=6 rung; 2 for the full conjecture.

### 6. Beneš shuffle-exchange conjecture, binary case: m(n) = 2n−1
- **Source:** Beneš 1975; OPG High.
- **Statement:** the binary shuffle-exchange network with 2^n terminals and 2n−1 stages can route every permutation.
- **Known:**
  - 2n−1 stages are necessary.
  - Verified for n=3 (Raghavendra–Varma) and n=4 (Ngo–Du; Dai–Shen 2008).
  - The best upper bound is about 3n−4.
  - Several published proofs turned out to have gaps (Feng–Seo; Çam's proof is disputed).
  - July 2026: Chojecki (arXiv 2607.15296) refuted OPG's k-ary form, showing d(k,3)=6 > 5 for every k ≥ 3, and refuted the inequality R ≤ 2F. The binary case was not touched.
- **Wall:** none. The answer could go either way, and the k-ary failure is a warning sign.
- **Hooks:**
  - Search n=5 for a counterexample (32 terminals, 9 stages, 144 switches). Routing a single permutation is a small SAT instance, so the search can be guided by the k-ary counterexample's structure.
  - For a proof, Beneš's group-calculation method and balanced-matrix reformulations.
- **Crowding:** one 2026 paper on the k-ary form; nothing on the binary case.
- **Rating:** 2.

### 7. Kourovka 11.18 (R. Brandl): finiteness of G(a,b)
- **Statement:** is G(a,b) = ⟨x,y | x=[x,_a y], y=[y,_b x]⟩ finite?
- **Known:** the editors' comment in the 2026 edition (v41) says G(1,b)=1 and G(2,2)=1, and "nothing is known about G(2,3)". The motivation is finding words that characterize soluble groups (Brandl–Wilson 1988).
- **Wall:** none.
  - If the group is finite, coset enumeration proves it.
  - If it is infinite, a finite-index subgroup with infinite abelianization (found by a low-index subgroups search) or an automatic structure (KBMAG) proves it.
- **Hooks:**
  1. Run ACE on G(2,3), and the low-index search if needed.
  2. Then move to general (a,b) via minimal simple quotients.
- **Crowding:** Kourovka is heavily mined by AI in 2026.
  - The notebook now marks with # any problem where an AI proposed a solution that mathematicians have not yet confirmed.
  - 2026 papers solve 21.7, 21.8, 21.24, 21.88, 21.147, 21.150, 18.62–18.65, 20.120 and 11.46a.
  - I did not see 11.18 in any of them, but could not check the # marks without the PDF.
- **Significance:** modest; it qualifies mainly by being on an expert list.
- **Rating:** 5 for G(2,3) (a quick computational win); 2 for general (a,b).

### 8. Kourovka 8.44 (J. Mennicke)
- **Statement:** prove or disprove that G_p = ⟨a,b | a²=b^p=(ab)³=(b^r a b^{−2r} a)²=1⟩, with r²≡−1 (mod p), is infinite for all but finitely many primes p.
  - I took this presentation from a summary of the HTML. Check it against the PDF before working on it.
- **Known:** the editors say G_p is finite for p ≤ 17, i.e. p = 5, 13, 17, by computer, and that a solution "would have interesting topological applications".
- **Wall:** none known.
- **Hooks:**
  - G_p is the (2,3,p) triangle group with one extra relation, and that triangle group is hyperbolic for p ≥ 7. Small cancellation over hyperbolic groups and relative asphericity are the natural tools.
  - Look for explicit infinite representations for each p, for example over Gaussian-integer rings.
  - First compute p = 29, 37, 41 to see the pattern.
- **Crowding:** none found.
- **Rating:** 2–3.

### 9. Total Colouring Conjecture for planar graphs, Δ = 6
- **Known:**
  - TCC holds for all graphs with Δ ≤ 5 and for planar graphs with Δ ≥ 7.
  - Planar Δ=6 is the only open planar case.
  - 2026 partial results: planar Δ=6 graphs without certain 4-cycles (arXiv 2609.19503); 8 colours suffice for maximal planar graphs with Δ ≤ 6 (arXiv 2610.32717).
- **Wall:** none.
- **Crowding:** moderate (two 2026 preprints, one with AI-style phrasing).
- **Rating:** 1.5.

### 10. Negami's planar cover conjecture, equivalent to: K_{1,2,2,2} has no finite planar cover
- **Known:**
  - The reduction to K_{1,2,2,2} is due to Hliněný and Thomas.
  - No planar cover with fewer than 14 sheets exists (arXiv 2311.01672).
  - A minimal planar cover would have to be 4-connected (arXiv 2412.19560).
  - Finite planar emulators of K_{1,2,2,2} do exist (Rieck–Yamashita 2008), so any proof must use the cover property specifically.
- **Wall:** none.
- **Crowding:** none since Dec 2024.
- **Rating:** 1.

### 11. Erdős–Szekeres ES(7) = 33 (Brass–Moser–Pach)
- **Known:**
  - ES(6)=17 (Szekeres–Peters 2006, by computer).
  - The SAT encoding for 33 points has about 578k variables and 16.7M clauses. Only some anchored subfamilies have been shown UNSAT, and runtimes are heavy-tailed (arXiv 2512.24061, Dec 2025).
- **Wall:** none; this is a finite but huge computation.
- **Rating:** 2.

## Rejected (one line each)
- **Lonely runner (11+ runners):** 8, 9 and 10 runners were proved in 2025–26 by Rosenfeld and Trakulthongchai, and an 11-runner claim appeared in 2026. Crowded.
- **Big-line–big-clique:** the (6,4) case was settled Aug–Sep 2026 (Bonnet; Cambie: 880 points suffice), with follow-ups on near-7-cliques. Crowded.
- **Kaplansky unit conjecture:** characteristic 0 was settled by Gardam (non-trivial units in ℂ[P]). The Z[P] case has several AI-style 2026 preprints.
- **Conway thrackle:** bounds 18/13, 4/3, 29/22 and 5/4 were all posted in 2026, mostly AI-assisted. It is also in Tao's optimization-constants list.
- **Sendov:** degree 9 was done in 2017. Several claimed full proofs appeared in 2026, some computer- or AI-assisted.
- **Herzog–Schönheim:** it is Erdős #274. Simple and symmetric groups were done in 2025, and a solvable-groups proof with Lean appeared Nov 2026.
- **Albertson:** proved for r ≤ 24 (Cranston, Dec 2025); a full proof was claimed Sep 2026.
- **Norine antipodal colouring:** a proof was claimed Jul 2026 (Borsuk–Ulam method, AI-credited). The Feder–Subi strengthening sits next to that crowd.
- **Alon–Jaeger–Tarsi, small primes:** large primes are done (JEMS 2025). A claim covering small primes appeared Aug 2026.
- **Graham rearrangement:** solved for all large p by Pham–Sauermann (2026); the rest is crowded.
- **Ryser, r=4:** the (4,2) case was closed in 2026 with GPT assistance; general r=4 is hard.
- **Rota's basis conjecture:** the asymptotic version is done (Montgomery–Sauermann), and several more preprints appeared in late 2026.
- **Erdős–Lovász Tihany:** it is Erdős #628, with 2026 activity.
- **Seymour second neighbourhood:** three 2026 papers, including an unverified proof claim.
- **3-decomposition conjecture:** a full proof was claimed Aug 2026.
- **Thompson's order-type problem (Kourovka 12.37):** solved negatively in 2024 (Piwek; Müller).
- **Caranti, Kourovka 11.46a:** answered affirmatively, Aug 2026.
- **srg(85,14,3,2):** shown not to exist in 2025, and (84,14,3,2) followed. Neighbouring parameter sets are being worked through.
- **Albertson–Berman induced forest of n/2:** sits behind a wall, since it would give a 4CT-free proof of independence number ≥ n/4.
- **Sheehan's 4-regular conjecture:** r ≥ 17 done Nov 2026; the 4-regular core has no foothold.
- **Thomassen chord conjecture:** weak form proved (JCTB 2026); active.
- **Hajós cycle conjecture:** the linear-order bound came in 2026 (Kim, Erdős–Gallai). The exact bound is hard.
- **Barnette:** faces ≤ 8 done Aug 2025; no route.
- **Four MUBs in dimension 6:** stuck 20 years.
- **Harborth:** a 2026 multi-part series aims at a proof; crowded.
- **Freiman 3k−4 in Z/pZ (Croot–Lev):** needs deep new structure theory. Croot–Lev additive problems overlap the saturated Erdős list.
- **Thomassen 4-connected line graphs:** too hard (equivalent to Matthews–Sumner).
- **Stanley's tree question:** verified to 29 vertices; no foothold.
- **Jones' conjecture:** best general factor 3 against the target 2; reserve, rating 2.
- **B(2,5), SIC/Zauner (Stark wall), perfect cuboid, Hadamard 668, P1F of K_64:** walls or object searches.

## Recommendation
- **Best overall:** #1, Graham pebbling via L□L. It is significant, uncrowded, and has a clear plan that combines a theorem bounding the counterexample's support with exact integer programming.
- **For proof ideas:** #2 (planar girth 8 ⇒ C5) and #3 (linear arboricity Δ=7). Both are single, sharply defined gaps with no 2026 activity.
- **Quick computational win:** #7 (Kourovka 11.18, G(2,3)).
