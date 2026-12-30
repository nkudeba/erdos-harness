# Triage B: Erdős prize and famous problems (status as of 30 Dec 2026)

Sources: erdosproblems.com pages and forum threads (read with curl); `teorth/erdosproblems` `data/problems.yaml` (status of all 1,217 problems); arXiv API; GitHub search API (repos created 1–30 Dec 2026); Bloom's blog posts of 16 Apr 2026 ("Top 10") and 8 Oct 2026 ("Erdős problems in the OpenAI proofs"); Quanta, 3 Aug 2026; the community wiki "AI contributions to Erdős problems" (frozen 30 Jun 2026).

**Main finding.** Of the 116 prize problems, about 50 are still marked open. Almost every famous one now carries an AI claim: OpenAI's release of 6 Oct 2026 covered 25 Erdős problems, including #3 ($5000), #90 and #138. Palomar and Lean "open (Lean)" entries were added in December, and per-problem "Recent developments" notes list further claims. December also brought a swarm: for nearly every open prize problem, **5–40 new GitHub repos** were created that month. Problem forum threads have been frozen since October 2026. "Not crowded" can therefore only mean *less* crowded. Every unclaimed problem below has only partial agent output in December: finite searches, Lean formalisations of known cases, and small constant improvements.

## Candidates (ranked)

### 1. #41 ($500): B₃ sets have liminf A(N)/N^{1/3} = 0
**Statement.** Let A⊂ℕ be infinite with all sums a+b+c distinct (up to trivial coincidences). Is liminf |A∩[1,N]|/N^{1/3} = 0? (Guy C11: $500 for every h≥2.)
**Known.** h=2: Erdős. h=4: Nash 1989. All even h: Chen 1996. In Jul 2026, arXiv 2607.23795 sharpened the even case and is explicitly restricted to even h. arXiv 2611.01871 (Nov 2026) builds infinite B_h sets with limsup A(x)/x^{1/h}=c>0 and liminf 0, so the liminf is the real issue. December agent repos give only constant bounds (liminf ≤ ~1.13, tanoy2k) and "regular growth A(N)~αN^{1/3} impossible" (patators; old).
**Gap.** Qualitative: from "≤ c" to "= 0" when h is odd.
**Wall.** None known. The question does not imply or need the Sidon N^{1/2}+O(N^ε) bound or the finite B₃ constant (#241).
**Hooks.** The even-h proof works because kA−kA is a self-correlation: Cauchy–Schwarz forces many short differences at every dyadic scale, and their distinctness across ~log x scales gives the contradiction. For h=3 the right objects are the values a+b−c. B₃ makes them distinct (c∉{a,b}), but their number in a short window is a *cross*-correlation between 2A and A, which Cauchy–Schwarz does not force. A natural dichotomy: either A−A meets the x-neighbourhood of A at many scales (so distinctness gives a contradiction), or A has Fourier bias at many scales (so it lives in progressions, where the B₃ density bound loses a constant at each scale). This looks like a short-argument problem and has the shape of something a harness could find.
**Crowding.** 16 repos in Dec 2026, all partial or even-case; 0 forum posts; no Palomar claim of the odd case.
**Rating: 3/10.**

### 2. #50 ($250): Schoenberg's φ(n)/n distribution has no point of finite positive derivative
**Statement.** Let f(c) = density of {n: φ(n)<cn}. Is there no x where f′(x) exists and is positive?
**Known.** Schoenberg: f exists. Erdős: f is continuous, strictly increasing and purely singular. December repos (yagiz-eymen, Iro007, tanoy2k, f3rnandomoreno) report dense non-differentiability, a "two-interval criterion" for pointwise differentiability, and density obstructions. None claims the full result.
**Gap.** "f′ = 0 almost everywhere" versus "f′ ∉ (0,∞) everywhere".
**Wall.** None. It is pure probability and analysis of μ = law of Σ_p ξ_p log(1−1/p), with ξ_p ~ Bernoulli(1/p) independent.
**Hooks.** At scale h≈1/P the local mass of μ comes from primes near P. The tail Σ_{p>P} ξ_p/p is a compound-Poisson variable of Dickman/Buchstab type. So μ(x,x+h)/h should carry logarithmically varying factors at *every* x, which would rule out a finite positive limit. This analogue of the theorem that the Cantor function has no finite non-zero derivative uses the multiplicative self-similarity in place of exact self-similarity. The answer could also go the other way (a constructed exceptional x), which is still a settlement.
**Crowding.** 15 repos in Dec 2026, all partial; 0 forum posts.
**Rating: 3/10.**

### 3. #120 ($100; famous): Erdős similarity problem
**Statement.** For every infinite A⊂ℝ, is there E of positive measure that contains no affine copy aA+b?
**Known.** Enough: A strictly decreasing to 0. Falconer and Eigen (1980s): sequences with a_{n+1}/a_n→1 are not universal. Bourgain: triple sums. OpenAI (6 Oct 2026, 13 pages; Lean for q=1/2) claims all geometric A={qⁿ}, which was the flagship open case.
**Gap.** Exponentially decaying non-geometric sequences, sequences with oscillating ratios, and super-lacunary sequences.
**Wall.** None named.
**Hooks.** A special case was just solved by a method that may extend. The natural next theorem is "all lacunary sequences (a_{n+1}/a_n ≤ q<1)". Together with Falconer–Eigen it would leave only mixed-ratio sequences, perhaps by a compactness or diagonal argument.
**Crowding.** Low: 4 repos in Dec 2026.
**Rating: 2/10** for full settlement, 4/10 for the lacunary case.

### 4. #7 ($25 from Erdős; Selfridge raised his to $2000): odd covering system
**Statement.** Is there a covering system with distinct odd moduli >1?
**Known.** Hough–Nielsen: every distinct covering has a modulus divisible by 2 or 3. Balister–Bollobás–Morris–Sahasrabudhe–Tiba 2022: no odd *squarefree* covering, and the lcm of an odd covering is divisible by 9 or 15. arXiv 2611.15110 (Nov 2026): the lcm must be divisible by 45 and the minimum modulus is ≤9 (distortion method plus directional convexity). arXiv 2607.25628: Lean proof that lcm >10⁴.
**Gap.** Powers of 3 (with 5 and 7) are the only obstruction left for the distortion method.
**Wall.** None known. The answer could be yes or no.
**Hooks.** The distortion method has improved every year: (2 or 3) → squarefree → 45 | lcm. A full non-existence proof would push the 3-adic case through. If an odd covering does exist, a guided search over lcm = 3^a·5^b·7^c·… is the route.
**Crowding.** Medium: 13 repos in Dec 2026 and two 2026 papers.
**Rating: 2/10.**

### 5. #1191 ($1000): infinite Sidon sets, the √log scale
**Statement.** For every infinite Sidon set, is liminf A(x)·(log x)^{1/2}/x^{1/2} = 0? Is there one with liminf A(x)(log x)^c/x^{1/2} > 0?
**Known.** Erdős: the first liminf is ≤ c (multiscale counting of differences). December repos sharpen the constant (2/√log 2 claims, Golomb profiles).
**Gap/wall.** The second question is stronger than #39. It needs Sidon constructions far beyond Ruzsa's x^{√2−1}, so it is walled. The first question is unwalled *if its answer is yes*: it needs cross-scale difference collisions that Erdős's argument discards. If the true answer is no, a disproof needs the walled construction.
**Crowding.** 14 repos in Dec 2026 (constants).
**Rating: 2/10.**

### 6. #128 ($250): Erdős sparse-halves conjecture
**Statement.** A triangle-free graph on n vertices has some ⌊n/2⌋-set spanning ≤ n²/50 edges.
**Known.** Razborov 2022 proved it with 27/1024. It also holds for e ≤ n²/12 or e ≥ (1/5−c)n² (Keevash–Sudakov; Norin–Yepremyan), and for δ > 10n/29.
**Wall.** No theorem, but a practical barrier: the C₅ blow-up and the Petersen blow-up are both tight, so any flag-algebra certificate must be tight on two extremisers.
**Crowding.** High: 23 repos in Dec 2026 (SAT/flag searches, a 116-vertex obstruction, Lean).
**Rating: 2/10.**

### 7. #743 (famous, Gyárfás tree packing)
**Statement.** Trees T₂,…,Tₙ with |Tₖ|=k always pack into Kₙ.
**Known.** True for bounded degree (Joos–Kim–Kühn–Osthus), for max degree ≤ cn/log n (Allen et al.), and for the largest cn trees (Janzer–Montgomery).
**Gap.** Families that contain trees of near-linear maximum degree.
**Wall.** None named. Very hard.
**Crowding.** Low for a famous problem: 5 repos in Dec 2026, verified through order 15.
**Rating: 1/10.**

### 8. #64 ($1000): Erdős–Gyárfás
**Statement.** Minimum degree ≥3 forces a cycle of length 2^k.
**Known.** Liu–Montgomery 2020: true for large constant minimum degree. A cubic counterexample needs ≥30 vertices; a bipartite one ≥32; a cubic bipartite one ≥64 (2026 search).
**Wall.** None, but the Liu–Montgomery method needs large degree.
**Crowding.** Highest: 29 repos in Dec 2026.
**Rating: 1/10.**

### 9. #628 (famous, Erdős–Lovász Tihany)
**Statement.** χ(G)=k, no K_k, a+b=k+1 ⇒ G has disjoint subgraphs with χ ≥ a and χ ≥ b.
**Known.** Proved for (a,b) = (2,2), (2,3), (2,4), (3,3), (3,4), (3,5), and for line, quasi-line and α=2 graphs.
**Crowding.** 4 repos in Dec 2026 (SAT for small n).
**Rating: 1/10.**

## Rejected (one line each)
- #3 ($5000): OpenAI claim (Oct 2026, 198 pp.); Lean proof of the statement is linked. Claimed and crowded.
- #4 ($10000): proved (Ford–Green–Konyagin–Maynard–Tao).
- #142 ($10000): an asymptotic for r_k(N) is beyond every method (wall).
- #20 ($1000): sunflower wall.
- #30 ($1000): Sidon N^{1/2}+O(N^ε) wall.
- #28, #40, #39 ($500 each): Erdős–Turán and Sidon-construction walls.
- #687 ($1000): o(x²) follows from OpenAI's #970 Jacobsthal claim (h(k) ≪ k²/(log log k)²); x^{1+o(1)} is behind the sieve/prime-gap wall.
- #592 ($1000) and #593 ($500): classifications claimed (project; Lean/Palomar).
- #625 ($1000): solved (Lean, Nov 2026).
- #707 ($1000): disproved 2025.
- #2 ($1000): disproved.
- #19 ($500): Erdős–Faber–Lovász is proved for large n; the leftover finite range is astronomically large.
- #52 ($250): integer case claimed (Palomar/Lean, Dec 2026); real case disproved.
- #66, #89, #604, #564, #713 ($500 each): claimed resolutions listed on the site.
- #107 ($500): the exact value 2^{n−2}+1 is an exact Ramsey-type value; n^{O(1)}2ⁿ is claimed.
- #500, #712 ($500): hypergraph Turán densities; famous wall (flag algebras stuck at 0.5617).
- #161 ($500): reduces to the Erdős–Hajnal–Rado stepping-up conjecture and hypergraph Nikiforov (walled).
- #1135 ($500): Collatz.
- #18 ($250): claims h(n!) ≍ (log n)², which answers every part.
- #77, #165, #1029, #78: Ramsey limit, R(3,k) asymptotic, k2^{k/2}, explicit constructions. Decades-stuck walls.
- #114, #671 ($250): claimed.
- #132, #101, #104, #588, #708 ($100): claimed (Palomar/Lean).
- #86 ($100): flag-algebra constant chase (0.603 vs 1/2); no qualitative hook.
- #99 ($100): exact minimisers of a packing problem; crystallisation-type wall.
- #159 ($100): R(C₄,Kₙ) ≪ n^{2−c}; no method.
- #241 ($100): B₃ asymptotic; constant chase analogous to the Bose–Chowla problem.
- #552 ($100): tied to projective planes and prime powers in short intervals.
- #711 ($78): Tao (forum, Sep 2025) shows it morally implies Kakeya in all dimensions.
- #710 ($78): claimed.
- #32 ($50): beating Ruzsa's ω(N) log N needs uniform prime k-tuple statistics (Hardy–Littlewood type).
- #661 ($50): claimed disproof.
- #634 ($25): low significance.
- #470, #1052 ($10): walls of the odd-perfect-number type.
- #647 ($44): Hypothesis H.
- #36 (minimum overlap): gap 0.38068–0.38085; record chase, no closed form expected.
- #274 (Herzog–Schönheim) and #1020 (Erdős matching conjecture): claimed.
- #850 (Erdős–Woods): abc wall.
- #602 (Komjáth, Property B): 0 repos, but not famous and possibly independent of ZFC. A wildcard only.

## What AI settled in 2025–26, and what it had in common
- **2025.** GPT-5's "10 Erdős problems" (Oct 2025) were mostly literature finds. AlphaEvolve improved constants (for example #36). Aristotle (Harmonic) formalised proofs. #707 ($1000) was disproved with ChatGPT and Lean assistance (Alexeev–Mixon).
- **Jan–Jun 2026.** #728 (GPT-5.2 Pro with an Aristotle check) was the first autonomous non-trivial solution. DeepMind ran 700 conjectures (4 solved, 9 found in the literature), and in May its agent solved 9 of 353 formalised problems at a few hundred dollars each. The wiki's list of 17 AI-standalone full solutions (to 30 Jun): 38, 90, 125, 205, 457, 619, 694, 741, 960, 987, 990, 1014, 1091, 1141, 1196, 1202, 1217. Most are obscure long-tail problems with short proofs from standard tools, or explicit constructions.
- **#90, unit distance (May 2026, OpenAI internal model).** A disproof by a construction from algebraic number theory (number fields), a field not used on the problem before. Within weeks humans extended it: #52 over ℝ was disproved by Bloom–Sawin–Schildkraut–Zhelezov.
- **Aug 2026, Astra.** Ten results with Lean certificates, including #146, #180 and #183.
- **6 Oct 2026, OpenAI release.** 372 claims, 25 of them Erdős: #3, #138, #184 (Erdős–Gallai O(n)), #508 (plane not 5-colourable), #952 (Gaussian moat), #970, #986, #1150 (ultraflat polynomials) and others. 21 of the 25 are in Lean. The PDFs average 54 pages.
- **Nov 2026.** GPT-6.2 Astra solves 10% of FrontierMath-Erdős.
- **Dec 2026.** A swarm: the Palomar registry, Left to Solve (45k problems stated in Lean), erdosproblemaday.com, and vibemathing-style sweeps open repos on every problem.

**What the successes had in common.**
1. The target was formalised as a precise statement (formal-conjectures or Lean), so success could be checked.
2. Either existing machinery was one step away, and the AI stacked every known technique at length (#3: density increment, Kelley–Meka and the Leng–Sah–Sawhney inverse theorems; #184 removes a log*; #970 improves Iwaniec), or a single clever **construction** decided a yes/no question (#90, #707, #713, the real case of #52).
3. Before mid-2026, the problem was obscure and needed a short proof.

**What stayed open.** Problems behind named walls; problems that ask for exact extremal constants (Turán, sparse halves, hypercube C₄, minimum overlap), which attract only constant-chasing; and problems with several extremal configurations.

**Lesson for us.** The reachable leftovers are qualitative yes/no statements where a known proof works in a neighbouring case and fails for an identifiable structural reason: even h → odd h (#41), squarefree → 3-adic (#7), geometric → lacunary (#120), almost everywhere → everywhere (#50). Avoid problems whose only open part is a constant.
