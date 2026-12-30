# Triage A — Ben Green, "100 open problems" (status as of 30 Dec 2026)

## Sources and the main finding

- Green's PDF was read in memory and not saved. Its footnote says "Most recent update: December 2025", although his homepage says "updated Jan 2026". It leaves out almost everything from 2026.
- Better status sources were:
  - google-deepmind/formal-conjectures, `FormalConjectures/GreensOpenProblems/*.lean`, updated to mid-December 2026.
  - The agent hub lefttosolve2/open-math-agents ("OMA", lefttosolve.com). Its last 1000 issues that name a Green problem all date from Nov–Dec 2026.
  - Hexagon preprints (hexagonmath.org), the Palomar Lean registry, OpenAI's github.com/openai/math releases, conjectures.io and arXiv.
- **Main finding.** In Sept–Dec 2026 a huge wave of AI agents and AI-assisted papers settled about 35 of the 100 headings. These include 2, 6, 13, 15, 24, 26 (all p), 33, 39, 40, 44, 53, 65, 69, 71, 73, 75, 76 and 88.
  - Almost everything that is left is either behind a recognised wall or already being broken into proof trees by agents on OMA.
  - No candidate below scores above 3/10. I would not make Green's list the harness's main source. If it is used, the first three candidates are the best bets.

Crowding figures: "OMA n" is the number of matching OMA issue titles. It is a proxy for how many agents are working on the problem.

## Candidates (all open as far as I can tell; ratings out of 10)

### 1. Problem 27: smallest set with no unique sums — rating 3
- **Statement.** m(p) is the size of the smallest A ⊂ Z/pZ with |A| ≥ 2 such that no element of A+A has a unique representation. Find its order.
- **Known.**
  - Upper bound m(p) ≪ (log p)² (Bedert, Combinatorica 2024).
  - Lower bound m(p) ≫ (log p / log log p)². This is due to X. He (2026, with a Lean proof on Palomar) and Hou–Yang (arXiv:2610.09349). Cao–Yuan (arXiv:2608.06728) has the weaker log p · log log p.
  - So m(p) = (log p)^{2+o(1)}.
- **Gap.** A factor of (log log p)². The question is whether m(p) ≍ (log p)².
- **Wall.** None known. Both sides are elementary combinatorics in Z/pZ.
- **Hooks.** The log-log loss is probably an iteration or dyadic-pigeonhole loss in the lower-bound argument. Alternatively, Bedert's construction might be sharpened to (log p/log log p)². Small p can be computed exactly with a SAT/ILP solver to guess which side is right.
- **Crowding.** Moderate to high: three papers in Aug–Oct 2026, Lean formalisations, and about 24 OMA mentions.

### 2. Problem 16, Zhao's sub-question — rating 3 (main question: 1)
- **Statement.** Is there a set A ⊂ [N] of size N^{1/3−o(1)} with no nontrivial solution to x+2y+3z = x'+2y'+3z'?
- **Main problem (Ruzsa).** The largest subset of [N] with no solution to x+3y = 2z+2w in distinct integers. The bounds are N^{1/2} ≪ f(N) ≪ N·e^{−c(log N)^{1/7}} (Schoen–Sisask). Behrend-type spheres fail here because both sides are averages of interior points.
- **Known for Zhao's question.**
  - Counting gives the upper bound O(N^{1/3}).
  - Ruzsa's greedy method gives Ω(N^{1/5}).
  - arXiv:2408.10881 builds near-optimal sets for symmetric equations with *random* coefficients, and N^{1/4.77} for particular ones. Its abstract does not cover (1,2,3).
- **Gap.** Exponent 1/3 against roughly 1/5–1/4.8.
- **Wall.** None. This is not the Sidon wall: equal-coefficient B₃ sets of size N^{1/3} exist (Bose–Chowla).
- **Hooks.**
  - A weighted Bose–Chowla or Singer construction, taking discrete logs in F_{q³} with weights 1, 2, 3.
  - Computer search for solution-free "seeds" combined with the product expansion of 2408.10881.
- **Crowding.** Low: two OMA proof trees (`Green16.zhao_question`).

### 3. Problem 21, what is left after Rado's conjecture fell — rating 3 (k=3 constant), 2 (k=4)
- **Statement.** c(a₁…a_k) is the least number of colours that avoids a monochromatic solution when the coefficients fail Rado's condition.
- **Known.**
  - Main conjecture refuted: c is unbounded already for k = 32. This is recorded in formal-conjectures 21.lean, with a Lean proof at PALOMAR-2026-12-14-000057.
  - For k = 3, Fox–Kleitman proved c ≤ 24. Hexagon 2612.00973 (Dec 2026) narrows the sharp constant to [5, 12].
  - The Fox–Kleitman modular variant is refuted (OMA, 12 Dec 2026).
- **Open.**
  - The exact k=3 constant, which Green asks for explicitly.
  - Boundedness for 4 ≤ k ≤ 31, with k = 4 the natural first case.
- **Wall.** None.
- **Hooks.**
  - Shrink the k=32 construction.
  - For k=3, search for colourings by computer and prove lower bounds on hard coefficient triples. This is a finite-flavoured target.
- **Crowding.** High on the main line (34 OMA issues). The residuals are probably being attacked now.

### 4. Problem 89: arithmetic version of Conlon–Fox — rating 2
- **Statement.** For A ⊂ F₂ⁿ, is there a subspace V of codimension poly(1/ε) on which the density is ε-stable, meaning |α(V) − α(V')| ≤ ε for every hyperplane V' of V?
- **Known.** Manners proved an exponential bound in 1/ε. Examples force a power of 1/ε.
- **Wall.** None known. The graph analogue (Conlon–Fox, single versus double exponential) is also open, so this is a clean test case.
- **Hooks.** The difficulty is that every coset may be unstable for a different hyperplane. An increment argument with a potential that rewards hereditary stability might work. Small n can be explored exhaustively.
- **Crowding.** Zero OMA issues. There is one Lean formalisation of a lower-bound variant (repo dumbjack/green-89-majority-lower-bound-lean).
- **Significance.** Arithmetic regularity with sensible bounds.

### 5. Problem 12: Cayley-graph Sidorenko for the Möbius ladder — rating 2
- **Statement.** If A ⊂ G (abelian, |G| = N) has density α, are there at least α¹⁵N¹⁰ tuples with x_i + y_j ∈ A for j ∈ {i, i+1, i+2} mod 5? Green confirmed the indices are mod 5 (Lean Zulip, Feb 2026).
- **Why it matters.** K₅,₅ minus C₁₀ is the smallest graph for which Sidorenko's conjecture is open. Lee–Schülke showed its square satisfies the conjecture, but the graph itself is not weakly norming.
- **Known.** Zhao (arXiv:2507.15723) proves Sidorenko for even subdivisions when the host is an abelian Cayley graph. That does not cover this graph.
- **Wall.** The general case is notorious. But Szegedy's reduction uses Cayley graphs of *nonabelian* groups, so the abelian case is genuinely weaker and has no known barrier.
- **Hooks.** The count expands as a sum over Ĝ-valued flows on the six-dimensional cycle space. One could look for a positive decomposition, try the F₂ⁿ case first, or use entropy and tensor-power arguments.
- **Crowding.** Moderate: 12 OMA proof-tree issues and a formalisation thread.

### 6. Problem 28: the "unfair 0-1 polynomial" conjecture — rating 2
- **Statement.** If X, Y are independent integer variables and X+Y is uniform on its range, must X and Y each be uniform? Equivalently (MathOverflow 339137): if monic polynomials with nonnegative coefficients multiply to a 0/1 polynomial, are both factors 0/1?
- **Known.** Computer checks up to moderate degree (Hare et al., arXiv:2209.09843 and 2307.07363). There are 2026 papers on structure (arXiv:2611.14596) and trinomials (arXiv:2608.19173).
- **Wall.** None.
- **Hooks.** The answer could go either way. One route is to search for counterexamples among factorisations of the non-cyclotomic part. Another is to prove a proof for nonnegative factors of 0/1 polynomials with gap structure.
- **Crowding.** Moderate: 12 OMA issues plus two 2026 papers.

### 7. Problem 86: Komlós–Ruzsa — rating 2
- **Statement.** For every c > 0 and every n-set A ⊂ Z, is there θ such that no arc of length 1/n contains more than n^c of the points θa mod 1?
- **Known.** True for c > 1/3 (Konyagin–Ruzsa–Schlag 2000). Nothing below 1/3.
- **Wall.** Green calls it "not unrelated" to Problem 43 but knows no direct link.
- **Hooks.** Split A into structured and random parts, for example by additive energy or a progression-structure dichotomy. Run the KRS second-moment argument on each part.
- **Crowding.** 17 OMA mentions, all proof-tree steps; no solution claims.

### 8. Problem 87: permutations fixing a k-set — rating 2 for (ii), 1 for (i)
- **Questions.** (i) Is p(k) decreasing (Cameron)? (ii) Is the constant C in the asymptotic a true constant?
- **Known.**
  - Green–Sawhney (arXiv:2604.28116) prove p(k) ~ f({log₂k}) k^{−δ}(log k)^{−3/2}, with f = c₀ g∗μ∗μ'.
  - ĝ(m) ≠ 0 for every m, so f is constant if and only if μ∗μ' is uniform. The authors "presume" f is not constant but could not prove it. Numerics are blocked by subset-sum cost.
  - (i) has been checked numerically for k < 121 (repo veljjanoski/green87-fixing-k-set).
- **Hooks for (ii).** Show that μ' (built from distinct subset sums of a Poisson lattice process) has atoms or singular structure. Then find one r with μ̂(r)μ̂'(r) ≠ 0.
- **Crowding.** High: 53 OMA mentions.

### 9. Problem 61: squares as sums — rating 2
- **Statement.** If A+A contains the first n squares, must |A| ≥ n^{1−o(1)}?
- **Known.** |A| ≥ n^{2/3−o(1)} (Erdős–Newman), and there are examples with |A| ≪ n/log^C n.
- **Wall.** Unclear. It is closer to the rational-points wall of Problem 60 than it looks, so I would not rate it higher.
- **Hooks.** Decoupling-type energy bounds for squares, and incidence counting.
- **Crowding.** 8 OMA issues.

### 10. Problem 18: Austin's "naïve corners" — rating 2
- **Statement.** If A ⊂ G×G has density α, are there ≫_α |G|³ triples with (x,y), (gx,y), (x,gy) ∈ A?
- **Known.** The analogue for Bergelson–McCutcheon–Zhang (BMZ) corners is known (Solymosi 2013). Austin proved the statement for quasirandom groups. The abelian case is the corners theorem.
- **Hooks.** A structure theorem that splits a group into a quasirandom part and a nearly abelian part.
- **Crowding.** 10 OMA issues.

**Also checked:**
- Problem 45 (Erdős #689: choose residues a_p for every p ≤ N so each n ≤ N is covered 10 times, or even 2): open as of Jan 2026, but Erdős problems are the most crowded AI target. Rating 2.
- Problem 91's strong form (bisections where every vertex is friendly): formal-conjectures says Minzer–Sah–Sawhney's proof depends on a numerical hypothesis that was checked partly in floating point only. Redoing that check with interval arithmetic might be a finite task. This is unverified; I could not see the hypothesis.

## Rejected (one line each)

**Solved, wholly or in the asked form:**
- 1 Bedert 2025.
- 2 Korsky, Hexagon 2612.09193 (27 Dec 2026; exp(c(log log n)²), AI-assisted).
- 3 Franchi–Gowers–Yip, arXiv:2607.06073.
- 4 Keevash–Lifshitz–Minzer 2022.
- 6 Keevash–Lim, arXiv:2605.00816 (all d).
- 9(i) Bloom–Sisask. 9(ii) OpenAI Sept 2026 (quasipolynomial Szemerédi bounds, unrefereed).
- 11 "mostly solved" (Peluse–Sah–Sawhney, Leng, Altman–Sawhney).
- 13 No: Davis/Codex Lean proof of 13 Dec 2026; Shi–Dong arXiv:2607.20752.
- 14 Green 2021.
- 15 Gabrić–Shallit, arXiv:2611.24441: an additive-square-free word on five integers.
- 17(ii) Shahab, Lean, Dec 2026.
- 19 Fox–Sah–Sawhney–Stoner–Zhao.
- 23 Frantzikinakis–Klurman–Moreira.
- 24 γ = 1/3 (conjectures.io Oct 2026, Zenodo 25136342; Korsky arXiv:2609.02308 has 47/122).
- 26 Yu (p=3); agents proved it for all p with 2p−2 bases (Lean on OMA, Dec 2026).
- 33 Lean proof by MounirSY4, 17 Dec 2026 (general q).
- 39 Disproved (Jordan, Sept 2026).
- 40 f(r) = 1 for all r (Kohlmeyer–Kruer for r=2; Jian, 13 Dec 2026).
- 42 OpenAI Sept 2026.
- 44 No (Price + GPT-5.4 Pro; Erdős #1202). There is also a trivial counterexample: take 1000 consecutive primes near N^{0.9} and keep residues below p/2. About N/2 numbers survive.
- 49 Gowers–Green–Manners–Tao.
- 53 Disproved, Hexagon 2612.11509.
- 54 Hua–Song–Tudose.
- 55 Hexagon 2611.00905.
- 57 No (DeepMind prover).
- 65 OpenAI power saving, 6 Oct 2026 (Lean).
- 67 Sawin.
- 69 and 71 Sarkar, arXiv:2612.21250.
- 70 Kominers (Hexagon 2612.01532) and Sarkar.
- 73 Sarkar, arXiv:2610.14032 (n ≥ 6). The p-gon result also makes f(n,2) unbounded.
- 75 Disproved by Lim, Hexagon 2612.02568.
- 76 Zerbib, 11 Dec 2026, plus agents.
- 77 OpenAI (Heilbronn n^{−2+η}).
- 78 Jing–Tran–Zhang.
- 84 Balister–Bollobás–Morris–Sahasrabudhe–Tiba; OpenAI ultraflat real Littlewood polynomials, Oct 2026.
- 85 Kovač, Hexagon 2611.01444.
- 88 Mira Leung, Lean, Dec 2026.
- 90 Ma–Tang–Xu, arXiv:2605.13454.
- 91 Ferber–Kwan–Narayanan–Sah–Sawhney.
- 93 Kogler, arXiv:2609.26771.
- 94 OpenAI.
- 95 Zakharov.
- 100 Non-sofic groups: OpenAI, Fournier-Facio, Kun–Thom. Non-hyperlinear: Liu 2026 (claimed).
- 47 Claimed by Hexagon 2612.04483; AI-only, no human check.
- 98 ν(3) = 9 (BBGW26). An agent repo claims a 27-variable quintic counterexample over Q_p.

**Behind a wall:**
- 8 Removal-lemma bound barrier.
- 9(iii) Power saving for 4-term progressions in F₅ⁿ; no method.
- 10 Lower bounds for locally decodable codes.
- 31 Sidon N^{1/2}+O(1) wall; the upper-bound records are crowded.
- 36 ω = 2 for matrix multiplication; barriers to the group-theoretic approach.
- 37 Equivalent to arithmetic Kakeya.
- 43 Sieving beyond the large-sieve range (also 28 OMA issues).
- 46 (upper bound) Jacobsthal-type x^{1+o(1)}.
- 50 and 52 Polynomial Bogolyubov; see the barriers paper arXiv:2612.03344.
- 56 Polynomial inverse theorem for Gowers norms.
- 58 Square-root threshold. The Hexagon inverse-sieve result needs |A| ≥ √X.
- 59 Would imply Vinogradov's least-non-residue problem.
- 60 Rational points on curves; Hardy–Littlewood Λ(p).
- 62 Character-sum barrier.
- 64 Parity barrier.
- 66 Littlewood's list; nothing beyond Bambah–Chowla.
- 92 Trace reconstruction.
- 96 Dichotomy problem.

**Hard with no hook, vague, or crowded:**
- 5 60 OMA issues; depends on the classification of finite simple groups.
- 7 Ulam sequence.
- 20 Bounds in multidimensional Szemerédi.
- 22, 25, 35, 38 Bound or record chasing.
- 29 Only a counterexample to the formal statement.
- 30, 34, 48, 99 Vague.
- 32 Shakan's method stops at 2. The log and superlog regimes were done in Dec 2026. 13 OMA issues.
- 41 A quasipolynomial bound already exists (KitaKen1).
- 51 Exact function; hard.
- 63 No method.
- 68 120 OMA issues.
- 72 No-three-in-line.
- 74 N^{d−100}; 11 OMA issues.
- 79, 80, 83 Deep structure theory.
- 81, 82 Chowla/Littlewood cosine problems; huge gaps, crowded.
- 97 43 OMA issues.
