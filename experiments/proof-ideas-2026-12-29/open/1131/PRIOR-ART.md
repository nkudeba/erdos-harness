# Erdős #1131: literature and prior-claims check for "min I ≥ 2 − C/n unconditionally"

Checked 2026-12-29/30. Every page was read as data. Nothing was posted, commented, submitted or uploaded. Files fetched for reading are under this folder: `gh_repo/`, `plasma/`, `jin/`, `price/`, `yi/`, `zer/`, `palomar/`, `forum/`, `search/`.

## Verdict: PRIOR ART (several independent sources, including a Lean-checked one)

The bound min I ≥ 2 − C/n, unconditional and for all n, has been publicly proved at least four times since October 2026. One of these proofs is essentially our route. The sharp constant is also proved, and Lean-checked: lim n(2 − min I) = c* = Γ(1/4)⁴/(16π²) = Γ(1/4)²/(8Γ(3/4)²) = 1.0942198…, which is the Brutman–Toledano value.

| Date (first public) | Source | Explicit lower bound | Route | Status |
|---|---|---|---|---|
| 2026-10-23 | Unsigned manuscript attributed to Liam Price, *Sharp asymptotics for quadratic Lagrange interpolation*, github.com/Leeham06972452/1131-sharp-asymptotic, commit 36c0067 (`main.tex`, Lemma `coercivity`) | "Every distinct array satisfies I_n(Y) ≥ 2 − C/n" (C not explicit) | Christoffel split ∫ℓ_i² = χ_n(y_i) + ‖r_i‖², plus comparison with a **fixed reference Lobatto-type array** (±1 and the zeros of P_{n−2}^{(5/4,5/4)}). Uses configuration-free row bounds \|Σ_i π s_i ℓ_i⁰(y)² − π s(y)\| ≤ C/n for every y (Lemma `reference-rows`), then a dilation step that removes the endpoint hypothesis | Paper only. Also proves the sharp limit c* |
| 2026-10-24 | Kaiwen Jin, *Sharp first-order asymptotics for the squared Lagrange interpolation integral*, v1. PDF at github.com/yuiyuiui/awards, commit f76795e (committed 2026-10-24T04:04Z). Submitted in TheJustinSunPrize/awards PR #5133, which is open with no reviews | **Eq. (2.1), §2.1: I ≥ 2 − (49+8π)/(2n) + 1/[n(2n−1)] for every n ≥ 2** (≈ 2 − 37.07/n) | Christoffel bound I ≥ Σλ_n(x_i) ≥ (π/n)Σ s_i − 8/n (2.21). Trace identity nI = tr(AM⁻¹) in the Chebyshev/arcsine-orthonormal basis, with the operator inequality M + M⁻¹ ≥ 2·Id traced against A (2.14). Pointwise kernel bound F_n(cos θ) ≤ π sin θ + (10 L_cut(θ) + 17)/n (2.16), where the log term is averaged with Σ L_cut ≤ 3n (2.12) | Paper only. 45 pp. Also proves the sharp limit |
| 2026-11-16 (Zenodo 10.5281/zenodo.24267981); arXiv:2612.04889 v1 2026-12-03, v3 2026-12-24 | H. Yi, K. Gill, B. Bu, *Sharp Asymptotics for an Extremal Problem of Erdős on Lagrange Interpolation* | **Theorem 1.7: I(x) > 2 − 5/n for every n ≥ 3 and every node system** (the proof gives 2 − 4.93/n) | **§7 "An unconditional lower bound" is essentially our route.** Lemma 7.1 (duality): if \|Yp(y)\|² ≤ λ_n(y) + δ on [−1,1], then I ≥ tr Y − nδ/2. Proof by Cauchy–Schwarz, tr Y = Σ c_kᵀ Y p(x_k) ≤ I^{1/2}(Σλ_n(x_k) + nδ)^{1/2}, together with Σλ_n(x_k) ≤ I. Certificate (§7.2): Y_n = Σ_k a_k c̃_k c̃_kᵀ built on **Fejér's nodes = Legendre Gauss–Lobatto nodes** (c̃_k are the coefficient vectors of their cardinal polynomials, a_k = π√(1−f_k²)/(√(mn)·w_k), so a_k ≈ 1 in the bulk and a_1 = a_n = 0). Lemma 7.4 is a configuration-free pointwise bound \|Y_n p(y)\|² ≤ M_n(y) ≤ λ_n(y) + κ_n/n² with κ_n < 3.83. Lemma 7.5 handles the trace | Preprint (168–187 pp.), not refereed. §7 and Theorem 1.7 are already in the Zenodo version and in arXiv v1 (checked by grep in both PDFs) |
| 2026-11-30 commit; Palomar registration 2026-12-03 | Plasma AI (maintainers R. Pettry, J. Parish, A. Turner), github.com/plasma-ai/erdos-1131; Palomar **PALOMAR-2026-12-03-000011** | **Lean: `Erdos1131.lagrangeIntegral_explicit_lower_bound : 1 ≤ n → x ∈ nodeSets n → 2 − 807/n ≤ lagrangeIntegral x`** | Blueprint `lower_bound.md` §§2–4. Two reproduction identities: the cosine kernel gives I ≥ 2τ_n − n⁻²Σ‖K_c(·,φ_i)‖², and the sine kernel K_{s,+} replaces the Christoffel bound. A log kernel error (8) is averaged with equidistribution and endpoint-count lemmas (4.1–4.5) | **Sorry-free and kernel-checked.** `Challenge.lean` has 5 deliberate `sorry`s, by Comparator design. `Solution.lean` proves them. A grep of all 42 `Erdos1131/*.lean` files finds no `sorry`/`admit`/`axiom`. Palomar verified with nanoda (con-ron advisory), permitted axioms propext/Quot.sound/Classical.choice only, trust "high". Also formalizes the sharp limit (`erdos_1131`, `minI_lower_bound`, `minI_upper_bound`, `not_tendsto_one`) |

How our route compares:
- Our route is I = tr(Q_x⁻¹) ≥ Σλ_n(x_k), plus HS Cauchy–Schwarz with a fixed V = c·Q_z⁻¹ on the Gauss–Lobatto nodes z, plus a configuration-free ‖VK_y‖² ≤ λ_n(y) + B/n².
- That is the Yi–Gill–Bu §7 argument almost word for word. Their Y_n is Q_z⁻¹ for the Gauss–Lobatto nodes, written in the Legendre-orthonormal coordinates (Q_z⁻¹ = Σ_k c̃_k c̃_kᵀ), with per-node weights a_k instead of a uniform scalar c. Their duality lemma is our max(t, 4/(t + B/n)) step.
- The only differences are these:
  - our uniform weights versus their weights a_k ≈ 1 with a_1 = a_n = 0, which they chose so that |Y_n p|² has the closed form (7.5);
  - their explicit constant (5, against our B/2).
- Jin's §2.1 and Plasma's §2 are the same "fixed test operator" duality with the Chebyshev/arcsine kernel instead of Gauss–Lobatto. Their pointwise error is logarithmic and needs an averaged endpoint estimate, so it is not configuration-free.
- Price uses a fixed Jacobi(5/4)-Lobatto reference array with configuration-free row bounds, but does not give C explicitly.

Sharper results and contradictions:
- **Sharper result.** The exact constant c* ≈ 1.0942 is proved on paper by Price, Jin and Yi–Gill–Bu, and in Lean by Plasma: min I = 2 − (c* + o(1))/n, uniformly over node sets. For explicit all-n constants, the best found is Yi–Gill–Bu's 5 (4.93).
- **Contradiction.** Nothing found. Every source's bound is of the form 2 − C/n. Zeraoulia's numerical guess "c = 2" (forum, Jan 2026) is inconsistent with the Lean-checked c* ≈ 1.094, but it says nothing against a lower bound 2 − C/n.

## Task 1: Ghuffy1/erdos-1131-exact-minimum

What I read:
- Repo metadata and the commit list via the GitHub REST API.
- The full tree of 86 `.lean`/`.md`/`.tex` files on `main`, fetched raw.
- `README.md`, `Submission.lean`, `CompleteSolution.lean`, `Erdos1131Asymptotic/{Main,AsymptoticConclusion,DisproofBridge}.lean`, `references/seanm27lol-asymptotic-proof.md`, `verification/prior-art.md`, `verification/logs/axioms.log`, and `paper/exact-minimum.tex` §§1–2.

What I found:
- **Commits.** There are four, all on 2026-11-11: 85bd4c4 (the linked one), d64aff2, 04c5b15 and c92a579 (latest). `Submission.lean` is byte-identical at 85bd4c4 and at `main`.
- **What it states and proves**, for every n ≥ 1 (`Erdos1131.erdos1131_solution`, `Erdos1131Submission.complete_problem`, `OriginalProblem1131.full_original_problem`):
  - (a) The minimum is attained.
  - (b) It equals an "algebraic minimum". This is a selected real root in (0,2) of a rational polynomial R_n, of degree ≤ kd(d+1)^k with k = n−1 and d = 2n(n−1). The root is chosen by counting signatures of a rational symmetric Hermite matrix of order (d+1)^k at rational sample points.
  - (c) It includes seanm27lol's disproof of the coefficient-1 question, credited and adapted. The roots of T_{N+1} − T_{N−1}/6 give I ≤ 2 − 107/(105N) + 118/N², so n(2 − m_n) ≥ 106/105 eventually.
  - The paper also proves m_n ≥ 2/n (Cauchy–Schwarz on Σℓ_i = 1) and m_n < 2.
- **No lower bound of order 1/n.** The exact rule is not asymptotically usable; the matrices are astronomically large.
- **Sorry-free.** No `sorry`/`admit`/`axiom` in any `.lean` file. `axioms.log` shows only propext, Classical.choice and Quot.sound.
- **Does it make our result known?** No.
- The repo's `verification/prior-art.md` pointed to the Jin paper (Justin Sun Prize PR #5133), Patrick White's n = 4 result, and Formal Conjectures PR #4585. That is how the main prior art was found.

## Task 2: Palomar PALOMAR-2026-12-15-000057 v1

The entry page needs JavaScript. I read the immutable JSON record (`data.palomar-registry.org/entries/PALOMAR-2026-12-15-000057-v1.json`) and the versions file.

- **Contents.** "A Chebyshev disproof of the proposed limit in Erdős Problem 1131(ii)", by Sean Mahdavian (seanm27lol/erdos-1131-lean, commit a15dce7). Registered 2026-12-15; trust "high". Theorems: `Erdos1131.eventually_scaledDefect_ge` and `Erdos1131.not_erdos_1131`.
  - The abstract says (N+1)(2 − M(N+1)) ≥ 106/105 for all large N, and that "the exact minimum and sharp asymptotic coefficient are outside the scope".
  - This is the claim min I ≤ 2 − (106/105)/n.
- **No lower bound.**
- Its `related_formalizations` field lists **PALOMAR-2026-12-03-000011**, noted as a "separate formalization of a stronger result". That entry is the Plasma AI Lean proof in the table above. I also read its JSON record (abstract, theorem names, provenance, verification fields).
- Palomar API searches: "1131", "Erdos 1131", "Lagrange", "interpolation", "Christoffel". Only the two 1131 entries are relevant.

## Task 3: Zeraoulia, preprints.org 202601.0875

Which version I read:
- preprints.org returns a JavaScript/anti-bot page (2.6 KB), so I could not read it there.
- Crossref shows only v1 (posted 2026-01-13); v2–v4 return 404.
- I read the latest version, Zenodo 10.5281/zenodo.18290797, "…Revisited", dated 2026-01-18, file `Erdos_1131 (15).pdf`. This is the version the author's forum post calls final. I also read the metadata of Zenodo 18210226 (2026-01-11).
- ResearchGate was not tried; it is not needed, since the Zenodo version is the same or later.

Where the bound is claimed and proved:
- Main Result 2 claims "inf I ≥ 2 − C/n for some constant C > 0".
- The proof is §6: Theorem 6.1, Proposition 6.2, Lemma 6.3, Theorem 6.4. It is less than a page.

**Verdict: not a proof.**
1. It works only with "asymptotically minimizing sequences" and their weak limits. Theorem 6.1 gives λ_n(x; μ_n) = (π√(1−x²)/n)(1+o(1)) for the counting measure μ_n = Σδ_{x_k}.
   - The justification is a citation of "Lubinsky's comparison principle", with no verification.
   - It is also inconsistent with their own Prop. 4.1, under which λ_n(x; μ_n)⁻¹ = Σℓ_k(x)². That sum is O(1), and taken literally the claim would make I ≈ n.
2. Prop. 6.2 silently upgrades the o(1) to a relative O(1/n).
3. Lemma 6.3 bounds the endpoint contribution only from above. That is useless for a lower bound, and the proof is a one-line heuristic: "Near the endpoints ±1, the Christoffel function satisfies λ_n(x; μ_n) ≥ C(1−x²)^{1/2}/n."
4. Theorem 6.4 concludes from ≥ 2 − ε − C/n with: "Since ε > 0 is arbitrary, the result follows". But C depends on the compact interval J = J(ε), so the limit ε → 0 is invalid.
5. The equidistribution step (Thm 5.5) also rests on an unproved "classical result" that the arcsine measure uniquely minimizes ∫λ(x;ν)⁻¹dx.

Route and dependence on the conjecture:
- The route compares Christoffel functions of the discrete node measure with those of the equilibrium measure.
- It has **none** of the frame-operator, test-operator, duality or Gauss–Lobatto structure of our route.
- The O(1/n) claim is stated as unconditional; only the c/n expansion is conditional on Conjecture 7.1 (endpoint Airy universality). In substance, the O(1/n) step fails on its own, independent of the conjecture.
- Later literature treats it this way. Jin, Price, Yi–Gill–Bu and Plasma all call Zeraoulia's expansion conditional, and none credits it with the O(1/n) lower bound.
- The forum user mzn pointed out an internal inconsistency in the paper: its "c = 2" against its claim that the Legendre-integral nodes are optimal, which would give c = 1.

## Task 4: search log (queries and hits)

- **erdosproblems.com** (curl with a Mozilla UA): problem page (`page.html`), `/forum/thread/1131`, `/forum/discuss/1131`, `/forum/thread/1131/proof-claims` (0 proof claims), `/history/1131`. I read all 6 comments:
  - Zeraoulia ×2 (Jan 2026);
  - Alfaiz (BT97 pointer);
  - Liam Price (GPT-5.5 Pro disproof claim, 26 Apr);
  - N. Sothanaphan;
  - mzn (certified n ≤ 5 brackets and n ≤ 10 upper witnesses).

  None gives a lower bound beyond ESVV94. The page itself (edited 21 Dec 2026) lists only the Ghuffy1 and Palomar-000057 items under "Recent developments".
- **arXiv export API**: 15 queries. Phrase and field combinations of "Lagrange interpolation", "fundamental polynomials/functions", "Lagrange basis", L2/integral/square, Erdos/Erdős, 1131, Szabados/Vértesi, "Lebesgue function", "Christoffel function", Brutman, "squared Lagrange", "optimal interpolation nodes", "extremal problem", Gauss–Lobatto.
  - Relevant hit: **arXiv:2612.04889** (Yi–Gill–Bu). Read: abstract, introduction, §7 in full (v3 and v1), and the history notes.
  - Other hits were read at abstract level and are unrelated: Nevskii 2405.01254 (projector norms, linear interpolation in ℝⁿ), Takev 1801.04998, Eydelzon 2612.40222, Volchkov 2612.16511, Webb et al., and others.
- **Zenodo API**: 6 queries (Lagrange+Erdős; "problem 1131"; Zeraoulia; "fundamental polynomials"; "Christoffel function"; "Lebesgue function"). A Mozilla UA gets a 403; the default UA works. Hits:
  - Yi–Gill–Bu 24267981 (2026-11-16): read.
  - Zeraoulia 18290797 / 18210226 / 18203472 (a numerics notebook).
  - Schubr 25646371: exact minimizers for n = 5–7 and symmetric n = 8. Finite only.
  - Neroli 25158087: the integral of the Lebesgue function, a different functional.
  - Two anonymous Lebesgue-function records (#1132/#1152-type problems): unrelated.
  - Lee 24724321: unrelated.
- **GitHub repository search**: 4 queries. Nine 1131 repositories; I read every README or the relevant files:
  - plasma-ai/erdos-1131 (prior art, above);
  - seanm27lol/erdos-1131-lean (upper bound only);
  - Ghuffy1 (Task 1);
  - Leeham06972452/1131-sharp-asymptotic (prior art, above);
  - Ivaj1/erdos-1131-interpolation (certified minimizers n = 5–17, finite);
  - palmentropyc/erdos-1131 (n = 8–10, finite);
  - rohanarun/erdos-1131-disproof (upper bound via ω_n = P_n − (8/9)P_{n−2} − (1/9)P_{n−4}, Dec 2026);
  - vibemathing/problem-um-ep-1131 (harness scaffold, no mathematics);
  - the PalomarArchive copy.
- **GitHub issue/PR search**: 7 queries. Bare "1131" matches issue numbers; I narrowed with phrases until the hits were readable. Relevant hits read:
  - TheJustinSunPrize/awards #5133 (Jin), #5567 (Ghuffy1), and #3226/#4514/#2496 (closed formalization PRs; per the Ghuffy1 prior-art notes, these are scoped or numerical);
  - google-deepmind/formal-conjectures #1970 and PR #4585 (statements plus the seanm27lol disproof);
  - We-Solve/research #1410 (summarizes Yi–Gill–Bu, including "I(x) > 2 − 5/n");
  - Nervous-Machine/DEBRIEF #5 (lists Palomar-000011);
  - open-math-agents #9055/#9226 (credit for seanm27lol);
  - rjwalters/lean-genius 1131 PRs (gallery formalization of the statement and trivial facts; titles screened).
- **MathOverflow / Math.StackExchange** (StackExchange API): 22 queries (search/advanced and intitle). No relevant hit. The only near hit, MSE 4426752, is about the Lebesgue-constant identity and was read.
- **OpenAlex**:
  - ESVV94 = W7248282450; BT97 = W2034029624.
  - Works citing ESVV94: 1 (Schubr, finite n).
  - Works citing BT97: 3 (Yi–Gill–Bu; Schubr; Illán González 2001 Vigo thesis on approximating functions with singularities, title-screened, outside scope).
  - One title/abstract search ("Lagrange interpolation" "L2 norm", ≥ 1994) returned 22 hits, all numerical-PDE papers apart from Zeraoulia.
  - **8 further title/abstract searches were refused** ("Anonymous search is temporarily rate-limited"), including "fundamental polynomials", Erdős + Lagrange + extremal, "Lebesgue function" integral, and "Christoffel function" + "Lagrange interpolation". This gap is covered by arXiv, Zenodo, zbMATH and the literature reviews of the four 2026 papers.
- **zbMATH Open API**: lookups of ESVV94 (Zbl 0817.41006) and BT97 (Zbl 0904.41001), and their reviews.
  - BT97 is numerical only. Its review says c₁ = 1.094219… by Richardson extrapolation, and an "Average" node set is conjectured.
  - Citation queries (`ci:`/`rf:`) returned nothing through the API.
  - `au:Vértesi ti:interpolation` gave 94 titles, screened. Possibly relevant: Erdős–Szabados–Vértesi 1995 "On the integral of the Lebesgue function of interpolation II" (the L¹ functional, a different problem) and Vértesi's surveys of 2006 and 2013 ("Paul Erdős and interpolation: problems, results, new developments"; review unavailable for licensing reasons). No post-1994 classical paper with a lower bound 2 − O(1/n) was found.
  - All four 2026 papers state, after their own literature checks, that ESVV94's 2 − O((log n)²/n) was the best lower bound before 2026, and that BT97 was numerical. Plasma also notes Bloom's page recorded nothing beyond 1994 as of 25 Nov 2026.
- **rstation.ai**: sitemap index plus 9 sub-sitemaps (6,698 URLs; problem slugs contain no Erdős/interpolation problem) and 7 site searches ("Lagrange", "interpolation", "\"Lagrange interpolation\"", "Erdos 1131", "Erdős 1131", "Christoffel", "Szabados"). No relevant hit.
- **proofatlas.ai**: sitemap (752 URLs), grep for 1131/interpol/Lagrange/Lebesgue/Christoffel/Legendre/erdos. No relevant hit.
- **hexagonmath.org**: the Ghuffy1 paper page plus 4 searches. Only the Ghuffy1 paper is relevant; the others are #1132/#1152 and Lagrange-in-Lean items.
- **Other pages read**:
  - the teorth/erdosproblems wiki (1131: GPT-5.5 Pro, 26 Apr, "candidate partial result") and `problems.yaml` (1131 still "open");
  - the plasma-ai README and `blueprint/lower_bound.md` §§0–4;
  - Price's `main.tex` intro, §3 and the coercivity proof;
  - Jin's paper §§1–2.2 and references.
- **Hosts that refused or could not be read**: preprints.org (anti-bot page); OpenAlex search (rate limit, 8 queries); Zenodo with a browser UA (403; worked without it); zbMATH citation operator (no results); the Palomar entry HTML (needs JavaScript; I read the JSON instead). ResearchGate was not attempted.

## Task 5: conclusion

PRIOR ART.
- The unconditional bound min I ≥ 2 − C/n for all n is proved in:
  - Jin (2026-10-24), Eq. (2.1), C = (49+8π)/2;
  - Price (2026-10-23), Lemma coercivity, C not explicit;
  - Yi–Gill–Bu (Zenodo 2026-11-16 / arXiv:2612.04889), Theorem 1.7, C = 5 for n ≥ 3;
  - Plasma AI Lean (Palomar 2026-12-03), C = 807 for n ≥ 1, sorry-free and kernel-checked.
- Yi–Gill–Bu §7 uses our route almost exactly: duality and Cauchy–Schwarz, a Gauss–Lobatto (Fejér) certificate, and a configuration-free bound λ_n(y) + O(1/n²).
- The sharp constant c* = Γ(1/4)⁴/(16π²) ≈ 1.0942 is also proved in all four, and Lean-checked by Plasma.
- What, if anything, remains ours: the uniform-weight choice V = c·Q_z⁻¹, if it really gives ‖VK_y‖² ≤ λ_n(y) + B/n² (Yi–Gill–Bu use endpoint-vanishing weights a_k), and the frame-operator presentation. That is not a new result.
