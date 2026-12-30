# Prior-art check 2 — 10 screen targets (30 Dec 2026)

**Method.** The Semantic Scholar API returned 429 on every call, so I ran the forward-citation step through OpenAlex (`filter=cites:W…`, 2024+). It covered the original source and the frontier's key papers for every brief, about 45 papers in all. Other searches:
- arXiv API, under generalized names;
- Zenodo API, quoted and AND queries only;
- erdosproblems.com forum threads 41, 50 and 120;
- **erdosproblemaday.com**, the per-problem pages and every submission linked from #41, #50 and #120;
- erdosproblems.ai, the status lines only, because its claim lists load by script;
- the github.com/openai/math CONTENTS.md, scanned by keyword;
- GitHub repository search;
- web searches.

Nothing was downloaded or saved. Unless a referee is named, Zenodo, tracker and repository claims are **unverified**. I did not write to the Atlas, because the task allowed this file only. **The coordinator should record the #41, #50 and #120 items with `record_finding.py`.**

---

## e41 — Erdős #41 (B_3 liminf)
**VERDICT: FRONTIER MISSES a kernel-checked regularity theorem. That is the exact "progress" example the brief proposes. The problem is not settled.**
- **Iro007/erdos-41-b3-density** (GitHub, commit 84d74edf, PR #1; erdosproblemaday submission 8a6fz6, 29 Dec 2026, rated VERIFIED: Lean rebuilt, `leanchecker --fresh`, standard axioms).
  - **(4)** If A(⌊λN⌋)/A(N) → λ^{1/3} for 1 ≤ λ ≤ 3, then liminf A(N)/N^{1/3} = 0. That is regular variation, weaker than Helm, and the brief lists exactly this as beyond the frontier.
  - Also proved:
    - the pair windows [a+b, a+b+h) hold at most h elements in total;
    - a chain inequality η·c²·k ≤ 16/5;
    - no B_3 set keeps every window with κx ≤ h ≤ x full.
  - An earlier commit (submission 5xut0c, 27 Dec) has two more results:
    - a fractional B_3 weight w with W(N) ≍ N^{1/3}, all of whose B_3 subsets have A(N) ≤ C·N^{127/384}, which is a relaxation barrier;
    - #41 is equivalent to a finite statement.
- erdosproblemaday's own write-up (27 Jul 2026, GPT-5.6) claims:
  - a "parity wall" explanation;
  - a conditional theorem that #41 holds for "smooth-gap" B_3 sets;
  - 1 ≤ liminf ≤ limsup ≤ 1.51546.
- Voskresenskii, Zenodo 25465347 (21 Dec 2026): a liminf/limsup coupling inequality for every odd h that blows up as m/M → 1, so ratio-type exclusions; also liminf < 53/46.
- Constant bounds and computations:
  - Italiano, Zenodo 25691924 (Lean): liminf < 1.1345, rated VERIFIED (28xhjc);
  - Beltran (lhuvef): finite c-dense chains Y*(c,X) for c down to 1.04;
  - Ameztoy (bu0cwq, Lean): scale-gap inequalities.
- Searched: citations of O'Bryant I and II, Wang–Yang and Cilleruelo 2014; arXiv; forum (empty).

## e50 — Erdős #50 (φ(n)/n, derivative)
**VERDICT: FRONTIER MISSES two of the brief's own "progress" targets, already claimed and reviewed on erdosproblemaday. The problem is not settled.**
- **Rosales (submission nup4rk, 27 Dec 2026, rated VERIFIED, informal).** In every open interval of (0,1), the irrational points where the upper-right Dini derivative of f is +∞ have Hausdorff dimension 1.
  - The site's July 2026 report already had a dense continuum-sized set of such points.
  - This is the brief's target "f′ ∉ (0,∞) on an explicit uncountable class outside V".
- **Moreno Ruiz (daa4ll, 25 Dec 2026, rated VERIFIED by two blind Claude referees; the Lean covers only the deterministic core).** The set where f′ exists and is finite and positive has zero Hausdorff measure for the gauge r·log(1/r)/(log log 1/r)^γ, γ > 1.
- Italiano, Zenodo 25532435 (22 Dec). Claims:
  - μ((t,t+h)) ≫ h/(log 1/h)^5 (one reading done; daa4ll found no gap);
  - a weaker gauge, r(log 1/r)^{1+δ/2};
  - no right remainder O(h^γ) for γ > 200/113.

  Its analytic inputs (Gafni–Tao, Guth–Maynard, Stadlmann) are not checked.
- Already in the brief: Iro007's two-cell criterion (igke05). Not relevant: the Balsa census to 10⁹. Not credible: Bouchard, Zenodo 21778286, a "proof" via a non-mathematical framework.
- Searched: citations of Erdős 1946, Tenenbaum–Toulmonde and Deshouillers–Hassani; forum (empty).

## e120 — Erdős #120 (liminf a_{n+1}/a_n = 0)
**VERDICT: FRONTIER MISSES super-geometric results. One was refereed on erdosproblemaday. The brief's explicit test cases are still uncovered.**
- **Kawane, Zenodo 24910849 → 24993951 (9 Dec 2026), erdosproblemaday farazx, rated VERIFIED (two Claude Opus readings, Theorem 1 and Cor 2.2).**
  - Strictly decreasing null sequences with limsup ratio < 1 and log-gaps o(ln ln n) are not universal, e.g. exp(−n(ln ln n)^θ).
  - It also claims a "sharp routing-tree barrier" at gaps of order ln ln n, but that part (Thm 3(B)) is unchecked. **Read it before designing a test.**
- Y. Zhang, Zenodo 23305280 (11 Oct 2026): the same o(log log) regime, with a Lean replay of the endpoint.
- Neither covers 1/n! (gaps ≈ log n), 2^{−n²} or 2^{−2^n}.
- Off-target:
  - Rosales and Ameztoy (mreokx, di002s): finite digit masks;
  - ToskElCalcetin (wbsvsh): Cantor sets;
  - Kulkarni–Mora Cuéllar, arXiv 2611.15734: Hausdorff gauges of the exceptional scales for {1/n!};
  - Lupini and J. Chen (Zenodo): bounded ratios.
- erdosproblems.com/120 (edited 20 Dec) lists only the formal 2^{−n} case.

## lac7 — linear arboricity, Δ = 7
**VERDICT: FRONTIER MISSES conditional Δ=7 results and one unread note. The general case is not settled.**
- Uyar, Zenodo 24765093 (3 Dec 2026, Lean 4): la(G) ≤ 4 when Δ ≤ 7 and girth ≥ 50; girth ≥ 25 suffices for Class 1 or bipartite graphs. It cites "girth 253 for 7-regular graphs (Berke 2008)", which I did not locate.
- Yi Yu, Zenodo 24776013, 24807482/86/93, 24812976/82 (3–4 Dec): conditional criteria under which a matching plus k max-degree-2 subgraphs give k+1 linear forests that keep the matching. That is the brief's 6+1 route, under cycle-length conditions.
- **Haihui Zhang, "A note on linear arboricity of graphs with nonnegative characteristic"**, Zenodo 24625521 (J. Combin. Graph Theory Appl. 2(1), 2027). It is a PDF only and I did not read it. It may address Chen–Hao–Yu's Δ = 7 surface exception, so check it.
- Searched: citations of Enomoto–Péroche, Chen–Hao–Yu, Christoph et al., Chen–Folz–Shan and Mishra; arXiv; GitHub.

## aper — aperiodic automata, reset ≤ n−1
**VERDICT: FRONTIER MISSES a generalization. Not settled.**
- Adam Wolf, Zenodo 24207619 (13 Nov 2026), studies automata without involutions; this class contains every aperiodic automaton.
  - Proves rt ≤ n−1 when every letter preserves a tournament, with sharp refinements n−2 and n−3.
  - Shows that without strong connectivity rt can reach (n²+2n−7)/4.
  - **Conjectures n−1 for every strongly connected synchronizing automaton without involutions**, which strengthens B2.
- Rodaro–Venturi, arXiv 2612.02285: the quadratic Černý bound only, for aperiodic automata.
- Szykuła, EPTCS 451.3 (survey): no B2 progress.
- Searched: citations of Volkov's list, Volkov CIAA/TCS and Trahtman.

## g16 — Zhao's x+2y+3z question
**VERDICT: FRONTIER MISSES Hametner–Solymosi, which does not apply by my reading. No exponent ≥ 0.208, or any exponent above 1/5, is known for (1,2,3).**
- Hametner–Solymosi, arXiv 2609.13972 (12 Sep 2026). Claims:
  - 3x+y−2z−2w gives N^{0.5609};
  - Thm 3: greedy N^{1/(s−1)} is never optimal for *primitive* invariant forms;
  - Thm 4: N^{1/(s−2)} for primitive forms with s even and (−1)^{s/2}∏c_i not a square.
- Why it does not apply to (1,2,3,−1,−2,−3):
  - the form has two incomparable finest zero-sum partitions, {±1},{±2},{±3} and {1,2,−3},{−1,−2,3}, so it is not primitive;
  - in Thm 4 the product term is 36, a square;
  - the paper does not mention Zhao.
- Nothing cites Kosciuszko. Nothing on Zenodo, GitHub or OpenAI.
- **Caution:** log2/log28 is the exponent of a 2-digit seed in base 28. The brief's (a,a,b)~(b,b,a) lifting kills every plain digit-product set with two or more digits, so the claim holds only if its digits are coupled.

## turan — graph-property sensitivity
**VERDICT: NOTHING NEW FOUND.** Citations of Turán 1984, Wegener, Sun 2011 and Karpas since 2024 contain nothing relevant. Web, arXiv, Zenodo and GitHub found nothing after Alhamdan. I could not reach the hexagon hub, so Alhamdan is not re-verified.

## trans — sensitivity of transitive functions
**VERDICT: FRONTIER MISSES a transitive superquadratic bs/s separation. It does not settle n^{1/3}.**
- M. Kang, Zenodo 23647057/58 (25 Oct 2026): fully transitive f with bs(f,0) > C·s(f)² for every C, and bs ≥ s^α for a fixed α > 2. It adapts OpenAI #132, whose functions the brief notes are not transitive. It implies only s ≤ n^{1/α}.
- P. Anand, Zenodo 25747941 (29 Dec): same topic, access restricted.
- Li–Zhang, arXiv 2610.17100: specific families only.

## gs — monotone Gopalan–Servedio / G(d)
**VERDICT: FRONTIER MISSES small-case exact values. Neither (A) nor (B) is settled.**
- Towell, Zenodo 25437965 (20 Dec 2026). Claims:
  - Σ|f̂(i)| ≤ √deg on every function of at most 16 variables;
  - G(4) = 7/4 and G(5) = 17/8 "in arbitrary dimension".
- Zenodo 23825015: the bound holds through 12 variables.
- Kao, Zenodo 24576248: the FHKL constant K_d = Θ(d log d).
- Cao, Zenodo 24967046: Inf^{(1)} ≤ deg fails for bounded f.
- None of these concerns monotone Boolean f.

## srin-open — IP₆ sparsity, base β
**VERDICT: NOTHING NEW FOUND beyond Amano–Tate 2019 and the Dec 2026 Zenodo posts. No lower bound above 2^n was found.**
- Amano–Tate 2019 is "On XOR lemmas for the weight of PTFs", Inf. Comput.
- Boruszewski, Zenodo 24760177/78: the 26-monomial IP₆ PTF, and AND₃⊕AND₃ in 15 monomials.
- Off-target:
  - Öztop, arXiv 2612.33232: Saks's question;
  - Shiroshita, Zenodo 25592960: sign-rank and THR∘AND∘XOR;
  - arXiv 2612.00720: odd moduli.
- Searched: citations of Bruck 1990, BBGL, Amano–Tate and Öztop–Asada.
