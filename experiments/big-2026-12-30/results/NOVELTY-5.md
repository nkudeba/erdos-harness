# NOVELTY-5: prior-art search, 30–31 Dec 2026

## 1. Gopalan–Servedio, limsup G(d)/d ≤ 0.7132816: NOT FOUND

No public source gives any bound below d for general Boolean f. That covers c·d with c < 1, the earlier tanh(π/2)d and ((√17−1)/4)d, and 0.7133d.

- **O'Donnell, arXiv:1204.6447 (2012):** only the trivial Σ f̂(i) ≤ I[f] ≤ deg f is known.
- **MathWorld "Gopalan–Servedio Conjecture" (updated 29 Dec 2026):** lists only the √d conjecture and its disproof. That is OpenAI family 192 (26 Sep 2026), with Toledo's Lean check (10 Oct 2026).
- **thsis.org ledger openai-math-192:** says the disproof gives no replacement bound.
- **Towell, Zenodo 25437965 v1.3.0 (20 Dec 2026):** small cubes only (≤ 16 signs). It states "No strict Boolean violation or iterated amplification is asserted".
- **Related GitHub threads:** beatarxiv #143 (20 Dec), piiiico/openai-math-counterexamples #6 and #106, and mahrud/openai-math-comments #192 (no comments). All cover finite cubes or the amplification construction.
- **Darwish, Zenodo 25791860 (30 Dec 2026):** robust sensitivity and a reverse inequality (a Gopalan–Servedio–Tal–Wigderson question). Nothing on the level-1 sum.
- **arXiv:2611.09773 (Aaronson–Ambainis proof, Nov 2026):** a max-influence bound only.
- **OpenAlex citers since June 2026:** of O'Donnell 1204.6447 (5 works) and of FHKL 1404.3396 (9 works). Neither set contains a sub-d level-1 bound. Zenodo 24576248 and 24967046 concern L1 influence of bounded functions.
- **Ingredients are known separately:**
  - Granularity f̂(S) ∈ 2^{1−d}ℤ is textbook (O'Donnell, Ex. 1.11); see also arXiv:2405.10933, Fact 18.
  - Bernstein–Walsh, harmonic measure and Riesz–Boas interpolation are classical.
  - No source combines granularity with complex-disk or harmonic-measure bounds on the bias polynomial, or uses a quadrature identity for this problem.

**Verdict:** the bound and its method are NOT FOUND. The only sub-d precedent remains FHKL's monotone d/(2π)+o(d).

## 2. Zhao (Green 16), g(N) ≤ 1.74613·N^{1/3}(1+o(1)): NOT FOUND (method family PARTLY KNOWN)

**Problem status.**
- **Green, 100 open problems PDF (current version), p. 11:** the question is stated with no update and no upper bound.
- **formal-conjectures GreensOpenProblems/16.lean:**
  - Contains `zhao_question`, a lower-bound question only.
  - Its definition was fixed in PR #5724 (11 Sep 2026, issue #5679) so that it forbids all nontrivial solutions.
- **lefttosolve.com/p/Green16.zhao_question:** open, with a lower-bound statement.

**Known context (all lower bounds).**
- **1337isnot1337/solved-conjectures #1715 (12–27 Dec 2026):**
  - The README there derives the counting bound m³ − C(m,2) ≤ 6N−5.
  - It credits N^{1/4−o(1)} to Yekhanin, arXiv:2610.19960 (14 Oct 2026), via admissible locator sets.
  - It claims N^{log2/log14−o(1)} = N^{0.2627} (comment of 12 Dec, 14:18 UTC), with no review and no Lean.
  - The remaining comments are constructions, obstructions and three-check reductions.
- **Open Math Agents:** Green16.zhao_question R1, R1.H1, R1.H2.R1(.H1/.H2), R1.H2.R2(.H1–H3…) and R3, among PRs #115953 to #401670 (29 Nov–29 Dec).
  - These are lower-bound reductions, including a near-quarter Lean file and a Behrend-plus-alteration reduction (R3).
  - OMA #241566 concerns the four-variable problem (a brute-force "answer" loophole).
- **No upper-bound improvement on (6N)^{1/3} appears anywhere I searched.** That includes Kościuszko arXiv:2408.10881, Hametner–Solymosi arXiv:2609.13972, Frederickson–Yepremyan arXiv:2610.02177, Nathanson's φ-Sidon papers (arXiv:2101.01034, 2104.06501, 2104.12711, 2111.15485) and arXiv:2607.20753.

**Analogous B_h / B_h[g] constant improvements.**
- **Same family as ours:** improvements via the distribution of sums of iid uniform elements of A.
  - Cilleruelo–Jiménez-Urroz (Mathematika 2000): a variance bound for distributions with bounded point masses (an Alon idea), giving (√(3k)·k!·g·n)^{1/k}.
  - Johnston–Tait–Timmons, arXiv:2105.03706: variance plus Berry–Esseen.
- **Sign-split trick:** Jia, Kolountzakis and Chen use x₁+…+x_{⌈k/2⌉} − (rest) for B_k. This is analogous to our "flip the sign of z".
- **Fourier test functions:**
  - Cilleruelo–Ruzsa–Trujillo (JNT 2002): (k!kgn/(1+cos^k(π/k)))^{1/k}.
  - Green (Acta Arith. 2001).
  - Timmons, arXiv:1604.00661: B₃[g] ≤ (14.3gN)^{1/3}, using exponential sums and case analysis, with no moments.
  - Yu (JNT 2007): fourth moment of the Fourier transform for B₂[g].
- **No fourth-cumulant or kurtosis argument found.** Nobody uses the weighted identity Σa⁴ = (Σa²)²/2 or treats weighted forms with distinct coefficients.
- **Variance alone does not suffice here.** It gives only k³ ≲ √42·N ≈ 6.48N, worse than counting. So the kurtosis step is the new content, and Result 2 does not follow routinely from the literature.
- **The coarse-grained barrier** (≈1.59·N^{1/3}) parallels the continuous-relaxation limits known for B_h. No such barrier for Zhao was found.

**Verdict:**
- The constant 1.74613 and the kurtosis lemma are NOT FOUND.
- The method belongs to the known "moments of iid sums with bounded point masses" family. Cite Cilleruelo–Jiménez-Urroz, Johnston–Tait–Timmons and the Jia/Chen sign split.

## Queries and sources

**Harness (`evidence.py ask`).**
- **github-issues:** "Gopalan Servedio"; "sum of degree-1 Fourier coefficients degree d"; "level-1 Fourier weight degree"; "Fourier granularity degree d Boolean"; "total influence degree d Boolean"; "square-root degree bound Boolean linear coefficients"; "Green problem 16"; "Zhao x+2y+3z"; "x+2y+3z"; "weighted Sidon set"; "B_h set upper bound constant kurtosis"; "Sidon set upper bound fourth moment constant"; "Ruzsa genus symmetric equation upper bound constant".
- **zenodo:** the same topics, plus "square-root degree Boolean singleton Fourier", "B_h set upper bound" and "bias polynomial p-biased degree Boolean harmonic measure".
- **arxiv:** the same topics. One later query ("B_h sets upper bound finite") returned HTTP 429.
- **Every relevant hit was read.** The rest were off-topic by title: omega-institute formalizations, Green-function physics and the like.

**Web.**
- **WebSearch (extended):** Gopalan–Servedio below d; Zhao, Green 16 and N^{1/3}; constants 0.78/0.71/tanh/granularity/harmonic measure; Sidon sets for linear forms; CRT/Green B_h[g]; B_h fourth moment/kurtosis; Dubickas B_h; φ-Sidon; Green 16 on proofatlas/erdosproblems.ai/erdosproblemaday/lefttosolve.
- **Site-restricted MathOverflow search:** refused (domain blocked).
- **Fetched:** MathWorld; thsis.org; Zenodo 25791860 and 25437965; arXiv abs pages 2408.10881, 1604.00661 (ar5iv), 2105.03706 (ar5iv), 2609.13972, 2611.09773, 2610.02177, 2610.19960; Green's PDF pp. 10–11.

**APIs.**
- **GitHub REST:** issue #1715 and all 18 comments; OMA #241566, #324459, #115953, #401670, #319458, #302812; issue search for "Gopalan Servedio", "square-root degree", "singleton Fourier", "linear Fourier coefficients", "Zhao x+2y+3z" and "zhao_question".
- **Raw files:** the formal-conjectures Lean file; the solved-conjectures zhao-weighted-sums README and audits.
- **arXiv export API:** Sidon AND linear forms.
- **OpenAlex:** citers of W1945290888 and W2490501045 since 2026-06; title/abstract search for "x+2y+3z".

**Cached PDFs** (WebFetch, not saved by me):
- `C:\Users\nkude\.claude\projects\C--Users-nkude-workspace-erdos\7756bafb-818b-4c8f-b321-6013c4178bff\tool-results\webfetch-1798691275877-z40p1y.pdf` (Green's open problems; pp. 10–11 read).
- `…\tool-results\webfetch-1798691323660-wvrjuc.pdf` (Plagne's B_h[g] survey; not opened).
