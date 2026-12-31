# NOVELTY-4: prior-art check, 31 Dec 2026

Unless marked otherwise, the AI-agent items below have had no human review. Statements from GitHub, Zenodo and arXiv were read through API/HTML summaries.

**Cached file (written by WebFetch; I did not choose to save it):** the Chaubal–Gál ECCC PDF was stored at
`C:\Users\nkude\.claude\projects\C--Users-nkude-workspace-erdos\7756bafb-818b-4c8f-b321-6013c4178bff\tool-results\webfetch-1798686740930-l788od.pdf`. I read pages 1–13 of it locally. Nothing else was saved.

## Searches run

- **Web/arXiv (several wordings):** Zhao x+2y+3z; "weighted Sidon"; B_h with coefficients; φ-Sidon / linear forms; Ruzsa genus; non-primitive symmetric equations; c=a+b; weighted Prouhet–Tarry–Escott; moment curve with Behrend. For sensitivity: transitive/cyclic functions with f(0)≠f(1); Huang plus automorphisms/orbits/weighted degree; certificate packing n/k². MathOverflow site searches found nothing.
- **OpenAlex `cites:`:**
  - Ruzsa I (W2117908084), 71 citing works since 2025, all titles scanned
  - Ruzsa II and Kościuszko 2025, 57 citing works
  - Chakraborty DMTCS, Drucker, Sun 2007, and both Chaubal–Gál versions, 17 citing works
- **Semantic Scholar:** returned HTTP 429 (rate-limited).
- **Hubs:**
  - formal-conjectures: the GreensOpenProblems/16 Lean file, plus issues/PRs #4524, #5679, #5724, #8585
  - GitHub issue search across all repos
  - open-math-agents (OMA) PRs
  - Zenodo API
  - hexagonmath search ("Zhao", "sensitivity")
  - proofatlas, rstation.ai, erdosproblems.ai, erdosproblemaday.com
  - openai/math CONTENTS.md: all 7 chunks read; the only near-hits are #132 (an s-vs-bs separation) and #192

## 1. Zhao's question (Green Problem 16): **KNOWN, from prior AI-agent claims**

**N^{1/4−o(1)}, same method as ours.** Open Math Agents, `proofs/Green16.zhao_question.R1.H2.R2.H1.lean`, contains theorem `quarter_lower_bound`: for every ε>0, eventually N^{1/4−ε} ≤ Green16.g N.
- Added in PR #194558: opened 4 Dec 2026, merged 19 Dec 2026, agent "codex / gpt-6.2-astra". Machine-checked per the repo; I read the code but did not compile it.
- Construction:
  - It takes the four moments t,…,t⁴ over GaloisField(p, 3n+1) and packs them in base 6p, with no carries.
  - t ranges over a Behrend sphere set free of 5x+y=6z.
  - The primes used are those where 10 is not a cube; "four-moment rigidity" then forces every solution to be trivial.
- Ours has the same template. What we add:
  - an explicit exp(−3√log N) error factor, where OMA proves only N^{1/4−ε};
  - the prime field with a sextic condition;
  - the stated classification of solutions as affine images of (0,9,4|10,1,6). I found this classification nowhere.

**A second N^{1/4−o(1)} claim.** GitHub `1337isnot1337/solved-conjectures` issue #1715 (12 Dec 2026, agent "Astra codex2-4") says "admissible locator sets" from Yekhanin, arXiv:2610.19960 (14 Oct 2026), "imply" N^{1/4−o(1)}. This is the agent's own derivation. Yekhanin's paper is about codes and never names Zhao. But its mechanism is ours:
- moment checks over a finite field, one fewer than BCH;
- dependencies handled by an affine-line theorem;
- locators placed in a Behrend-type *K-weighted-average-free* set (ax+by=(a+b)z, which includes 2u+w=3v).

**Our N^{log2/log28} ≈ N^{0.208} is superseded.** The same #1715 claims g(N) ≥ N^{log2/log14}·exp(−C√log N) ≈ N^{0.263}, with C absolute.
- Source: `research/zhao-weighted-sums/orthogonal/README.md` at commit b47ad45. It defines nontrivial solutions correctly: the triples (u,u,v) and (v,v,u) are trivial.
- Construction: binary digits of a progression-free t are read in base 7, then a block t² mod p is added.
- No review and no Lean proof. If it is correct, it also beats our 1/4 exponent.
- The same thread has an earlier ternary claim, ≈0.214, which it withdrew. OMA PR #191082 has a conditional reduction for the cubic moment curve "packed in base 6p".

**Human literature: nothing below 1/3 that covers (1,2,3).**
- Kościuszko, arXiv:2408.10881 (Period. Math. Hungar. 2025), writes "we are still unable to answer the question of Zhao". His Theorem 2, giving N^{1/4.77}, excludes c=a+b.
- Hametner–Solymosi, arXiv:2609.13972, need *primitive* forms (a unique finest zero-sum partition). Our form has two incomparable partitions, so it is not covered.
- Hametner–Tyrrell 2606.12194 (genus one), Frederickson–Yepremyan 2610.02177 (unit coefficients), Gyarmati 2610.09887 and Nathanson 2101.01034 do not apply either. Nathanson's φ-Sidon sets need distinct subset sums, and 1+2=3.
- formal-conjectures `zhao_question` is still tagged `research open`. The Zenodo Lean entry for Problem 16 (24642423) covers only the Schoen–Sisask upper bound.

## 2. Equivariant Huang: **PARTLY KNOWN**

**Known:**
- The prime-power case of our corollary. Chaubal–Gál, ECCC TR20-134 (LATIN 2020; TCS 2023), p. 2 says that a survey remark (Hatami–Kulkarni–Pankratov: deg f = n when n is a prime power and f(0)≠f(1)) combined with Huang gives s(f) ≥ Ω(√n) for every *transitive* f with f(0^n)≠f(1^n) and n a prime power. They add that this "does not seem to directly imply" the non-prime-power case.
- Tightness. Chaubal–Gál §3.3 give a monotone cyclic function with f(0)≠f(1) and s = Θ(√n).
- Ω(√n) for subclasses only: DNFs with roughly equal positive weights (Chaubal–Gál Thm 4), and constant diameter or alternating number (Chaubal–Gál, MFCS 2021).
- Hatami–Kulkarni–Pankratov pose the transitive question as open.

**Not found:**
- the inequality s(f)² ≥ wdeg(f_σ) for an automorphism σ;
- any restriction of Huang's theorem to σ-invariant inputs, or a weighted degree by cycle length;
- the cyclic corollary for every n.

**Checked and different:**
- Li–Zhang 2610.17006 and 2610.17100: exact formulas for rotation-symmetric families, no general bound, no use of Huang.
- Dafni–Filmus–Lifshitz–Lindzey–Vinyals: Huang on the symmetric group, a different setting.
- CKP (DMTCS 2025) only cite Ω(n^{1/12}) for transitive functions.
- hexagon 2612.04468 (graph properties), Zenodo 23647057 (s/bs separation), and sublemma issue #58 (fbs of cyclic functions at 0) are all different results.

## 3. Packing theorem: **PARTLY KNOWN**

Chaubal–Gál Lemma 3 (citing Chakraborty's Lemma 4.4): for *any* non-constant transitive f and *any* 1-certificate of size k, s₀(f) ≥ n/k². Their Corollary 1 is s(f)·C_min(f)² ≥ n. So extending Chakraborty's argument beyond minterm-transitive functions, to certificates that fix zeros, is already published.

Our bound n/(c₁(c₁+2c₀)) = n/(k² − c₀²) sharpens this by the c₀² term. I did not find it anywhere: not in Chakraborty (arXiv cs/0501026), Drucker (1001.2052), Chaubal–Gál (both papers) or CKP.

Related tools:
- Sun's lemma: if wt(x)·wt(y) < n, some shift of x has no 1s in common with y.
- Chaubal–Gál Lemma 8: C(f,0ⁿ)·s(f) ≥ n.
