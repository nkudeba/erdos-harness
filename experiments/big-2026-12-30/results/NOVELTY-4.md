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

## ADDENDUM (31 Dec 2026): issue #1715, the OMA statement, higher claims

### A1. The N^{log2/log14} construction

Source: `1337isnot1337/solved-conjectures`, issue #1715, comments of 12 Dec at 14:13 and 14:18 UTC, and `research/zhao-weighted-sums/orthogonal/README.md` at commit b47ad45.

**Setup.**
- **The set T.** Let M = 2^m. T ⊂ [0, M) is a Behrend sphere set: base B = ⌊M^{1/d}⌋ with d = ⌊√log M⌋, digits below ⌊B/3⌋, and one fixed squared norm of the digit vector.
  - So u + 2v = 3w has no carries, and strict convexity forces u = v = w.
  - |T| ≥ M·exp(−O(√log M)).
- **The digit block.** Write t in binary, t = Σ t_j 2^j, and read the same digits in base 7: P(t) = Σ_{j<m} t_j 7^j.
- **The check coordinate.** Take a prime p with 3M < p < 6M (Bertrand's postulate). Set E(t) = 1 + P(t) + 7^m·(t² mod p).
- **Scaling.** E(T) ⊂ [1, 7^m·p] ⊂ [1, 6·14^m]. Take m = ⌊log(N/6)/log 14⌋.

**The argument.**
1. **No carries.** Each digit x_j + 2y_j + 3z_j lies in [0, 6], and 6 < 7. So an equal weighted sum of E-values means two things: equal weighted digit sums, digit by digit, and equal weighted residues as integers.
2. **Digit kernel.** If d₁ + 2d₂ = 3d₃ with every d_i ∈ {−1, 0, 1}, then 3 divides d₁ − d₂, and |d₁ − d₂| ≤ 2, so d₁ = d₂ = d₃. Summing over the digits gives x − x′ = y − y′ = z′ − z = D.
3. **Quadratic check.** Modulo p, the residue equation reduces to 2D(x′ + 2y′ − 3z) ≡ 0.
4. **Conclusion.** Suppose D ≠ 0. Since |D| < p and p is odd, x′ + 2y′ − 3z ≡ 0 (mod p). Its absolute value is at most 3(M − 1) < p, so x′ + 2y′ = 3z, and T then forces x′ = y′ = z. What remains is the trivial pair (v+D, v+D, v) | (v, v, v+D).

**Result:** g(N) ≥ N^{log2/log14}·exp(−C√log N), with log2/log14 ≈ 0.2627 and C absolute. I re-derived each step by hand and found no gap. Nobody has machine-checked it.

**The thread.**
- All 18 comments are by the issue's owner. Nobody else replied, and nobody rebutted it.
- `audit.md` is the author's own check: no independent review, no Lean proof. `check.py` tested six small cases exhaustively; for weights 1,2,3 that was base 2, length 18, and 2,000,376 triples.
- The owner also posted obstructions to their own method, not to the problem:
  - README §3: within this binary, base-7 model, no added label block beats the exponent.
  - Comment of 12 Dec 16:18: bounds on first-block labels (6M ≥ k^{7/3}, ceilings 3/10 and 3/11).
  - Comments of 27 Dec 08:55 and 08:59: a sharp first-block cost and a prefix-counting bound.

### A2. OMA `quarter_lower_bound`

The theorem is in `proofs/Green16.zhao_question.R1.H2.R2.H1.lean`, namespace `OMA.ZhaoQuarterBound`:

```lean
theorem quarter_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1/4 - ε) ≤ (Green16.g N : ℝ)
```

The file then closes its goal with `OMA.solution : OMA.R_Green16_zhao_question_R1_H2_R2.H1`. It contains no `sorry`, `axiom` or `native_decide`.

**Not marked kernel-checked.**
- The CI (`tools/check.sh`) runs `lake build` and `lake env lean --json`, then `#print axioms` against the allowlist {propext, Classical.choice, Quot.sound}.
- It runs no leanchecker, lean4checker or nanoda replay, and nothing in the repository says "kernel-checked". The README says only "lint, compile, axiom audit", and that Lean cannot verify that a statement matches its source.
- The file was merged automatically in PR #194558 (merged 19 Dec 2026).
- The parent reduction uses H1 only with ε = 1/132, which gives exponent 8/33.

### A3. Claims above 0.263, of 1/3 − o(1), or upper bounds below N^{1/3}

**None found.**

**OMA:**
- R1 reduces the question to integer bounds g(N)^{3(j+1)}·N³ ≥ N^{j+1} for every j.
- R1.H2.R2 reduces that to H3: weighted-rigid sets A ⊂ (ℤ/2^m)³ with |A|^{k+1} ≥ (2^m)^{k−2} for every k ≥ 11. H3 is still open. It was only split at k = 311 (PR #401670, 29 Dec), and there is no proof file for it.
- R3 (#324459) gives 1/3 conditional on hypothesis H2. R2 (#191082) is a conditional reduction on the cubic moment curve.

**solved-conjectures:**
- #1715 calls 1/3 open.
- #1447 is a candidate N^{1/3−o(1)} for the Deng–Tidor–Zhao binomial weights (1,5,10). That is a different equation, and its construction receipts were never posted.

**formal-conjectures** (#1825, #4524/#4527, #5005, #5446, #5679/#5724, #5840, #8585, #9545):
- No bound on g beyond the question itself.
- #4524 was an encoding that asserted the negative answer; #4527 fixed it.

**Zenodo:**
- "x+2y+3z": 1 hit, about Problem 24.
- "weighted Sidon", "Zhao AND solution-free", "Zhao AND Green AND Sidon": 0 hits.
- "Zhao's question": 1 hit, unrelated.

**Hexagon, ProofAtlas and Erdős trackers:**
- hexagonmath search "Green problem 16": 0 hits.
- erdosproblemaday.com and erdosproblems.ai list Erdős problems only.

**Upper bound:** the only one cited anywhere is Ruzsa's genus-3 bound, O(N^{1/3}).
