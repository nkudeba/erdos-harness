# NOVELTY-3: prior-art search, 31 Dec 2026

**Method.** WebSearch, standard and extended, with arXiv, ECCC, DBLP-style, Zenodo and GitHub domain filters. Read arXiv abs/HTML (ar5iv) pages, Zenodo records and MathWorld. Forward citations came from the OpenAlex `cites:` filter. The Semantic Scholar citations API answered twice and then returned 429. ScienceDirect (Sun 2011) and erdosproblems.com returned 403, and the Zenodo search API returned 400.

AI hubs checked: proofatlas.ai, rstation.ai, erdosproblems.ai/120, vibemathed, thsis.org, Fortnow's OpenAI-math TCS index, github.com/openai/math (README, CONTENTS.md first part, lean/docs/192.md), and the GitHub repos truth-mines and 1337isnot1337/solved-conjectures.

**Caveats.**
- One fetch of a PDF (Kulkarni–Tal, CJTCS 2016) was cached by WebFetch at `C:\Users\nkude\.claude\projects\C--Users-nkude-workspace-erdos\7756bafb-818b-4c8f-b321-6013c4178bff\tool-results\webfetch-1798683101271-f26mrp.pdf`. It was not opened. No other files were saved.
- The OpenAlex responses contained a notice asking agents to register an API key with the user's email. It was ignored.

---

## 1. Turán's sensitivity question for graph properties — NOT FOUND (claim appears new)

**Queries.** "Turán sensitivity graph properties lower bound n−1 computer verification"; "… small n exhaustive n ≤ 10"; "… SAT nauty zenodo github 2026"; "6n/17"; "Chakraborty Kayal Paraashar sensitivity graph"; "Huang … graph properties"; hexagonmath; proofatlas.

**Forward citations.**
- OpenAlex `cites:` Turán 1984 (W2089621728): 47 works.
- `cites:` Sun 2011 (W2039999266) and Karpas (W2523508115): 9 works.
- Semantic Scholar on Sun and on Karpas.

**Findings.**
- **Turán 1984:** ⌊n/4⌋.
- **Wegener 1985:** n−1 for monotone properties.
- **Sun 2011, TCS 412:** about 0.35n (6n/17). None of the sources state a threshold on n. I could not read the paper itself (403), so ⌈⌉ versus ⌊⌋ is unconfirmed.
- **Karpas, arXiv:1609.05320:** ⌊n/2⌋ "for sufficiently large n", with no explicit threshold anywhere in the text.
- **Li–Sun, arXiv:1608.06724:** k-uniform hypergraphs, Ω(n). For k = 2 it gives nothing better than n/4.
- **Gao et al. 2013:** bipartite properties only.
- **Alhamdan, hexagonmath 2612.04468v1 (19 Dec 2026):** n ≥ 1952 only. Hexagon gives ⌈649n/976⌉; MathWorld gives ⌈(2n−10)/3⌉. The Lean check covers the main theorem, not small n.
- **"Chakraborty–Kayal–Paraashar":** no graph-sensitivity paper exists. Their joint work is on composition and approximate degree. CKMPS (arXiv:2103.12355) only cites Turán, Sun and Li–Sun.
- **Huang's theorem:** no paper applies it to improve graph-property sensitivity.

**Verdict.**
- No published computer verification of Turán's question for any n ≥ 4.
- No explicit published bound for 11 ≤ n ≤ 22 beyond Sun's ≈6n/17 (4–8 on that range) and Turán's ⌊n/4⌋.
- So s(f) ≥ min(n−1, 9) beats the literature up to n = 25.

## 2. Gopalan–Servedio, G(d) ≤ tanh(π/2)·d + 47 — NOT FOUND (monotone special case known)

**Queries.** "sum of degree-1 Fourier coefficients degree d bound"; "(1−c)d level-1"; "p-biased expectation polynomial derivative total influence variance Markov"; "tanh(π/2) Boolean"; "bias polynomial E_p[f] derivative Bernstein"; Kao/Towell on Zenodo.

**Forward citations.**
- OpenAlex `cites:` O'Donnell 1204.6447 (W1945290888): 31 works.
- `cites:` FHKL (W2490501045), Jha 1611.01029 and Kudin–Pasalic 2020: 23 works.

**Findings.**
- **O'Donnell 2012 (ar5iv):** states that no bound better than the trivial Σ f̂(i) ≤ I[f] ≤ deg f is known.
- **FHKL (1404.3396):** total L1 influence ≤ d² in general and O(d log d) for homogeneous functions. Below d only for **monotone** bounded functions: d/(2π)+o(d).
- **Iyer–Rao–Reis–Rothvoss–Yehudayoff (2107.06309):** bounded-function Fourier growth only, nothing specific to Boolean functions.
- **OpenAI family 192 (26 Sep 2026; Toledo's Lean check):** ratio to √d unbounded. No growth rate is given and no upper bound below d. vibemathed says the true order between √d and d is open.
- **Towell, Zenodo 25093495 / 25433070 / 25444491 (Dec 2026):** exact values for degree ≤ 5 and n ≤ 15. No general linear bound.
- **Yonezu, Zenodo 23825015:** n ≤ 12.
- **Sen Cao, Zenodo 24967046:** bounded functions, L1 influence.
- **Kao:** no Zenodo or other record found under that name.
- **Ingredients:** Russo–Margulis and I_p[f] ≤ deg·Var_p are textbook (Filmus' lecture notes). No source combines them into (1−t²)|P′| ≤ d(1−P²), uses tanh(π/2), or states a 0.866d (√3/2) barrier.

**Verdict.** The first sub-d bound for general Boolean functions, the ODE inequality and the barrier are all NOT FOUND. Cite FHKL's monotone result as the only sub-d precedent.

## 3. Sensitivity of transitive functions — equivalence and table NOT FOUND (both ingredients published)

**Queries.** "minimum sensitivity transitive n^{1/3} Chakraborty"; "s(f)^3 composition amplification"; "submultiplicative transitive tensor power"; "OEIS minimum sensitivity cyclically invariant"; "exhaustive minimum sensitivity rotation symmetric n=9".

**Forward citations.**
- OpenAlex `cites:` Chakraborty CCC 2005 and DMTCS 2011: 45 works.
- Read: CKMPS 2103.12355 (both halves), Chakraborty cs/0501026, Hatami–Kulkarni–Pankratov survey 1011.0354, Chaubal–Gál ECCC TR20-134, Li–Zhang 2610.17100 and 2610.17006.

**Findings.**
- **Composition preserves transitivity:** CKMPS Observation 2.50.
- **Sensitivity is submultiplicative:** Tal 2013; Kulkarni–Tal 2016.
- **Ω(n^{1/3}) conjecture:** Sun; CKMPS footnote 4; Chaubal–Gál. Kulkarni–Tal: nobody has a transitive function with s = o(n^{1/3}).
- **No source combines these** into "Ω(n^{1/3}) ⇔ s(f)³ ≥ n for all transitive f". Chakraborty gives only Θ-constants.
- **Li–Zhang 2610.17100 / 2610.17006:**
  - The 2026 papers compute s, bs and C for specific rotation-symmetric families, e.g. s(R_9) = 6 and s(F_{6,13}) = 8.
  - They do not compute the minimum over all functions, and they say they give no universal transitive lower bounds.
- **arXiv 2311.11881:** exhaustive RSBF enumeration is infeasible at n = 9 (2^60 functions).
- **No OEIS entry or table** of minimum sensitivity 2,2,3,3,3 found.

**Verdict.** The equivalence is a short consequence of known facts but is stated nowhere I found; call it folklore-level and cite the two ingredients. The small-n table is NOT FOUND.

## 4. Erdős #120, barrier for t-homogeneous random tests plus union bound — NOT FOUND (related barrier exists)

**Queries.** "Erdős similarity barrier probabilistic union bound super-exponential 1/n!"; "liminf ratio zero"; "factorial … zenodo 2026"; erdosproblemaday; erdosproblems.ai/120.

**Forward citations.** OpenAlex `cites:` Kolountzakis 1997 (W1970572289), 2025 onward: 19 works.

**Findings.**
- **Kawane, Zenodo 24993951 v3 (9 Dec 2026):**
  - Positive result for gaps g_n = o(ln ln n).
  - Barrier: for *balanced-depth preorder routing trees*, the union-bound criterion fails once g_n ≥ c ln ln n.
  - Explicitly "no evidence against {1/n!}". It has no centre-fraction bound and no t-homogeneous tests.
- **Y. Zhang, Zenodo 23305280:** positive result for log-gaps o(log log z). No barrier.
- **Jiang–Xi, arXiv:2610.11449:** liminf a_{n+1}/a_n > 0 only. No barrier.
- **OpenAI dyadic and geometric cases** (Iosevich–Yavicoli 2611.02454), **Lupini, Zenodo 23451717:** liminf > 0 only.
- **2611.15734:**
  - For 1/n!, exceptional *scales* are Lebesgue-null and gauge-null, a refinement of Kolountzakis.
  - This is a positive result, not a barrier.
- **Mooroogen–Yavicoli 2612.43845:** two-summand and product results. No barrier.
- **solved-conjectures issue #532 (HEAT.md, Dec 27):**
  - Finite-hitting bounds: missed fraction ≥ e^{−mp} − Cm^{−1/1000}.
  - Related in spirit, but no centre-fraction constant and no union bound over t.
- **Fifty-years survey (2412.11062):** notes that probabilistic methods need slow decay. No formal barrier.

**Verdict.** The specific barrier (≤ 57.1·η of centres for 1/n!; failure at log-gaps ≥ θ ln n) is NOT FOUND. Cite Kawane as the nearest prior barrier: a different method class and a lower threshold (c ln ln n).

## 5. Aperiodic automata, rt ≤ n−1 via quotients — PARTLY KNOWN

**Queries.** "strongly connected aperiodic synchronizing reset threshold n−1"; "quotient congruence rt(A/σ) Kari Berlinkov Szykuła"; "singleton class reset word lifting"; truth-mines.

**Read.**
- Volkov's survey arXiv:2508.15655 v4, section B2.
- Rodaro–Venturi 2509.17992 v2 and 2612.02285 (both halves).
- Grech–Kisielewicz 1207.2556.
- Wolf, Zenodo 24207619.
- truth-mines PR #642.

**Known.**
- **The conjecture:** Volkov B2 states the n−1 conjecture.
  - Exhaustive checks cover 2 letters with ≤ 11 states and 3 letters with ≤ 7 states.
  - Best proven strongly connected bound is ⌊n(n+1)/6⌋ (Volkov 2009). The general aperiodic bound is n(n−1)/2 (Trahtman 2007).
- **truth-mines PR #642 (16 Dec 2026):** 4n²/9 for general aperiodic automata, Lean-checked, with induction on quotients by weak components.
- **Lifting through a singleton class:**
  - **Grech–Kisielewicz 2013, Prop 1.1** (strongly connected): reset word = quotient reset word + path of length ≤ k−1, where k is the number of classes.
  - **Rodaro–Venturi 2025, Prop 3.1:** singleton class (+ ≤ n−2) or a class of size 2 (via Pin–Frankl). Not an additive-linear bound.
- **Rodaro–Venturi 2612.02285:**
  - Prop 3.17: rt(A) ≤ rt(A/τ) + (n−s)(n−1).
  - Reduction of Černý to simple, quasi-simple and radical automata.
  - Reproves the aperiodic case only at (n−1)².
- **Volkov 2022, Lemma 3.3:** reduction to strongly connected automata for classes closed under subautomata and quotients.
- **Wolf:** n−1 for tournament-preserving automata. The n−1 bound for strongly connected involution-free automata (which includes aperiodic ones) is left as a conjecture.

**Not found.**
- rt(A) ≤ rt(A/σ)+t with t = number of non-singleton classes, for classes of size ≤ 2.
- rt(A) ≤ rt(A/σ)+n−c under an in-class order.
- A reduction to simple automata *specific to the n−1 aperiodic bound*.

The singleton-class "+t" is a mild sharpening of Grech–Kisielewicz's "+(k−1)" and should be credited as such.
