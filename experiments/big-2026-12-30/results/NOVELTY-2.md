# NOVELTY-2: prior-art search (31 Dec 2026)

## What was searched

**Web searches, in several wordings:** "PTF sparsity / threshold density / sign-representation monomials, inner product mod 2"; "Srinivasan 3^n conjecture disproved"; "26 / 77 / 78 monomials"; "IP8 / 8 variables"; "lower bound better than 2^n, bent, constant factor"; "transitive sensitivity n^{1/8}, n^{1/6}, n^{1/5}"; "transitive degree n^{1/3}"; "OpenAI 2026 block sensitivity / PTF".

**OpenAlex forward citations (`cites:`):**
- Amano–Tate IC 2019 (W2969420622): 5 citing works.
- Amano LATA 2016: 0.
- Sezener–Oztop NeCo 2015 (W2129712884): 12.
- O'Donnell arXiv:1204.6447: 31.
- Boruszewski Zenodo: 0.
- Chakraborty–Kayal–Paraashar ICALP'22 and DMTCS'25: 6.
- Kulkarni–Tal CJTCS'16: 21.
- Sun 2007 (both versions): 22.
- Chaubal–Gál LATIN'20 and TCS'23: 3.
- Huang 2019, filtered by "transitive" (33) and by "symmetric sensitivity lower bound" (94; first 50 read).

**Other sources:**
- OpenAlex topic searches limited to 2026.
- Semantic Scholar abstracts.
- Zenodo API and record pages.
- hexagonmath.org (site search and arXiv-style API).
- erdosproblemaday.com (home and board).
- The todayinai leads list on GitHub.
- OpenAI math index (kisonecat TCS page).
- Boruszewski's GitHub folder.
- Amano's publication page and GitLab repository.

**Limits:**
- He's record (zenodo 24700586/24700587) now returns HTTP 410 Gone. Only a search snippet was seen: "A 26-monomial strict sign representation of three-bit inner product", v1.0, 1 Dec 2026.
- Full texts of Sezener–Oztop 2015 and Amano–Tate 2019/LATA 2016 were **not read**. They are paywalled or PDF-only, and the rules forbid downloads.
- One WebFetch of an ECCC "download" URL was auto-cached as a PDF by the tool, in the session tool-results directory. I read pages 1–3 of that cache for the Chaubal–Gál quote below.

## Key finding for Group 1: sub-3^n was already known in 2015–2019

The Amano–Tate abstract (Information and Computation 269, 2019, 104439; confirmed via Semantic Scholar) works in the ±1 basis. It says they "give a construction of polynomials sign-representing ⊕k AND_n whose length is strictly smaller than the k-th power of the minimum length of a polynomial sign-representing AND_n, for every k ≥ 2 and n ≥ 2 except for k = n = 2". It then adds: "Previously, such polynomials were known only for n = 2 (Sezener and Oztop, 2015)."

Why this matters:
- ⊕k AND_2 = IP on 2k bits (up to negating the output).
- The minimum length of AND_2 is 3.
- So **s_k < 3^k for every k ≥ 3** follows from Amano–Tate (LATA 2016 / IC 2019), and Sezener–Oztop (Neural Computation 27(8), 2015) already had the n = 2 case. Their abstract claims "strong bounds for six-variable" functions and links to bent functions; IP_3 is the standard 6-variable bent function.
- Consequences: s_3 ≤ 26 is not new. Implicitly s_4 ≤ 26·3 = 78 is known as well. Srinivasan's 3^n question was answered before the December 2026 Zenodo posts by He and Boruszewski, which cite neither paper.
- Boruszewski's "counterexample to multiplicativity" (AND3⊕AND3 with 15 < 16 monomials) is also covered by Amano–Tate's k = 2, n = 3 case.

## Verdicts

**1a. s_3 = 26 exactly: PARTLY KNOWN.**
- The upper bound s_3 ≤ 26 (sub-27) is known from Sezener–Oztop 2015 and Amano–Tate 2016/2019, and again from He and Boruszewski (Dec 2026).
- The matching lower bound s_3 ≥ 26 was NOT FOUND in any accessible text. Boruszewski's README calls the exact value of IP_6 open.
- Caveat: Sezener–Oztop's six-variable bounds may include an exact or near-exact value for IP_3. Their full text must be checked before claiming exactness is new.

**1b. s_4 ≤ 77, so lim s_n^{1/n} ≤ 77^{1/4} ≈ 2.96226: NOT FOUND, but unverified against the main prior source.**
- s_4 < 81 is known (Amano–Tate covers k = 4, n = 2), and ≤ 78 follows trivially from 26·3.
- No source states 77 or an asymptotic base below 26^{1/3} ≈ 2.96250.
- Note that the gain over 26^{1/3} is only about 2.4·10⁻⁴.
- Risk: Amano–Tate's general ⊕k AND_n construction may give a better length for k = 4, or a better asymptotic base. Their full text must be read before calling 1b new.
- The "previous best" should be credited to Sezener–Oztop/Amano–Tate, not to the 2026 Zenodo posts.

**1c. s_n > 4.91·2^n for n ≥ 14, and s_3 ≥ 23 by hand: NOT FOUND.**
- The only lower bounds found are 2^n in the ±1 basis (Bruck 1990, spectral) and 2^n in the 0/1 basis (Basu–Bhatnagar–Gopalan–Lipton, math/0702773, a different basis).
- Also found: weak-density and sign-rank type bounds of order 2^{n/2} (O'Donnell–Servedio, Forster).
- No constant-factor improvement over 2^n and no second-moment argument turned up, including in every forward citation of Amano–Tate and Sezener–Oztop (e.g. Oztop–Asada 2020/2022; Oztop arXiv:2612.33232, 20 Dec 2026, no inner product; Zenodo 25575526; Tomar arXiv:2612.00720, circuits, not sparsity).

**2. Transitive functions: PARTLY KNOWN.**
- **The brief's baseline was wrong.** Chaubal–Gál, ECCC TR20-134 (LATIN 2020; TCS 946 (2023) 113687), write: "It is implicit in a paper by Sun [22] that for a transitive function f on n variables, bs(f)·s(f)^2 ≥ n. Together with Huang's result this gives that any transitive function f on n variables has s(f) ≥ Ω(n^{1/6})."
  - So **s ≥ n^{1/6} is KNOWN.**
  - Chakraborty–Kayal–Paraashar (arXiv v6, 2025, Table 3) still list s = Ω(N^{1/8}), derived from deg = Ω(N^{1/4}) through Kulkarni–Tal's deg~ bound plus Huang. Their introduction says Ω(n^{1/12}). Neither notices Chaubal–Gál.
- **s·deg ≥ √n:** NOT FOUND as stated.
- **s·fbs(f,0^n) ≥ n:** NOT FOUND as stated. Close relatives are known: Sun's implicit bs·s² ≥ n (above), and Kulkarni–Tal's RC(f) = Ω(√n) for transitive f.
- **s = Ω(n^{1/5}):** NOT FOUND. The best published bound found is n^{1/6} (Chaubal–Gál). No exponent above 1/6 appears in any source checked.
- **deg = Ω(n^{1/3}):** NOT FOUND. The best published bound is Ω(n^{1/4}) (Kulkarni–Tal via deg ≥ deg~; CKP Table 3). The Ω(n^{1/3}) conjecture in the literature is for sensitivity.
  - Caution: deg ≥ n^{1/3} does not follow from n ≤ s·fbs ≤ s·O(deg~²) together with Huang alone, which give n^{1/4}. Re-check that derivation.
- **2026 items checked, none with lower bounds in n:**
  - M. Kang, Zenodo 23647057 (25 Oct 2026): transitive f with bs(f,0) > C·s(f)², built on OpenAI's 25 Sep 2026 superquadratic bs-vs-s manuscript.
  - P. Anand, Zenodo 25747941 (29 Dec 2026): "Superquadratic Block Sensitivity Separations for Transitive Boolean Functions". Restricted access; the description reads "Preprint manuscript (restricted access pending verification and public release)"; no files are visible.
  - Li–Zhang arXiv 2610.17100/2610.17006 (rotation-symmetric only), Long arXiv 2610.09725 (probability), Rupp PSU thesis 2026, OpenAI math index (#132, #127), hexagonmath.org, erdosproblemaday.com: nothing relevant.

## Recommended before any "new" claim

1. Read Amano–Tate (IC 2019, open access) and Sezener–Oztop (NeCo 2015) in full. Look for exact or upper values for ⊕3 AND_2 and ⊕4 AND_2, any lower bound for IP_3, and any asymptotic base.
2. Cite Chaubal–Gál for n^{1/6}. Present 2 as improving n^{1/6} → n^{1/5} for s and n^{1/4} → n^{1/3} for deg, and verify the deg derivation first.
