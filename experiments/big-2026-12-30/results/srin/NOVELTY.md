# Novelty check: 26-monomial PTF for IP_6 (Srinivasan's 3^n question)

Checked 30 Dec 2026. No pages or PDFs were saved. I read only HTML pages and metadata APIs (arXiv abs/ar5iv, DataCite, Crossref, Semantic Scholar, OpenAlex, MaRDI, GitHub, Zenodo).

## Verdict: KNOWN

The bound s_3 < 27 (and so lim s_n^{1/n} < 3) was published in 2019. The exact 26-monomial IP_6 PTF and the 26^{1/3} bound were posted twice on Zenodo on 1–2 Dec 2026, four weeks before our result.

## Sources that settle it

1. **Amano & Tate, "On XOR lemmas for the weight of polynomial threshold functions", Information and Computation 269 (2019), 104439, doi:10.1016/j.ic.2019.104439.** Source: the Semantic Scholar API abstract. The paper constructs polynomials that sign-represent the XOR of k disjoint copies of AND_n and are *strictly shorter than (min length of AND_n)^k, for every k≥2, n≥2 except k=n=2*. IP_{2k} is exactly ⊕_k AND_2, and L(AND_2)=3. So n=2, k=3 gives spar(IP_6) < 27, and submultiplicativity gives a base below 3. This answers Srinivasan's question in the negative.
   - The single exception, k=n=2, is IP_4. That fits **our value spar(IP_4)=9=3²**.
   - Earlier version: **Amano, "On XOR Lemma for Polynomial Threshold Weight and Length", LATA 2016, LNCS pp. 259–269, doi:10.1007/978-3-319-30000-9_20.** Its abstract (Springer page) gives a shorter polynomial for f⊕f with f=AND_n, n≥3. That is a counterexample to **Servedio's multiplicativity question**. Its reference list cites the Simons 2014 open-problems collection (Filmus et al.) and Sezener–Oztop 2015.
   - Not verified: a search-engine summary said the 2019 abstract credits the n=2 case (inner product) to **Sezener & Oztop 2015**. I could not confirm this wording from a primary page, because ScienceDirect, ResearchGate and zbMATH refused access. I did not get the exact length Amano–Tate give for IP_6 (26 or fewer).
2. **Zixuan He (Univ. of Glasgow), "A 26-monomial strict sign representation of three-bit inner product", Zenodo, doi:10.5281/zenodo.24700586 (record 24700587), issued 2026-12-01, CC BY 4.0.** Source: DataCite metadata. It gives an explicit 26-term square-free polynomial for IP on 3+3 bits with signed margin 2. It calls this a counterexample to Srinivasan's 3^n (O'Donnell's Problem 23) and states 26^k·3^r for n=3k+r. It leaves the 6-variable minimum open. The Zenodo landing page and API now return **HTTP 410 Gone**. DataCite still lists the DOI as "findable" (updated 2026-12-18).
3. **Krystian Boruszewski, "Sub-3^n Polynomial Threshold Function Sparsity for Inner Product Modulo 2 and a Counterexample to Sparsity Multiplicativity", Zenodo, doi:10.5281/zenodo.24760178 (concept 24760177), 2026-12-02.** It gives an explicit 26-monomial integer PTF for IP_6 and states mon±(IP_2n) ≤ 26^⌊n/3⌋·3^(n mod 3), base 26^{1/3}≈2.9625. It also gives 15- and 11-monomial PTFs for AND3⊕AND3 and AND3⊕AND2, refuting Servedio's conjecture, and proves mon±(AND_k)=k+1. The proofs are in Lean 4 with a Python checker, and the record discloses AI generation ("GPT-6.2 Astra", "Gemini 4 Neon"). Code: github.com/NOELOO6/unsolved-science-solutions, solutions/FORM-20164/inner-product-ptf-sparsity. Its README lists 26 (mask, weight) pairs with weights −17..16 and margin 1. It says heuristic search suggests IP_4 = 9 but does not prove it. It leaves the limiting base open in [2, 26^{1/3}].

## Other queries and sources checked (no prior claim found)

- WebSearch queries: "polynomial threshold function inner product mod 2 sparsity number of monomials 3^n Srinivasan"; O'Donnell open problems + PTF sparsity; "sign representation" "inner product" mod 2 sparse; "26-monomial"; "PTF sparsity" "inner product" 2026; "Srinivasan conjecture … refuted"; Sezener–Oztop densities; "XOR lemma" PTF weight and length; 6-variable bent minimal density; cstheory/MathOverflow; hexagonmath/Palomar/OpenAI.
- **O'Donnell, arXiv:1204.6447** (ar5iv): states the problem (Srinivasan 2010) and Servedio's stronger st question. No status update.
- **Gál et al., arXiv math/0702773**: tight 2^n for a different (exact {0,1}) setting. Not relevant.
- **cslib-frontier PR #7867** (merged 23 Nov 2026): Lean proof of the 2^n lower bound only (O'Donnell Cor. 5.11).
- **arXiv 2612.00720** (Tomar; IP/Kronecker lower bounds), **2612.35214** (Wunderlich; PP protocols), **2612.33232** (Oztop, 20 Dec 2026; minimum density beyond Fourier support, Saks question): none mention Srinivasan's question or 26 monomials.
- **Sezener & Oztop, Neural Computation 27(8):1796–1823 (2015)**: the Crossref abstract says it has exact results for 4 and 5 variables, bounds for 6 variables and bent-function links. The full text (MIT Press, Ozyegin repository) returned 403, so I could not read their table to check IP_4 = 9 or a 6-variable inner-product figure. **arXiv 1504.01167** (heuristics) and **2007.02509** (Oztop–Asada): no IP_4/IP_6 values in the abstract or text read.
- Semantic Scholar citing list for Sezener–Oztop: Amano 2016, Amano–Tate 2019, the RL low-density (2022) and combined weight/density (2022) papers. I did not read the 2022 papers.
- No cstheory, MathOverflow, hexagonmath, Palomar or OpenAI hits on this question.

## IP_4 = 9 check

This is consistent with the literature, but I did not find a printed table that states it. Amano–Tate's only exception (k=n=2) means ⊕_2 AND_2 = IP_4 has no PTF shorter than 3² = 9. Boruszewski's README also reports 9 from heuristic search. Sezener–Oztop's exact 4-variable table probably covers it, but I could not read it.

## Bottom line

Do not claim novelty. The qualitative answer to Srinivasan (s_n < 3^n eventually) is Amano–Tate 2019. The exact 26-monomial IP_6 witness and the 26^{1/3} bound were posted 1–2 Dec 2026 (He; Boruszewski). What may still be open: the exact value of spar(IP_6), whether 25 or fewer is possible, and the true limiting base in [2, 26^{1/3}].
