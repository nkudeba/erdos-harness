# Erdős #1060: novelty check of the three barrier results B1–B3

Date: 2026-12-30. I only read and searched: nothing was posted, I signed in nowhere, and no personal data was sent.

## Verdicts

| Claim | Verdict | Short reason |
|---|---|---|
| B1 (structure of an irreducible P with P \| Φ_d(g)) | **classical algebra, new application** | The norm structure and φ(d) \| deg P are Capelli's theorem (Capelli 1897; Schinzel 1982 and 2000). Local insolubility and Birch rank ≤ 2 are elementary. No source applies any of it to #1060's polynomial families, or draws the consequence that a quadratic top node must be a norm from Q(√−3) or Q(i), which needs a one-variable Bunyakovsky or Landau statement. |
| B2 (every differing node is positive on R^r, of even degree ≥ 2; at least two differing nodes) | **partly known** | cubres Prop 1 already excludes affine forms, for cubefree exponents (≤ 2) and any number of parameters. The general-exponent statement was not found anywhere, nor positivity of every differing node on R^r, nor "at least two differing nodes". |
| B3 (odd case: some differing node has degree ≥ 4; classification of Φ_3 two-cycles in C[t]) | **partly known** | The integer analogue is Mills 1953, Theorem 3 (x \| y²+y+1, y \| x²+x+1, by Vieta descent). cubres already applies it to #1060, with Prop 2 "forced cubic predecessor". The polynomial-ring classification, and the conclusion that no odd family has all differing nodes quadratic, were not found. |

## B1: details and sources

**Known part: Capelli's theorem (classical).**
- Statement: let f be irreducible over K with f(α) = 0, and let g − α = c ∏ φ_i^{e_i} over K(α). Then f∘g = c ∏ N_{K(α)/K}(φ_i)^{e_i},
  and every irreducible factor of f∘g has degree divisible by deg f.
- With f = Φ_d and K = Q, this is exactly B1's "P = c·N(π) with Q(ζ_d) ⊂ k, and φ(d) | deg P". It also gives the
  components on the level sets {g = ζ}, which are the zero sets of the φ_i.
- Source I read in full: A. I. Bonciocat, N. C. Bonciocat, Y. Bugeaud, M. Cipu, M. Mignotte, "Irreducibility criteria for some
  classes of compositions of polynomials with integer coefficients", Bull. Math. Soc. Sci. Math. Roumanie 65(113), no. 2 (2022),
  149–180 (rms.unibuc.ro/bulletin/pdf/65-2/articol_2.pdf).
  - It states Capelli's theorem in this norm form. Quote: "the degree of every irreducible factor of f∘g must be a multiple" (of deg f).
  - Its attribution: Capelli, Rend. Accad. Sci. Fis. Mat. Napoli (1897), for K ⊆ C; Rédei for separable f; the general form first
    in A. Schinzel, *Selected Topics on Polynomials* (1982). See also Schinzel, *Polynomials with Special Regard to Reducibility*
    (CUP, 2000).
- The rest of B1 is elementary once P | Φ_d(g) is known:
  - A zero t₀ of P over a field F of characteristic 0 makes g(t₀) a primitive d-th root of unity in F. So P has no zero over R
    (d ≥ 3), none over any F without ζ_d, and none over Q_p for p ∤ d with p ≢ 1 (mod d). Via Hensel, it also has no nonsingular
    F_p-point.
  - Birch rank ≤ 2 follows because the leading form is a product of at least two conjugate forms, so its singular locus has
    codimension ≤ 2.
- I found no source for the "linear components ⇒ P = H(λ(t)) univariate" lemma. It is elementary.

**The #1060 application: not found.**
- Yu's paper (GitHub `paper/main.tex`, identical by sha256 to the main.tex of Hexagon 2612.08060v2) uses polynomials of degree 2, 4 and 8
  only. Those degrees are consistent with φ(d) | deg P, but the paper never says why the polynomials must be nonlinear, positive or norm
  forms, or why Bateman–Horn is needed.
  - Its only related remark (quote): "mere infinitude of simultaneous prime values would leave the growth question open".
- cubres has two near-precursors, neither with a general theory:
  - `research_local-gcd-descent-2026-09-05.md` gives an integer Eisenstein-norm reformulation, T(p)² = N_{Q(ω)/Q}(p(p−ω)²/(p+1)).
  - `bh.tex` and `feedback_obstruction.tex` give an explicit two-cycle with nodes t²+1 and t²+t+1. These are norms from Q(i) and
    Q(ω), but the files do not say so and draw no structure from it.
- So B1 as a barrier for #1060 is new: a quadratic top node must be N(L − θ) from Q(√−3) or Q(i), and a construction therefore needs a
  one-variable Bunyakovsky or Landau statement. The algebra underneath is classical.

## B2: details and sources

**Known part: cubres Prop 1.**
- Source: `research/ksigma_verification_2026-09-05/cubefree_parametric_template_obstructions.md`, §1 ("No affine polynomial template").
- Its statement: when all the input-prime bases are distinct affine polynomials, positive for large parameter values, no normalized
  nontrivial polynomial identity specializes infinitely often to cubefree prime-base collisions. "The same assertion holds for affine
  forms in any finite number of parameters".
- Quote: "rules out an unconditional construction based only on Dirichlet primes in affine forms".
- It also says what it leaves open: it does not exclude "identities involving irreducible nonlinear prime values".

**Not found in any source:**
- every differing node strictly positive on R^r, hence of even degree ≥ 2, for general exponents;
- the use of a single witness point with distinct odd prime values;
- "at least two differing nodes are needed".

**Context:** for neighbouring σ and φ equations, linear prime forms are enough. This shows the B2 barrier is specific to k·σ(k).
- Schinzel (1961) derived Sierpiński's φ-multiplicity conjecture from Hypothesis H. Ford–Konyagin (arXiv 1910.08452, line 50) say both
  Sierpiński conjectures follow from Dickson's k-tuples conjecture, "the special case of Hypothesis H when each fi(n) is linear".
- Ford (arXiv 2002.12155) solves φ(n) = φ(n+k) and σ(n) = σ(n+k) through linear prime tuples.
- Weingartner (JIS 14) uses linear forms under Hypothesis H for σ(n) = σ(n+k).
- Fatehizadeh–Luca (arXiv 2609.04980) and Fatehizadeh (arXiv 2605.21524) build σ(n+1) = 2σ(n) families from linear forms under Schinzel's H.

## B3: details and sources

**Known part: the integer Φ_3 two-cycles.**
- W. H. Mills, "A system of quadratic Diophantine equations", Pacific J. Math. 3 (1953), 209–220, Theorem 3. The positive solutions of
  x | y²+y+1, y | x²+x+1 are consecutive terms of u_{j+2} = 5u_{j+1} − u_j − 1, starting 1, 1, 3, 13, 61, ….
- Applied to #1060 in cubres:
  - `research_local-gcd-descent-2026-09-05.md` §6 cites Mills ("For exponent two, Mills classified the positive integer solutions")
    and gives an exact prime Mills pair. Its §7 has "Proposition 2 (forced cubic predecessor)": the top prime is ≡ 1 (mod 3), and exactly
    one cube root of unity mod P is a prime base on the opposite side.
  - `research_cyclotomic-euler-gap-audit-2026-09-05.md` §4 states Mills's theorem, citing the primary PDF.
  - `cubefree_parametric_template_obstructions.md` §4 shows that factor-exhausting cyclotomic cycles do not close.
  - `research_erdos-1060-transition-digraph-literature-addendum-2026-09-05.md` §3 covers Mills Theorems 1–3.
- Modern integer versions:
  - Alekseyev–Khomovsky, arXiv 2610.00808 ("Congruence jumping in polynomial divisibility systems"), Example 7.1 covers Mills chains;
  - Alekseyev–Khomovsky, arXiv 2611.07625 ("Multivariable congruence jumping");
  - Lemmermeyer, arXiv 2601.15229 (Vieta jumping and small norms in quadratic fields).
  - All of these work over Z, not Q[t] or C[t].

**Not found in any source:**
- the classification of coprime g1 | Φ_3(g2), g2 | Φ_3(g1) in C[t], by Vieta descent and the units of C[t];
- the consequence that no odd polynomial collision family has all its differing nodes quadratic.

A web search for a function-field analogue of Mills found nothing (see Q-W12 below).

## Every source and query checked

ok = fetched or searched and read; empty = the search ran and returned nothing relevant (or nothing at all); failed = could not be read.
Every failure listed here was retried successfully by another route unless the row says otherwise.

### Yu's construction

| Source | Answer | Notes |
|---|---|---|
| github spiderduckpig/erdos-1060-conditional: README.md, paper/main.tex | ok | Admissible polynomials are irreducible, with positive leading coefficient and no fixed prime divisor. Degrees 2 (36 polynomials), 4 (20) and 8 (4). No discussion of barriers. |
| github spiderduckpig/erdos-1060-lean: README | ok | One Bateman–Horn instance. No discussion of barriers. |
| Hexagon 2612.08060v2: API record, abstract, author comments, main.tex | ok | main.tex has the same sha256 as GitHub's. No discussion of barriers. |
| Hexagon 2612.08060v1: abs, pdf, API | failed (404) | Only v2 is public. |

### cubres/erdos-1060-research

| Source | Answer | Notes |
|---|---|---|
| Repository tree; all 198 md, tex, py and txt files downloaded | ok | |
| Grep for parametric, template, polynomial, Bateman, Schinzel, Bunyakovsky, Landau, norm, Eisenstein, real root, imaginary quadratic, affine, Mills, Capelli | ok | Hits are listed under B1–B3. |
| `cubefree_parametric_template_obstructions.md` | ok | Prop 1 (affine), §4 (cyclotomic cycles) and the Verdict section. |
| `research_local-gcd-descent-2026-09-05.md` | ok | Mills; Prop 2, forced cubic predecessor; Eisenstein norm. |
| `research_cyclotomic-euler-gap-audit-2026-09-05.md` | ok | Mills; Drungilas–Dubickas; incidence core. |
| `research_erdos-1060-transition-digraph-literature-addendum-2026-09-05.md` | ok | Mills Theorems 1–3; Bibby–Vyncke–Zelinsky. |
| `source/chapters/bh.tex`, `feedback_obstruction.tex` | ok | The t²+1, t²+t+1 two-cycle. Bateman–Horn is used for a cost bound only. |
| `polynomial_block_relation_search.py` | ok | MILP search only; no barrier. |
| `claude-original_erdos1060-note.md`, `research_report-source.md` | ok | No polynomial-family barrier. |

### Other #1060 repositories and records

| Source | Answer | Notes |
|---|---|---|
| Javilop/erdos-1060-divisor-fibers: README, paper.tex, APPENDIX, TWO-LIFT-SIEVE | ok | Its "barrier" is about N_A in an upper-bound setting. Nothing relevant. |
| srfahd/erdos-1060: README, RESEARCH, SUBMISSION, proof.md | ok | Nothing relevant. |
| rolottr/erdos-1060-divisor-fibers-1e18: README | ok | Nothing relevant. |
| READMEs of backlands420, davidbp87-droid, gyulev2718-arch, cubres/erdos-research-index, vibemathing | ok | 0 hits. |
| Jandhyala, Hexagon 2612.07858v1 sources (msigma.tex, sec3–6.tex) | ok | No polynomial-family barrier. |
| Koch, Zenodo 10.5281/zenodo.25696903 (metadata, Koch-1060.pdf, Koch-1060_Proofs.pdf) | ok | Odd-target chain bound. It cites Yu's sixty polynomials and has no barrier discussion. |
| Earlier novelty check, `experiments/proof-ideas-2026-12-29/open/round2/1060/NOVELTY.md` | ok | Earlier tables for OEIS, Zenodo, arXiv and Hexagon. Nothing on B1–B3 beyond cubres. |

### Problem sites

| Source | Answer | Notes |
|---|---|---|
| erdosproblems.com/forum/thread/1060 (curl, browser User-Agent) | ok | 8 comments; no polynomial families. |
| erdosproblems.com proof-claims page for 1060 | ok | "No proof claims have been submitted yet." |
| erdosproblemaday.com/problem/1060, its 8 submissions, /report/1060 | ok | 0 relevant hits. |
| erdosproblems.ai/problems/1060, plus its discussion and comments API | ok / empty | "No claim settles this problem"; the discussion and comments are empty. |
| plasma-ai/erdos wiki, E1060/_index.md | ok | Nothing relevant. |

### GitHub repository search (unauthenticated API)

| Query | Answer | Notes |
|---|---|---|
| `erdos 1060` | ok, 11 hits | All known. |
| `erdos-1060` | ok, 11 hits | The same 11. |
| `erdos1060` | ok, 1 hit | Known. |
| `erdos problem 1060` | ok, 7 hits | Known. |
| `ksigma` | ok, 8 hits | Irrelevant. |
| `k sigma(k) erdos` | ok, 2 hits | Known. |
| `bateman horn erdos` | ok, 2 hits | Yu. |
| `polynomial collision sigma` | empty, 0 hits | |
| `sigma collision polynomial` | empty, 0 hits | |
| `kσ(k)` | ok, 46 hits | All 46 read. The search tokenizes the query into noise ("ks", "10-K"); none relevant. The narrower queries above cover it. |
| `Bateman-Horn` | ok, 27 hits | All read. Only Yu's two repositories are relevant. |
| `Bateman Horn` | ok, 27 hits | The same set. |
| `hypothesis H sigma` | ok, 16 hits | All read; none relevant (statistics and security). |
| `cyclotomic norm polynomial` | empty, 0 hits | |
| `erdos 1060 barrier` | empty, 0 hits | |

### Hexagon (arXiv-compatible API)

| Query | Answer | Notes |
|---|---|---|
| `"sum of divisors"` | ok, 10 hits | Yu, Jandhyala. |
| `1060` | ok, 11 hits | Yu. |
| `Bateman` | ok, 4 hits | Yu. |
| `cyclotomic` | ok, 242 hits | First 40 titles read; none relevant. Narrowed by the queries below. |
| `"k sigma"` | empty, 0 hits | |
| `multiplicity AND divisors` | ok, 33 hits | Yu only. |
| `Erdos AND 1060` | empty, 0 hits | |
| `"Capelli"` | ok, 1 hit | 2612.09919; irrelevant. |
| `"hypothesis H"` | ok, 30 hits | None relevant (2612.03768 is tangential). |
| `Bunyakovsky` | empty, 0 hits | |

### Zenodo records API (this round)

| Query | Answer | Notes |
|---|---|---|
| All 8 queries with size=100 | failed (HTTP 400) | Anonymous page size is capped at 25. Re-run with size=25, paged. |
| `"sum of divisors" AND (multiplicity OR "number of solutions" OR collision)` | ok, 5 hits | All read. Only Koch is relevant, and Koch has no barrier. |
| `"Erdos problem 1060" OR "Erdős problem 1060" OR "Erdos 1060" OR "Erdős 1060"` | ok, 1 hit | Koch. |
| `"k sigma(k)" OR "ksigma(k)" OR "n sigma(n)" OR "m sigma(m)"` | ok, 16 hits | All read. Koch only; the rest are irrelevant. |
| `cyclotomic AND composition AND "irreducible factors" AND norm` | empty, 0 hits | |
| `"Bateman-Horn" AND (divisor OR sigma OR multiplicity)` | ok, 15 hits | All read; none about σ-collision families. |
| `"Capelli" AND cyclotomic` | ok, 1 hit | 25703890 (Fermat-type irreducibility); irrelevant. |
| `"hypothesis H" AND (totient OR "sum of divisors")` | ok, 1 hit | 25373396 (p²q jump problem); irrelevant. |
| `"polynomial identity" AND "sum of divisors"` | empty, 0 hits | |
| Record pages 24646191, 24885065 (fetched without following redirects) | failed (302) | Re-fetched with redirects followed: ok. 24646191 is about divisor-sum fibre geometry (monodromy) and 24885065 about 4/p; neither is relevant. |
| Record 25758109 | ok | Non-clustering of n+σ(n) (#122); irrelevant. |

### OpenAlex (this round; relevance-ranked, loose keyword totals)

| Query | Answer | Notes |
|---|---|---|
| `Capelli lemma composition polynomials irreducible factors norm` | ok, 82 hits | Top 50 read. Bonciocat–Bonciocat–Bugeaud 2020 (multivariate compositions) and Schnyder 2017 are on Capelli-type irreducibility; nothing on cyclotomic norms in #1060. |
| `cyclotomic polynomial composition irreducible factors` | ok, 4,153 hits | Top 25 read. Harrington–Jones, "Monogenic cyclotomic compositions"; finite-field factorizations; nothing beyond Capelli. |
| `irreducibility of cyclotomic polynomial of a polynomial` | ok, 12,712 hits | Top 25 read. Classical irreducibility proofs and Filaseta; nothing new. |
| `m sigma(m) = n sigma(n)` | ok (loose) | Top 25 read. Only Jandhyala (already read) is relevant. |
| `sum of divisors polynomial identity prime values collisions` | ok, 1,902 hits | Top 25 read; none relevant. |
| `Schinzel hypothesis H Euler function equation solutions` | ok, 262 hits | Top 50 read. Ford 1999, Ford–Konyagin, Ford 2020, Ford–Luca–Pomerance 2010, Fatehizadeh–Luca. All use linear forms or are unconditional; none has a polynomial-family barrier. |
| `x divides y^2+y+1 and y divides x^2+x+1` | ok (loose) | Top 25 read; noise. |
| `polynomial Vieta jumping mutual divisibility polynomials` | ok, 14 hits | All read. Only Alekseyev–Khomovsky 2610.00808, which is over Z. |

### Literature read directly

| Source | Answer | Notes |
|---|---|---|
| Bonciocat et al., Bull. Math. Soc. Sci. Math. Roumanie 65 (2022), PDF | ok | The WebFetch returned binary (failed); the saved PDF converted with pdftotext was ok. Capelli's theorem, quoted above. |
| Cambridge page (WebFetch) | ok after redirect | The first request redirected. |
| Alekseyev–Khomovsky, arXiv 2610.00808 and 2611.07625 | ok | Integer congruence jumping and Mills chains; not over Q[t] or C[t]. |
| Lemmermeyer, arXiv 2601.15229 | ok | Integer Vieta jumping only. |
| Ford, arXiv math/9907204 | ok | "In 1961, Schinzel deduced this conjecture from his Hypothesis H". |
| Ford–Konyagin, arXiv 1910.08452 (pdf) | ok | Dickson's conjecture (the linear case of H) suffices. |
| Ford, arXiv 2002.12155 | ok | Linear prime tuples give σ(n) = σ(n+k). |
| Fatehizadeh–Luca, arXiv 2609.04980 (abstract) | ok | σ(n+1) = 2σ(n) family under Schinzel's H. |
| Fatehizadeh, arXiv 2605.21524 (pdf, lines 706–724) | ok | Linear polynomials. |
| Yamada, arXiv 1001.2511 | ok | Upper bounds only. |
| Weingartner, JIS vol. 14 | ok | Linear forms under H for σ(n) = σ(n+k). |
| Noppakaew–Pongsriiam, JIS 26 (2023) 23.9.1 | ok | Example 7 and Questions 26–34; no barrier. |
| Filaseta, Mathematika 65 (2019) | ok | Not relevant. |
| Drungilas–Dubickas, Colloq. Math. 96 (2003), 75–81 (IMPAN PDF) | ok | Multiplicative dependence of shifted quadratic numbers, via Dirichlet primes plus identities. Tangential; cited by cubres. |
| arXiv export API (export.arxiv.org) | failed (301 on http, 429 on https) | Used the arxiv.org/abs and /pdf pages instead. |

### Web searches (general)

| # | Query (abridged) | Answer | Notes |
|---|---|---|---|
| Q-W1 | irreducible factor of Φ_n(g) is a norm (Capelli) | ok | Capelli's theorem found. |
| Q-W2 | factorization of Φ_n(f(x)) | ok | Nothing for general f beyond Capelli. |
| Q-W3 | Schinzel, reducibility of Φ_n(g(x)) | ok | No specific theorem beyond Capelli. |
| Q-W4 | polynomial P \| Q²+Q+1, Vieta, Mills | ok | Alekseyev–Khomovsky (integer); nothing for polynomial rings. |
| Q-W5 | Schinzel's H with φ or σ | ok | Schinzel 1961, Ford, Ford–Konyagin. |
| Q-W6 | "σ(m)=σ(n)" parametric | ok | Weingartner. |
| Q-W7 | x²+y²+x+y+1 = kxy over polynomial rings | empty | |
| Q-W8 | irreducible factor of Φ_n(g) is a norm with no real zeros | empty | |
| Q-W9 | Schinzel's book, Capelli | ok | Background only. |
| Q-W10 | "reducibility Φn(f(x))" | ok | Capelli criterion only. |
| Q-W11 | Erdős 1060 polynomial barrier Bateman–Horn | empty | |
| Q-W12 | polynomial solutions f \| g²+g+1, g \| f²+f+1 in C[t] or Q[t]; function-field Mills | empty | Only Mason–Stothers and unrelated function-field papers. |
| Q-W13 | Birch rank of norm forms | ok | Background only (Birch's theorem, Birch–Swinnerton-Dyer norm-form surfaces); no #1060 link. |
| Q-W14 | polynomial identities for amicable pairs or σ(m)=σ(n); Borho rules with prime values | ok | Borho–Hoffmann formalization (arXiv 2601.07444) and generalized amicable pairs; no barrier. |
| Q-W15 | "kσ(k)" / "mσ(m)=nσ(n)" multiplicity Bateman–Horn 2026 | ok | Fatehizadeh–Luca, Fatehizadeh, MathWorld; nothing new on #1060. |
| Q-W16 | Sierpiński conjecture, Schinzel 1961, linear polynomials | ok | Ford, Ford–Konyagin; linear forms suffice for φ. |
| Q-W17 | Schinzel, cyclotomic values Φ_n(g(x)) as norms | empty | Nothing for the specific claim. |

## Bottom line

- B1's algebra is Capelli's theorem plus elementary local arguments. Its use as a #1060 barrier is not in the record: the quadratic
  top node must be an Eisenstein or Gaussian norm, which forces a one-variable Bunyakovsky or Landau input.
- B2 extends cubres Prop 1, which covers affine forms in the cubefree case. Positivity of every node on R^r, general exponents and
  "at least two differing nodes" were not found.
- B3 is the polynomial-ring version of Mills 1953, Theorem 3, which cubres already uses over Z for #1060. The C[t] classification and
  the degree-≥ 4 conclusion were not found.
