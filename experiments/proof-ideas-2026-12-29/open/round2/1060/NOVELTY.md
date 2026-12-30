# Erdős #1060: are claims C1–C5 already public? (checked 2026-12-29/30)

Summary: C1 = known, C2 = partly known, C3 = known, C4 = partly known, C5 = partly known.

Raw downloads used for this check are in `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\open-ref\raw1060\`.

---

## C1 (top-prime / cyclotomic-link lemma and its corollaries): **known**

The main statement is public, and so is a Lean proof of it.
- **Jandhyala, Lean file `LeanProofs/GuyB11/TopPrime.lean`, theorem `lemmaT`**, in the repo jvvk/mathematics, tag `n-times-sigma-v1`, folder `n-times-sigma/lean/`. It is archived on Zenodo as 10.5281/zenodo.25631427 (25 Dec 2026) and goes with Hexagon preprint 2612.07858v1. Statement: in a solution, let P ≥ 5 be the largest prime of xy with v_P(y) < v_P(x). Quote: "Then some `q^e ∥ y` has `q < P`, `e ≥ 2`, `P ∣ σ(q^e)`" (it also gives P < 2q^e). This is C1 with g ≥ 2.
- **Jandhyala, Hexagon 2612.07858v1, §2–3.** A "core" is a pair where no prime divides x and y to the same positive exponent. That is exactly C1's hypothesis. The paper builds a divisibility graph in which every prime has an incoming edge q→p with p | σ(q^e). Quote: "A linear edge strictly decreases the prime for primes above 3." So the top prime must receive a nonlinear edge (label q²+q+1, q²+1 or F_e with e ≥ 4), which is the d ≥ 3 part.
- **cubres research note** (github cubres/erdos-1060-research, `research/report-source.md`; dated 5 Sep 2026, archived 7 Oct 2026), "Theorem 10 Predecessor graph bound". Quote: "let $P$ be their largest differing base prime". The note says the exponent change at P "must be balanced by P | σ(q^e) for a smaller differing base prime q". It then derives a degeneracy/independent-set bound on f for R-free inputs, which is a branching bound. In Proposition 12 it also notes that q(q+1) with q < P is divisible by P only for (q,P) = (2,3).
- **Corollaries:**
  - Squarefree injectivity: Noppakaew–Pongsriiam, JIS 26 (2023), Thm 12. Also Kominers, Lemma 3.1 and Thm 1.1 (largest-prime argument).
  - Distinct powerful parts within one fibre: Gyulev's argument posted by marinov on the erdosproblems.com forum (6 Sep 2026); Kominers Thm 1.2 (the colouring by powerful part); cubres "Lemma 2 Powerful part injection"; EPAD working report, Prop. 2.2.
  - Branching bound: cubres Theorem 10. Also cubres `erdos1060_branching_cycles.tex` ("Branching-certificate bound", and the "Smaller-base supply" lemma: "The linear sum p+1 is smaller than q").
  - Davis, SIEVE.md / SIEVE-REVIEW.md (1337isnot1337/solved-conjectures at fcb8f0a), uses the "largest differing base" argument.
- **Not found word for word:** the Φ_d(q), d ≥ 3, d | g+1 wording. It is an immediate restatement of "e ≥ 2 and P ∤ q+1".

## C2 (polynomial-family barrier): **partly known**

- **cubres, `research/ksigma_verification_2026-09-05/cubefree_parametric_template_obstructions.md`, Proposition 1 "No affine polynomial template".** For cubefree collisions (exponents ≤ 2), no polynomial identity built from distinct affine forms, in any number of parameters, can specialize to infinitely many prime-base collisions. The proof uses irreducibility of Φ_3(L). Quote: "rules out an unconditional construction based only on Dirichlet primes in affine forms". It is in the public repo but not cited in the report-source.md summary.
- **Not found:**
  - the statement for general exponents;
  - the conclusion that the top differing g_i divides Φ_d(g_j) in Q[t] with d ≥ 3, hence degree ≥ 2 and no real zero;
  - the odd case (every differing g_i of degree ≥ 2);
  - any statement that Dirichlet, Green–Tao–Ziegler or Maynard–Tao cannot by themselves make a construction like Brian Yu's unconditional.
- **Brian Yu:** his README, main.tex, Lean README and Hexagon 2612.08060v2 have no barrier discussion and do not say why nonlinear prime values are needed. His 60 polynomials have degrees 2 (36 of them), 4 (20) and 8 (4), which agrees with C2. He uses no Mersenne primes and gives no explicit large fibres; he only cites Mąkowski via Kominers Remark 4.2.
- **cubres bh.tex** applies Bateman–Horn to t²+1 and t²+t+1, but only to bound a graph cost, not as a barrier.

## C3 (Mersenne star): **known** (only the specific 318911-bit instance was not found)

- **Kominers, "On the number of solutions of kσ(k)=n"** (scottkom.com, July 2026), Remark 4.2, which credits Mąkowski via Guy B11. It gives the exact construction v_i = 2^{p_i−1}∏_{j≠i}M_j with h(v_i) = 2^{P−1}∏M_j. It says that with the 52 known Mersenne primes "there is therefore an n with f(n) ≥ 52". Quote: "The infinitude of Mersenne primes would imply that f is unbounded."
- **cubres report-source.md**, around line 118: the same construction, with "at least 52 preimages". It also notes that Guy B11 and Noppakaew–Pongsriiam Q27 print the formula without the factor 2^{p_i−1}.
- **OEIS A212490:** examples 336 = 6·28·2, 333312 = 6·28·496·2·2, and so on. Suteu's conjecture (Nov 2020) is a(n) ≤ 2^{n−1}·∏P_k, which is n_U for the first n Mersenne primes.
- **Open Math Agents** (github lefttosolve2/open-math-agents, `reductions/oeis-a212490.R1.lean`, committed 2026-12-06): Lean lemma `solCount_prod_even_perfect`. For any n distinct Mersenne exponents, m = 2^{n−1}∏2^{q_i−1}(2^{q_i}−1) has exactly n solutions. That is f(n_U) = |U| with equality.
- **OEIS A337875 / A337876:** the Mersenne pairs, and infinitely many primitive pairs if there are infinitely many Mersenne primes. The gadget 315·σ(315) = 351·σ(351) = 196560 is A337875's "smallest example with k and q both odd".
- **Not found:** the explicit 318911-bit n with f ≥ 51 built from the 26 Mersenne primes with 3 ≤ p ≤ 44497 plus the 315/351 gadget. Its multiplicity (51) is below Kominers's stated f ≥ 52, but its n is far smaller: Kominers's n would have about 4.5·10^8 bits.

## C4 (records): **partly known**

- **a(9):** OEIS A212490, Daniel Suteu, Nov 01 2020. Quote: "a(9) <= 1826980530660612389572800675840." This is exactly C4's n. Suteu built it from generalized smooth numbers (per the A212490 edit history). So f = 9 at that n and a(9) ≤ 1.827e30 are known. I found no better or exact public value of a(9).
- **f(n) = 11 at n = 502195626431459092275897275742487094231040 (≈ 5.02e41): not found.** The OEIS search for the number returned nothing, and so did a web search for the exact digits.
- **a(10) and a(11):** no explicit number is printed anywhere. The best public values follow from the Mersenne-product bound:
  - a(10) ≤ 2^9·∏_{k≤10}P_k ≈ 1.61e148;
  - a(11) ≤ 2^10·∏_{k≤11}P_k ≈ 4.25e212.
  
  Suteu wrote in the A212490 edit discussion (2020-11-01) that "The conjecture holds at least up to n = 11". The OMA Lean lemma above proves these counts. So C4's a(11) ≤ 5.03e41 would improve the public bound by about 171 orders of magnitude.
- **Other known record values, for context:**
  - a(6) = 7089671638182002688000 and a(7) = 106345074572730040320 (backlands420 census to 1e22; Kominers).
  - a(8) ≤ 177556248389044339284600895827534151680 ≈ 1.78e38 (Kominers, forum, 7 Sep 2026).

## C5 (odd case): **partly known**

- **"Odd solutions are odd squares" is known:**
  - erdosproblems.com forum, Osman, 1 Oct 2026: "If n is odd, every solution of kσ(k)=n is an odd square".
  - EPAD working report (29 Jul 2026), Lemma 3.1.
  - cubres report-source.md and parity_route_audit.md: "h(k) is odd ⟺ k is an odd square".
  - rolottr README.
- **Restricted-class results that are already public:**
  - Osman proves, by hand and for all primes, that k ↦ kσ(k) is injective on squares of squarefree integers (all exponents equal to 2). So an exponent-2-only class with q ≤ 65521 is already covered without any bound on q.
  - He also proves the {0,2,4} case when only one prime has exponent 4.
  - Quote (computer part): "With computer certificates it also holds in the {0,2,4} case". This is for all primes ≤ 10^6.
  - cubres also has injectivity on squares of squarefree inputs (f_2(N) ≤ 1 for odd N). It shows that a coprime odd-square collision would give an odd multiperfect number with ω(xy) ≥ 2697.
- **Computations:** f(n) ≤ 1 for all odd n ≤ 1e32 (rolottr; EPAD confirmed by rerun); ≤ 1e24 in the EPAD report; squares m² with m ≤ 1e8 scanned by Osman.
- **Not found:** C5's exact computer-certified class ("q ≤ 65521 for exponent 2, etc."). Compare it line by line with Osman's {0,2,4} / primes ≤ 10^6 certificate. The pure exponent-2 part and possibly the exponent-4 part may already be covered.

---

## Sources and queries checked

### OEIS
| Source / query | Result |
|---|---|
| A327153 (plain text) | ok. No records for f = 9–11, no Mersenne construction. |
| A212490 (plain text) | ok. a(9) ≤ 1826980530660612389572800675840 (Suteu); products of perfect numbers; Suteu's conjecture a(n) ≤ 2^{n−1}∏P_k. Nothing for a(10) or a(11). |
| A212490 edit history | ok. Suteu: conjecture "holds at least up to n = 11"; how the a(6), a(7), a(9) bounds were built. |
| A212490 Corneth PARI program (a212490.txt) | ok. Program only, no values. |
| A337873, A337874, A337875, A337876 | ok. Mersenne pairs; 315/351 pair; Mersenne primes ⇒ infinitely many primitive pairs. |
| A338520, A348033, A064987, A327165, A212489, A212327, A212373, A324539 | ok. Nothing relevant. |
| Search for 502195626431459092275897275742487094231040 | empty |
| Search for 1826980530660612389572800675840, 106345074572730040320, 7089671638182002688000 | ok. A212490 only. |
| Keyword searches "sigma(x)*x", "x*sigma(x)", "k*sigma(k)", "n*sigma(n) solutions"; "references A064987 / A212490 / A327153" | ok. Only the sequences listed above are relevant. |

### Brian Yu
| Source | Result |
|---|---|
| spiderduckpig/erdos-1060-conditional README.md and paper/main.tex | ok. No barrier discussion, no Mersenne use, no explicit fibres. |
| spiderduckpig/erdos-1060-lean README.md | ok. Same. |
| Hexagon 2612.08060v2 abstract page | ok. Same. |

### Other GitHub repositories (all READMEs read)
| Repository | Result |
|---|---|
| srfahd/erdos-1060 (README, proof.md, RESEARCH.md, SUBMISSION.md) | ok. Chains and matching only. |
| cubres/erdos-1060-research (README, report-source.md, bh.tex, plus a grep of all 100 md/tex files) | ok. Sources for C1, C2 (affine, cubefree case), C3 and C5. |
| cubres/erdos-research-index | ok |
| Javilop/erdos-1060-divisor-fibers (README, paper.tex) | ok. Nothing on C1–C5 beyond the chain lemma. |
| rolottr/erdos-1060-divisor-fibers-1e18 | ok. Odd ⇒ odd square; odd uniqueness to 1e32. |
| backlands420/erdos-1060-least-six-solutions | ok. a(6), a(7) exact; squarefree argument. |
| davidbp87-droid/erdos-1060-fiber-histogram-1e15 | ok |
| gyulev2718-arch/erdos1060 (README and powerful_divisor_fibers_paper.pdf) | ok. Powerful-part bound. |
| vibemathing/problem-um-ep-1060-… | ok. Harness scaffolding only, no mathematics. |
| jvvk/mathematics @ n-times-sigma-v1 (README; TopPrime.lean) | ok. lemmaT is C1. |
| 1337isnot1337/solved-conjectures, research/erdos-1060-divisor-sum @ fcb8f0a (README, CAPACITY, SIEVE, SIEVE-REVIEW, SOURCES, QUADRATIC) | ok. Largest-differing-base argument. |
| lefttosolve2/open-math-agents (Erdos1060 reductions and proofs; statements oeis-a212490(-c2); reductions/oeis-a212490.R1.lean) | ok. Exact count for Mersenne products, proved in Lean. |
| lefttosolve.com/p/oeis-a212490 | ok. Open; 0 of 2 steps proved. |
| google-deepmind formal-conjectures ErdosProblems/1060.lean | ok. Statements only. |

### GitHub repository searches (unauthenticated API)
| Query | Total hits | Notes |
|---|---|---|
| "erdos 1060" | 11 | all listed above |
| "erdos-1060" | 11 | same 11 |
| "erdos1060" | 1 | |
| "erdos problem 1060" | 7 | |
| "1060 erdos" | 11 | same 11 |
| "ksigma" | 8 | none relevant |
| "k sigma(k)" | 13 | none new |
| "ksigmak" | 0 | |
| "n sigma(n)" | 14 | none relevant |
| "sigma collision" | 8 | none relevant |
| "divisor fibers" | 2 | already listed |
| "msigma" | 53 | none relevant |
| "n-times-sigma" | 1 | not relevant |
| "Moser sigma" | 0 | |
| "primitive solutions sigma" | 0 | |
| "guy B11" | 0 | |
| "kσ(k)" | 1 | Yu |
| "open math agents" | 179 | lefttosolve2/open-math-agents found |
| "Makowski" | 60 | none relevant |
| "mersenne sigma lean" | 0 | |

GitHub code search: not run, because it needs authentication.

### Problem sites
| Source | Result |
|---|---|
| erdosproblems.com/1060 | ok |
| erdosproblems.com/forum/thread/1060 (8 comments) | ok. Osman (odd case), Gyulev, Kominers (a(6), a(7), a(8) ≤ 1.78e38), marinov, StijnC. |
| erdosproblems.com/forum/thread/1060/proof-claims | ok. "No proof claims have been submitted yet." |
| /forum/discuss/1060 and /history/1060 | ok |
| erdosproblemaday.com/problem/1060 | ok |
| erdosproblemaday.com/report/1060 (working report, 29 Jul 2026) | ok |
| EPAD submissions 28hjhr (AfwAllah), w74c6e (Lopez), zwbygp (backlands420), 8jxqh0 (Balsa), 4ryc43 and vfqbf6 (Martini/rolottr), 9b8rfz (Ameztoy: classification of solutions of h(k) = nq(q+1) for q > n²+2n, with a Mersenne exception), b8yjf8 (thealex9817) | all ok. None covers C2 or C4's f = 11. |
| erdosproblems.ai/problems/1060 and its wiki page | ok |
| erdosproblems.ai API /api/v1/problems/1060/{discussion, comments} | ok, empty (no claims, no comments) |
| primereboot.pages.dev/erdos/problem/1060 | ok. Nothing. |

### Papers and preprints
| Source | Result |
|---|---|
| Kominers PDF (scottkom.com/assets/articles/Kominers_ksigmak.pdf) | ok. Sources for C1 and C3. |
| Jandhyala, Hexagon 2612.07858v1 abstract and all sources (msigma.tex, sec3–6.tex) | ok. Source for C1. |
| Zenodo 10.5281/zenodo.25631427 (Jandhyala) | ok |
| Koch, Zenodo 10.5281/zenodo.25696903 (metadata, Koch-1060.pdf, Koch-1060_Proofs.pdf) | ok on the second try. The first try with a browser user-agent got Zenodo's 403 "unusual traffic" page; the retry with a plain client user-agent worked. Odd-target chain bound 0.1528; nothing on C1–C5. |

### Zenodo API searches
| Query | Hits | Notes |
|---|---|---|
| `"sum of divisors" AND ("number of solutions" OR multiplicity OR fibre OR fiber)` | 4 | only Koch relevant |
| `"n sigma(n)" OR "k sigma(k)" OR "ksigma(k)" OR "nsigma(n)"` | 18 | only Koch and Jandhyala relevant |
| `Mersenne AND sigma AND collision` | 0 | |
| `cyclotomic AND "sum of divisors" AND equal` | 0 | |
| `"Erdos problem 1060" OR "Erdős problem 1060" OR "Erdos 1060" OR "Erdős 1060"` | 1 | Koch |
| `kσ(k) OR nσ(n) OR mσ(m)` | 1.8M | failed: the tokenizer matched noise |
| `Mersenne AND "sum of divisors"` | 8 | only Jandhyala relevant |
| `Mersenne AND "perfect numbers" AND solutions AND sigma` | 2 | not relevant |
| `"sum of divisors" AND cyclotomic` | 2 | not relevant |
| `Moser AND "primitive solutions"` | 1 | Jandhyala |
| `"sigma(k)" AND Erdos` | 3 | Erdős #410, not relevant |
| `Bateman-Horn AND "sum of divisors"` | 0 | |
| `Koch AND "divisibility chains"` | 1 | |
| `"divisor fibers" OR "divisor fibres"` | 4 | not relevant |

### arXiv API searches (no relevant hits)
| Query | Hits | Notes |
|---|---|---|
| `abs:"sum of divisors" AND (abs:"number of solutions" OR multiplicity OR fibre OR fiber)` | 23 | none relevant |
| `abs:"n sigma(n)" OR "k sigma(k)" OR "m sigma(m)"` | 19 | physics noise |
| `abs:Mersenne AND abs:sigma AND abs:collision` | 0 | |
| `abs:cyclotomic AND abs:"sum of divisors" AND abs:equal` | 0 | |
| `abs:"sum of divisors" AND Erdos AND solutions` | 1 | φ/σ common values, not relevant |
| `abs:"sum-of-divisors" AND (multiplicity OR preimages OR "number of solutions")` | 24 | Akande 2401.04073 only, not relevant |
| `abs:Mersenne AND abs:"sum of divisors" AND abs:solutions` | 1 | not relevant |
| `abs:"Bateman-Horn" AND abs:divisors` | 2 | not relevant |
| `abs:"1060" AND abs:Erdos` | 0 | |
| `abs:Moser AND abs:"primitive solutions"` | 1 | Erdős–Moser equation, not relevant |
| `abs:"sigma(n)" AND "sigma(m)" AND Guy` | 0 | |

### Hexagon site searches
| Query | Result |
|---|---|
| "kσ(k)" | Yu only |
| "sum of divisors", "Erdős problem 1060" | Yu only relevant |
| "sigma", "1060", "Mersenne" | noise |
| "mσ(m)", "nσ(n)", "Moser primitive", "multiplicity sum of divisors", "Bateman-Horn sigma" | empty; the site search is weak |

Jandhyala was found through Yu's citations instead.

### Web searches
| Query | Result |
|---|---|
| "502195626431459092275897275742487094231040" | empty |
| kσ(k) with a(10) / a(11) / "f(n) = 11" | empty (only Formal Conjectures and OEIS) |
| 1060 with linear forms / Dirichlet / barrier / cyclotomic | empty |
