# Erdős #1056: novelty check of C1, C2 and C3 (searched 2026-12-29/30)

Verdicts: **C1 = known**, **C2 = partly known**, **C3 = known**.

The decisive source was not on the triage list: **github.com/Puniru01/erdos-1056-notes**
("Puniru", Version 1, made public 2026-12-12T12:11Z, two commits, both on 2026-12-12). It has a
LaTeX results note (`Note.tex` + `sections/*.tex`), a research note (`ResearchNote.tex`) and 102
Chinese/English proof-source files under `companion-source/`. Its notation: h = (p−1)/2,
F_j = j! mod p, W_b = (2b−1)!!, E_b = W_b − 2^b, U_b = W_b² + 4^b. It counts indices
0 ≤ n < p, so its "0, 1, …" lists hold one more element than the 1 ≤ n ≤ p−1 convention.

---

## C1: double-factorial family (2d−1)!! − 2^d, d ≡ 6 (mod 12), and the pentad / (−1)-triple dichotomy

**Verdict: known.** Everything in C1 is in Puniru's notes, apart from the d = 6, p = 10331
instance (they give other members of the same family) and the restatement through Mordell. The
Mordell link (pentad branch ⇔ h(−p) ≡ 3 mod 4) is classical and is spelled out in Hinojosa's
paper (below).

- **Source:** `companion-source/multiplication/LOG_PRIME_SUPPORT.md`, §5, titled
  "一个无需大小估计的符号分支" ("a sign branch requiring no size estimate"). Dated 2026-12-12.
  The SOURCE_INDEX lists it as "Selected result with proof in the results note."
  Raw URL: https://raw.githubusercontent.com/Puniru01/erdos-1056-notes/HEAD/companion-source/multiplication/LOG_PRIME_SUPPORT.md
  - What §5 says: if b ≡ 2 (mod 4), then E_b ≡ −1 (mod 4), so E_b has a prime factor
    p ≡ 3 (mod 4). Every prime factor is > 2b. Then the key line:
    quote: "例如取 b≡6 mod12，那么 p≥2b+7 且 h−b>1" ("e.g. take b ≡ 6 mod 12; then p ≥ 2b+7 and h−b > 1").
  - It goes on: h is odd, F_h = ±1 and F_{h−b} = F_h = F_{h+b}. So on the same p, at least one of
    these holds, both lists strictly increasing:
    - F_h = 1: {0, 1, h−b, h, h+b, p−2} all have value 1, which is a pentad in the 1..p−1
      convention;
    - F_h = −1: {h−b, h, h+b, p−1} all have value −1.
  - It notes that p is unbounded, but that it has not proved the + sign occurs infinitely often.
    That is exactly C1's unconditional dichotomy.
  - §7 checks the case "b≡6 mod12, p≡3 mod4" numerically: five six-point examples and three
    four-point examples. Two of them: 0!≡1!≡4077!≡4263!≡4449!≡8525!≡1 (mod 8527), and
    167!≡281!≡395!≡562!≡−1 (mod 563).
- **The same mechanism appears elsewhere in that repo:**
  - `sections/prime_support.tex`, Theorem `thm:center-collisions`(1) and eq.
    `center-identities` give F_{h+b} = F_h·W_b/2^b and F_{h−b} = (−1)^b F_h·2^b/W_b. For even b
    and p | E_b the three indices h−b < h < h+b have equal factorials, and this happens for
    ≫ X distinct primes.
  - `companion-source/PRESCRIBED_J.md`, Theorem H.
  - `sections/research_body.tex` (around line 1067) proposes the next step: one prime dividing
    E_b for arbitrarily many even b.
- **Earlier partial source (forward implication only):** J. Hinojosa,
  github.com/jeffhino/erdos-1056-pentads, `paper/pentad-criterion.tex`, Remark `rem:freevalue`
  (July 2026). For even t, "(2t−1)!! ≡ 2^t (mod p) ⟹ (m−t)! ≡ m! ≡ (m+t)! (mod p)".
  Quote: "This costs no congruence on $p$ and no class number". It finds 142 such (p, t) with
  p < 20000, but has no d ≡ 6 (mod 12) family, no p ≡ 3 (mod 4) prime factor, no infinitude and
  no dichotomy.
- **Converse direction only:** Yi Yu's Zenodo 24714399, 24730143 and 24730214 (2026-12-01).
  From a symmetric tetrad they deduce p | A_d² − 4^d with A_d = (2d−1)!!. They do not state that
  p | A_d − 2^d forces equal factorials.

## C2: rank-one barrier (one relation r ≡ 1, plus Wilson, the half-way formula and the sign of m!, gives at most 5 positions; at most 4 if h(−p) ≡ 1 mod 4)

**Verdict: partly known.** Nobody states this barrier as a theorem: arbitrary common value, one
arbitrary extra multiplicative relation, ceiling 5, or 4 when h(−p) ≡ 1. What is already public:

- **Hinojosa's limitative theorem.** `pentad-criterion.tex`: Prop. `prop:rigidity`, Thm
  `thm:exhaustion`, Thm `thm:limitative`. It covers template positions a, p−j and m±t, but only
  at the pinned value 1 and only with seed-type divisibilities p | q! ∓ 1. Clause (i): one
  divisibility gives the tetrad. Clause (ii): a fifth point at value 1 needs the centre, i.e.
  h(−p) ≡ 3 (mod 4).
  - The paper itself restricts the scope. Quote: "says nothing about free-value configurations"
    (Remark `rem:freevalue`).
  - So C2's extension to every common value and to an arbitrary single relation was not found.
- **Puniru's sharp examples.** LOG_PRIME_SUPPORT §5 (quoted under C1) shows that one relation,
  p | E_b, yields exactly 5 points at value 1 or 4 points at value −1. That is consistent with
  the 5/4 bound and shows it is attained.
  - Puniru's research note says more needs one prime to divide several E_b. Quote: "No theorem
    in this collection yet forces the required common prime".
  - The bound itself is not stated or proved there.
- **A different barrier in Puniru's results note.** `sections/short_relations.tex`, Thm
  `thm:separator`. The relation module is built from short products of length ≤ 2, Wilson and
  endpoint relations. In it, every e_n − e_m with (m, n) ∈ I_p × J_p has full order p−1, so no
  coincidence between the two windows is forced. That is not C2's "≤ 5 positions" statement.

## C3: a ≡ 3 (mod 6), p | ((2a−1)!!)² + 4^a ⇒ p ≡ 1 (mod 4), (m−a)! ≡ (m+a)! ≡ δ = ±1; infinitely many p ≡ 1 (mod 4) with K(p) ≥ 3

**Verdict: known.** The bookkeeping C3 adds is a ≡ 3 (mod 6), giving p ≥ 2a+5 for every prime
factor, where Puniru takes large primes. The rest is in Puniru:

- **Same-value pair for odd b:** LOG_PRIME_SUPPORT.md §4, item 2, headed "U_b 取奇数 b" (U_b with
  odd b). Quote: "由 (7)，F_{h−b}=F_{h+b}∈{1,−1}" ("by (7), F_{h−b} = F_{h+b} ∈ {1, −1}").
  - It continues: with sign +, the pair plus 0, 1, p−2 gives five residues 1. With sign −, the
    pair plus p−1 gives three residues −1.
  - Every prime factor of U_b is ≡ 1 (mod 4) and > 2b (§3 of the same file; also PRESCRIBED_J §2).
  - §4 matches ≫ X such b with distinct primes p > λX log X, in any fixed residue class of b.
- **The general formula:** `companion-source/PRESCRIBED_J.md` §3 states it for all b:
  "F_{h+b}∈{1,−1}, F_{h−b}=−(−1)^b F_{h+b}". For odd b this is C3's equality.
- **"Infinitely many p ≡ 1 (mod 4) with K(p) ≥ 3" is already proved:**
  - `sections/prime_support.tex`, Corollary `cor:four-ones`. Quote: "For infinitely many primes
    $p$, there is a $j\in J_p$". The indices 0, 1, j, p−2 all have value 1, so the class of 1 is
    {1, j, p−2} in the 1..p−1 convention. The primes come from U_b with even b, so p ≡ 1 (mod 4).
  - PRESCRIBED_J.md, Theorem G, says the same.

---

## Everything checked, with its answer

### Step 1: the pentad repository (github.com/jeffhino/erdos-1056-pentads)
| source | answer |
|---|---|
| API tree (HEAD) | ok: README, LICENSE, lean/ (6 files), paper/ (2 tex + 2 pdf), verification/verify_pentad.py |
| README.md | ok: pentad criterion, shape theorem, limitative theorem at value 1; no double-factorial family |
| paper/pentad-criterion.tex (read in full; the PDF is built from it) | ok: Remark rem:freevalue has the forward (2t−1)!! ≡ 2^t implication; Prop rigidity lists p ∣ ((2t−1)!!)² ∓ 4^t only as a finiteness condition at value 1; no unconditional infinite family with (p−1)/2 in a class of size ≥ 4; no C1 dichotomy; limitative theorem only at value 1 |
| paper/moment-bridge.tex (read in full) | ok: moment / Poisson reformulation; nothing on C1–C3 |
| lean/Erdos1056/{CentralSign, Flagship, Pentad, Tetrad, WilsonPairing}.lean | ok (statements scanned): tetrad, central sign, pentad criterion, p = 5039 |
| verification/verify_pentad.py | ok (scanned) |
| commit history (8 commits, last 2026-07-25); author's other repos | ok: nothing later or related |

### Step 2: the other listed sources
| source | answer |
|---|---|
| github octavioalberto/tetrads: README, tetrads.tex | ok: tetrad via q ≡ 1 (mod 6), p ∣ q!−1; no centre, no double factorial |
| github jrusakie/erdos-1056: README, 1056.tex | ok: average bounds on K_p via resultants; not relevant |
| github rolottr/erdos-1056-unit-intervals: README, Lean theorem list | ok: Lean witnesses up to k = 13, Wilson reflection, k = 3 infinitude; not relevant |
| Zenodo 25724030 (Abelli), metadata + PDF | ok: adjacent-block resultants; not relevant. The API gave 403 with a browser user agent and worked with `Accept: application/json` |
| Zenodo 24714399, 24730143, 24730214 (Yi Yu), metadata + tex | ok: symmetric three-interval partitions; use only p ∣ A_d² − 4^d deduced from a tetrad (converse direction) |
| erdosproblems.com/1056 | ok: statement only, "Proof claims (0)" |
| erdosproblems.com/forum/thread/1056 | ok: 9 comments (A060427 witness, tetrads, Hardy–Subbarao, Noll–Simmons reduction); nothing on C1–C3 |
| erdosproblems.com/forum/thread/1056/proof-claims | ok: "No proof claims have been submitted yet." |
| erdosproblemaday.com/problem/1056 | ok: two submissions (Martini 2026-12-20 PARTIAL; Rusakiewicz 2026-12-23) |
| erdosproblemaday.com/submission/zyruxb (Martini) | ok: Lean witnesses only |
| erdosproblems.ai/problems/1056 (HTML shell) | ok, but its claims and discussion load dynamically |
| erdosproblems.ai /api/v1/problems/1056/discussion | ok: 0 comments, 0 user claims, 4 repository claims (Erdős 1981, Makowski 1983, Andersen 2007, Agustín-Aquino & Hernández Santiago 2026) |
| erdosproblems.ai /api/v1/problems/1056/claims | failed (GET returns "Method Not Allowed"); covered by the discussion endpoint |
| erdosproblems.ai /api/v1/problems/1056/comments | ok: empty |
| plasma-ai/erdos wiki: E1056/_index.md, research/…/factorial_residues.md | ok: nothing on C1–C3 |
| arXiv 2011.07582 (abstract) | ok: Poisson heuristic; not relevant |
| arXiv 2204.01153 (abstract) | ok: lower bound on distinct residues; not relevant |
| Hardy–Subbarao, Amer. Math. Monthly 109 (2002) 554–559 | failed: full text is paywalled (JSTOR). Bibliographic record only, via web search. Subject is Pillai primes; the forum cites it only for the tetrad-style progression trick |

### Further sources found through references and searches
| source | answer |
|---|---|
| **github Puniru01/erdos-1056-notes**: all 124 .md/.tex files fetched by raw URL and grepped; read LOG_PRIME_SUPPORT.md §§3–7, PRESCRIBED_J.md (whole), THREAD_REPORTS.md, CHAIN_HEIGHT.md §1, sections/prime_support.tex (§ on assignments), sections/research_body.tex (around line 1067), sections/short_relations.tex (theorem), README, SOURCE_INDEX | **ok: settles C1 and C3; partial evidence for C2** (see above) |
| github convarianceco-create/erdos-1056-shifted-factorials README + Hexagon 2612.01395v1 PDF (§5) | ok: counts tetrad primes via n!−1; not relevant |
| github lluiseriksson/erdos-1056-factorial-congruences (README, paper/main.tex, certificates C04/C06/C07/C11/C16) | ok: midpoint parity, mirror duality; no double-factorial family |
| github lluiseriksson/erdos-1056-factorial-block-products (README, paper/main.tex, certificates C03–C06/C12) | ok: Mordell midpoint law checked numerically; gap-2 collisions; not C1–C3 |
| github Paulee314/erdos1056 README | ok: a(15), a(16) computations |
| github davidbp87-droid/erdos-1056-K-census-1e6 README/results | ok: K(p) census up to 10^6; computational |
| github vibemathing/problem-um-ep-1056-… and …-guy-a15-… (research records) | ok: empty templates |
| github RasmusRahbekOestergaard-New/ErdosMath: Problem1056/ tree + PR #85 | ok: k = 15 witness in Lean; computational |
| Zenodo 24762577 (Yi Yu survey, Part V), tex | ok: reprints the three 1056 notes |
| Zenodo 25686013 (ErdosFinite), PDF | ok: its factorial chapter is about #1073; not relevant |
| Zenodo 21906901, 8275371 (metadata) | ok: not relevant |
| arXiv 1302.3676 (PDF) | ok: Wilson's theorem for (p−1)!!; not relevant |
| arXiv math/0109058 (PDF) | ok: not relevant |
| arXiv 1310.2691 (PDF), 1603.02473, 1505.01198 (abstracts) | ok: not relevant |
| unsolvedmath.com/problems/EP-1056 | failed: Vercel bot checkpoint (not bypassed) |

### Step 3: topic searches
**GitHub repository search (unauthenticated API):**
| query | answer |
|---|---|
| `erdos 1056` | ok (10 hits): led to Puniru01, convariance, lluiseriksson ×2, davidbp87, Paulee314, vibemathing |
| `erdos-1056` | ok (same 10) |
| `erdos1056` | ok (1) |
| `factorials modulo p` | ok (6, none relevant) |
| `congruent factorials` | ok (3: tetrads, pentads, one irrelevant) |
| `"double factorial" wilson` | empty |
| `"double factorial" prime` | empty |
| `half factorial mordell` | empty (also on rerun) |
| `"equal factorials"` | empty |
| `noll simmons factorial`, `factorial collisions prime`, `erdos problems factorial`, `tetrads factorials`, `pentads factorial` | failed (rate limit); rerun as the rows below |
| `noll simmons` | ok (2: rolottr, lluiseriksson) |
| `factorial collisions` | ok (2: jrusakie, one irrelevant) |
| `factorial residues` | ok (10, none relevant to C1–C3) |
| `tetrads factorials` | ok (1: tetrads) |
| `pentads` | ok (44; only jeffhino relevant) |
| `"double factorial"` | ok (44; none relevant, e.g. double-factorial perfect powers, even double-factorial Brocard) |
| `wilson reflection factorial` | empty |
| `mordell factorial` | empty |
| `erdos A15` | ok (1, irrelevant) |
| `A060427` | ok (1: Paulee314) |
| `congruent products consecutive` | ok (1: vibemathing template) |

**GitHub code search:** failed. The API requires authentication, no token is configured, and web
code search needs a sign-in, which this task forbids.

**Zenodo search (records API):**
| query | answer |
|---|---|
| `"1056" AND erdos` | ok (Yi Yu ×3, survey 24762577, Abelli; rest irrelevant) |
| `erdos factorial congruent modulo prime` | ok (none relevant) |
| `"double factorial" wilson` | ok (only double-factorial Brocard records, irrelevant) |
| `"double factorial" "modulo p"` | ok (Chen–Dai 2006, Yi Yu; none relevant) |
| `"double factorial" factorial prime congruence` | ok (none relevant) |
| `"(2d-1)!!"`, `"(2b-1)!!"`, `"(2t-1)!!"`, `"(2a-1)!!"` | ok (none relevant) |
| `"((p-1)/2)!" factorial` | ok (none relevant) |
| `"half factorial" mordell` | ok (none relevant) |
| `mordell "class number" factorial` | ok (none relevant) |
| `"factorials modulo p"` | ok (2: Chen–Dai, Yi Yu) |
| `"factorial residues"` | ok (5, none relevant) |
| `"equal factorials" modulo`, `"equal factorials" OR "congruent factorials" OR "factorial collisions"` | ok (Yi Yu 24730143 only) |
| `noll simmons factorial`, `tetrads factorials`, `pentads factorials` | ok (noise, none relevant) |
| two first attempts with OR-joined shell-quoted queries | failed (Windows shell quoting); rerun individually through Python as listed above |

**arXiv API:**
| query | answer |
|---|---|
| `abs:"double factorial" AND abs:Wilson` | ok (1: 1302.3676, not relevant) |
| `abs:"double factorial" AND abs:prime AND abs:congruence` | ok (2, irrelevant) |
| `abs:"double factorial" AND abs:"modulo p"` | empty |
| `abs:"factorials modulo"` | ok (2, irrelevant) |
| `abs:factorial AND abs:"modulo p" AND abs:collision` | empty |
| `abs:"equal factorials" OR abs:"congruent factorials"` | empty |
| `abs:"half factorial" AND abs:Mordell` | empty |
| `abs:Mordell AND abs:"class number" AND abs:factorial` | empty |
| `abs:Noll AND abs:factorial` | empty |
| `abs:Erdos AND abs:factorial AND abs:consecutive AND abs:modulo` | empty |
| `abs:Mordell AND abs:factorial AND abs:modulo` | empty |
| `abs:"((p-1)/2)!"` | ok (1420 tokenizer-noise hits; first 40 irrelevant) |
| `ti:"((p-1)/2)!"` | ok (34, irrelevant) |
| `abs:factorial AND abs:"class number" AND abs:"modulo p"` | empty |
| `abs:"n! mod p" OR abs:"n! modulo p"` | ok (28, irrelevant) |
| `abs:factorials AND abs:Wilson AND abs:residues` | ok (3, irrelevant) |
| `abs:"double factorials" AND abs:modulo` | ok (2, irrelevant) |
| `abs:Erdos AND abs:factorials AND abs:prime` | ok (1, irrelevant) |

**General web search:**
| query | answer |
|---|---|
| `"double factorial" "2^d" factorials modulo p "(p-1)/2" equal factorials Erdős 1056` | ok: only known 1056 sources plus ErdosMath PR #85 |
| `"(2d-1)!!" "2^d" prime factorial "(m+d)!" OR "(m-d)!" Wilson half factorial congruence` | ok: nothing relevant |
| `Mordell "((p-1)/2)!" class number factorials congruent modulo p "pentad" OR "tetrad" Erdős problem` | ok: Mordell background only |
| `"equal factorials" modulo prime "double factorial" "class number" Mordell half-way factorial` | ok: background only (1302.3676, 1310.2691, 1603.02473) |
| Hardy–Subbarao title lookup | ok: bibliographic only |

No personal data was sent anywhere. Nothing was posted, and nothing was signed into.
