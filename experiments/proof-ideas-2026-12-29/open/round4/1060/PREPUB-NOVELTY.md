# Erdős #1060 — pre-publication novelty check (30 Dec 2026, ~16:00–17:30 UTC)

Window searched: anything new or changed since 29 Dec 2026 that contains R1, R2 or R3, or a better record
(explicit n with f(n) ≥ 12 below 5e41; explicit f(n) ≥ 102; an explicit a(10) or a(11)), or a barrier of R3's kind.
Pages were read in memory only. No file was downloaded or saved. The Kominers PDF was piped through pdftotext to stdout.
No sign-in, nothing posted, no personal data sent.

## Verdicts

| Result | Verdict | Notes |
|---|---|---|
| R1: f(n) = 11 at n = 502195626431459092275897275742487094231040, so a(11) ≤ 5.03e41 | **not found** | Web search for the exact number found no page. OEIS A212490 is unchanged (rev. #41, 3 Sep 2024): data a(1)..a(5), bounds only up to a(9) ≤ 1.83e30. The forum's latest bound is a(8) ≤ 1.78e38 (Kominers, 7 Sep 2026). Nobody gives an explicit a(10), a(11) or any n with f(n) ≥ 12. The best public bound for a(11) is still the Mąkowski product 2^10·∏P_k ≈ 4.25e212. Its exact count (f = n for 2^(n−1)·∏_{k≤n}P_k) is proved in Lean by csjune in lefttosolve2/open-math-agents `reductions/oeis-a212490.R1.lean` (lemma `solCount_prod_even_perfect`, commit 75f162e, 6 Dec 2026). That predates the window and does not beat R1. |
| R2: f(2^(P−1)·196560·∏M) = 2r+1; f = 101 from the 50 known Mersenne primes p ≥ 5 | **not found** | The largest public count is still 52. Kominers PDF Remark 4.2 is unchanged: "there is therefore an n with f(n) ≥ 52". csjune's Lean lemma makes this exactly 52 for the Mąkowski product (6 Dec). Nothing gives f ≥ 102 or the 2r+1 family. Known ingredients, for citation: OEIS A337875 (Dec 2020) has "315 * sigma(315) = 351 * sigma(351) = 196560" and the Mersenne pair family. Iban Ameztoy's lifting classification (EPAD 9b8rfz, 26 Dec, Lean, VERIFIED) is close in mechanism: solutions of h(k) = n·q(q+1) are the qx with h(x) = n, plus 2^a·d (d odd, h(d) = 2n) when q = 2^(a+1)−1 is a Mersenne prime. It holds only for q > n²+2n, so it does not give R2's family. |
| R3: barrier for polynomial collision families (top differing node divides Φ_d(g), d ≥ 3; positive definite even-degree nodes; Q(√−3)/Q(i) norm forms; Bunyakovsky needed; degree ≥ 4 in the odd case) | **not found** | The only new barrier-type item is in rolottr/erdos-1060-divisor-fibers-1e18 v0.2.0 (pushed 30 Dec 2026, 13:27 UTC), and it is a different statement. Its `analysis/packing` obstruction: for r collision pairs with disjoint supports satisfying σ(gcd) ∣ dσ(a), dσ(b), one gets ∏(1+1/d_i)² ≤ 1+2r log X, so 4^r ≤ 1+2r log X when d = 1. Quote: "This rules out families where d is uniformly bounded". Also a Lean `linear_reciprocity` lemma: for primes p ≥ 7 with q ∣ p+1 and p ∣ σ(q^e), e ≤ 5, then q⁴ ≤ 32p³. This is a Mills / cubres-Prop-1 type reciprocity. Neither covers polynomial families, cyclotomic top nodes, positive definiteness, norm forms or Bunyakovsky. Its own text says the obstruction "does not exclude Yu's fixed-ratio method". Worth citing as a parallel, independent obstruction. |

Other new activity in the window (none contains R1–R3):
- **rolottr v0.2.0 (30 Dec).** Proposes a uniform coefficient 0.2465. PRIOR_WORK.md is dated 2026-12-30 and lists no record or barrier beyond the above.
- **lefttosolve2/open-math-agents.** `statements/oeis-a212490-c2.lean` was added 28 Dec 23:58 UTC. It corrects the Lean statement of Suteu's conjecture a(n) ≤ 2^(n−1)∏P_k and gives no values. On lefttosolve.com, Erdos1060 parts i/ii and oeis-a212490(-c2) are open with no verified solution. The latest attempts on oeis-a212490-c2 (30 Dec) were handed back.
- **jvvk/mathematics.** 82 commits since 28 Dec, none touching 1060/σ. The `n-times-sigma` folder last changed 28 Dec (Hexagon ids).

Side remark: R1 (and R2 for odd n = 2r+1 up to 101) also gives instances far below the bound of Suteu's OEIS conjecture a(n) ≤ 2^(n−1)·∏_{k≤n}P_k. That conjecture is an open problem on lefttosolve.com (oeis-a212490, oeis-a212490-c2).

## Mersenne count

Sources: https://www.mersenne.org/primes/ and https://www.mersenne.org/report_milestones/. Read 30 Dec 2026; the milestones page was last updated 2026-12-30 16:45 UTC.

- **Still true: 52 known Mersenne primes.** The largest is 2^136279841 − 1 (#52, 41,024,320 digits, found 2024-10-12 by GIMPS / Luke Durant, PRP on Gpuowl / NVIDIA A100). No newer prime is listed.
- **None of the 52 is listed as unverified as a prime.** Only the *ranking* of #52 is provisional. The list marks it "52*" with "Provisional ranking, not all candidates between M82589933 and M136279841 have been eliminated".
- **Milestones.**
  - All exponents below 84,535,393 have been tested and verified.
  - All exponents below 143,407,441 have been tested at least once.
  - M82589933 became officially the 51st Mersenne prime on 2026-09-04.
  - "Proving M(136279841) is the 52nd Mersenne prime": 240,978 exponents still need verification.
- **Consequence for the write-up.** "52 known, largest 2^136279841 − 1" is correct. So is "50 known Mersenne primes with p ≥ 5" (52 minus p = 2, 3). If the write-up gives an index, say "the 52nd known", not "the 52nd". An undiscovered Mersenne prime with exponent between 84.5M and 136.3M is still possible, though it would need a wrong first test.

## Sources and queries

| # | Source / query | Status | What it showed |
|---|---|---|---|
| 1 | erdosproblems.com/1060 (curl -A Mozilla) | ok | Last edited 28 Sep 2025; "Archived content", 8 comments, 0 proof claims |
| 2 | erdosproblems.com/forum/thread/1060 | ok | 8 comments, newest 01 Oct 2026 (Osman); posting suspended; a(6), a(7) exact, a(8) ≤ 1.78e38 (Kominers, Sep 2026); nothing new |
| 3 | erdosproblems.com/forum/thread/1060/proof-claims | empty | "No proof claims have been submitted yet." |
| 4 | erdosproblemaday.com/problem/1060 | ok | 8 reader submissions, newest dated 2026-12-26; none new |
| 5 | EPAD submissions 28hjhr, 4ryc43, 8jxqh0, 9b8rfz, b8yjf8, vfqbf6, w74c6e, zwbygp | ok | Upper bounds, censuses to 1e18/1e22, Ameztoy lifting lemma; no R1–R3 and no record |
| 6 | erdosproblemaday.com/submissions (global list) | ok | No 1060 entries dated 27–30 Dec |
| 7 | erdosproblemaday.com/report/1060 | ok | July 2026 report; mentions Mąkowski only |
| 8 | erdosproblems.ai/problems/1060 + API /api/v1/problems/1060/{discussion,comments} | ok / empty | Open; 0 claims, 0 comments, 0 repo claims |
| 9 | erdosproblems.ai wiki E1060 | ok | Updated 15 Oct; forum-based bounds only |
| 10 | OEIS A212490 (text, draft, history) | ok | Unchanged since rev. #41 (3 Sep 2024); no pending edits; a(9) ≤ 1.83e30 (Suteu 2020) is the highest index with a bound |
| 11 | OEIS A327153 (text, draft, history) | ok | Unchanged since rev. #13 (18 Sep 2019); no pending edits |
| 12 | OEIS A337875 (found via web search) | ok | 315/351 → 196560 odd collision and Mersenne pair family (2020); not R2 |
| 13 | GitHub cubres/erdos-1060-research | ok | Last push 2026-12-22; unchanged in window |
| 14 | GitHub spiderduckpig/erdos-1060-conditional (+ erdos-1060-lean, math-results) | ok | Last pushes 26 / 25 Dec; math-results README (30 Dec) only restates the conditional disproof |
| 15 | GitHub jvvk/mathematics | ok | Pushed 30 Dec; no 1060/σ commits since 28 Dec |
| 16 | GitHub Javilop/erdos-1060-divisor-fibers | ok | Last push 2026-12-26; unchanged |
| 17 | GitHub srfahd/erdos-1060 | ok | Last push 2026-12-21; unchanged |
| 18 | GitHub lefttosolve2/open-math-agents (Erdos1060 / a212490) | ok (partial) | a212490-c2 statement added 28 Dec; csjune exact-count lemma (6 Dec). A full listing of `statements/` failed (GitHub tree API timed out; contents API is capped at 1000 entries), so I used commits-by-path and the lefttosolve.com search API instead |
| 19 | lefttosolve.com /api/search?q=1060, ?q=a212490; /p/ pages for both 1060 parts and both a212490 statements | ok | All open, no verified solution |
| 20 | GitHub backlands420/erdos-1060-least-six-solutions (commits + README) | ok | Last push 2026-12-24; a(6), a(7) only |
| 21 | GitHub rolottr/erdos-1060-divisor-fibers-1e18 (README, PRIOR_WORK.md, analysis/packing, analysis/witnesses) | ok | **New push 30 Dec**: v0.2.0, packing obstruction (different from R3), 0.2465 proposal; no records |
| 22 | GitHub repo search "erdos 1060" / "erdos-1060" (sorted by updated) | ok | 11 repos; only rolottr changed in window |
| 23 | GitHub repo search "1060 sigma" | ok | 1 repo (davidbp87-droid, 24 Dec) |
| 24 | GitHub repo search "kσ(k)"; "A212490 in:readme"; "erdos 1060 in:readme" | ok | Nothing new beyond rows 14, 21 and 36 |
| 25 | GitHub repo search "ksigma"; "k sigma(k) in:readme"; "k sigma k" | ok (noise) | Unrelated repos |
| 26 | GitHub repo search "A212490" | empty | 0 |
| 27 | Zenodo search (API and site) | **refused** | HTTP 403 "unusual traffic" bot block; the unblock challenge was not attempted |
| 28 | DataCite API (indexes Zenodo DOIs; replacement for row 27): "1060 AND sum of divisors", "kσ(k)", "Erdős problem 1060", "k sigma(k)", "A212490 OR A327153" | ok / empty | 1060 deposits only 10.5281/zenodo.25129564/5 (Koch, 12 Dec) and 25696903 (Koch, 27 Dec, odd-target 0.1528); none since 28 Dec; A-numbers empty |
| 29 | arXiv API abs:"k sigma(k)"; abs:"sum of divisors" AND abs:"number of solutions"; all:"problem 1060"; Mersenne AND sum of divisors | empty / ok (old) | Nothing relevant or recent |
| 30 | arXiv web listing: "kσ(k)", "sum of divisors" "number of solutions", "k sigma(k)", "Erdős 1060" | empty | Nothing relevant |
| 31 | hexagonmath.com | failed | Parked domain ("A Brand New Domain!"); the real site is hexagonmath.org |
| 32 | hexagonmath.org API queries: all:1060, "sum of divisors", "sigma(k)", "k\sigma(k)", "n\sigma(n)", Mersenne, Bunyakovsky, A212490, "divisor function", "Erdős problem", cyclotomic AND sigma | ok | 1060 works only 2612.08060v2 (Yu, 26 Dec) and 2612.07858v1 (Jandhyala, 25 Dec); no new kσ(k) work since 28 Dec; Bunyakovsky and A212490 empty |
| 33 | Web search: exact number 502195626431459092275897275742487094231040 | empty | No page contains it |
| 34 | Web search: Erdős 1060 Mersenne record (extended) | ok | Kominers f ≥ 52 only |
| 35 | Web search: A212490 a(10)/a(11) | empty | No values |
| 36 | Web search: kσ(k) polynomial collision cyclotomic barrier | empty | Nothing relevant |
| 37 | Web search: 196560 / 315 / 351 | ok | A337875 only |
| 38 | Web search: "eleven" / "11" / "101 solutions" kσ(k) (extended) | empty | Nothing; led to the Cairn Commons page (row 41) |
| 39 | Web search: 2^64 · 8191 · 131071 · 524287 with sigma | empty | Nothing |
| 40 | Kominers PDF (scottkom.com, piped to pdftotext, not saved) | ok | Still Remark 4.2 "f(n) ≥ 52"; references accessed July 2026; no a(8)+ values |
| 41 | Cairn Commons problems/erdos-1060 | ok / empty | 0 claims |
| 42 | Erdős Ledger API /api/problems/1060 | ok | As of 2026-12-26; bound reports only; no records or barrier |
| 43 | mathmining.xyz | ok | Same 8 EPAD submissions for 1060 |
| 44 | iameztoy.github.io/erdos-notebook/1060.html | ok | Lifting lemma (26 Dec); cites csjune's exact counts for Mąkowski's family |
| 45 | GitHub 1337isnot1337/solved-conjectures (Davis, cited by Ledger) | ok | Pushed 30 Dec but no 1060 commits in the latest 100 since 28 Dec; old 1060 folder path now empty |
| 46 | mersenne.org/primes and /report_milestones | ok | See "Mersenne count" |

Housekeeping: the harness kept some tool outputs in its own session folders: one 40 KB GitHub repo-metadata JSON listing, and background-command logs. I saved no web pages, PDFs or archives.
