# Fresh open questions, third scouting (25 December 2026, 20:43 to 21:15 Toronto)

Done by an agent. I searched Zenodo, GitHub (issues and repositories) and arXiv through their public search interfaces, by topic words, with several
wordings per question. I read only abstracts, record descriptions, arXiv HTML pages and MathOverflow posts (through the Stack Exchange API).
No PDFs, no downloads, no posting. "Nothing found" below means nothing found in those three places, newest first, with the queries named. It
does not mean new. The scripts are in the session scratchpad
(`C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad`: `wy3.py`, `pal.py`, `dom.py`, `sp.py`, `med2.py`, `ab.cpp`). They are not in the repo.

Where I looked: arXiv listings for 3 to 25 December (math.CO, math.LO, cs.DM, cs.LO, cs.FL, math.PR, math.MG, cs.GT, then math-ph, stat.TH, cs.IT,
quant-ph). I filtered about 480 abstracts for "we conjecture / remains open / verified", and scanned the concluding sections of 38 recent combinatorics
papers in HTML. I also went through every unanswered MathOverflow question of the last 16 days in combinatorics, probability, logic, number theory and geometry.
The arXiv conjectures I found were mostly hard, or already taken (see "Dropped"). The three best candidates are recent MathOverflow questions.

## Ranking

| # | Question | Search | Experiment | P(complete answer in 2 h) |
|---|---|---|---|---|
| 1 | Wythoff-like game: is every negative integer a value of f? (MO 519988) | nothing found | holds to 4501; very regular structure | 0.35 |
| 2 | Is A_3, the 3-digit palindromes in some base, of density 1? (MO 519586) | nothing found | complement density about X^(-1/6), as the heuristic predicts | 0.25 |
| 3 | gamma <= nu - delta + 2 for triangle-free graphs? (MO 519804) | nothing found; one older paper unread | no counterexample in 851 new test graphs | 0.20 |

## 1. A Wythoff-like game: are all negative integers attained?

**Source.** https://mathoverflow.net/questions/519988, posted 25 December 12:38 UTC, no answer or comment at 21:00 Toronto.

**Question.** Positions are (a,b) in N^2 with a+b divisible by 3. The moves are (a,b) -> (a-3k,b), (a,b-3k), (a-2k,b-k) or (a-k,b-2k), with k >= 1. S is
the set of P-positions. Write a+b = 3n, a = n+r and b = n+s, so r+s = n. Then f(a,b) = (a-2b)/3 = -s. The conjecture is that f: S -> Z is a bijection,
equivalently that the set L2 of all r and s values is exactly Z.
**Known (from the post).** Each row has exactly one P-position. f is injective, and every q >= 0 is attained, by pigeonhole. The poster checked negative q to -2001 (n <= 4000).

**Search.** Zenodo, 2 queries: (Wythoff OR "P-positions") AND (bijection OR complementary OR "every integer" OR "negative integers"), and (Wythoff OR "greedy queens" OR
"impartial game") AND (hexagonal OR triangular OR "division game" ...). The closest hits are 25550329 (classical Wythoff gaps, 23 December) and 25643261 (Wythoff with deleted
diagonals, 25 December). Neither is this game. GitHub: nothing. arXiv: Wythoff and P-positions, plus everything on Wythoff since September 2026; nothing on this game.

**Experiment** (`wy3.py`, levels n <= 9000, 25 s). L2 contains every integer from 1 to 4501. The structure:
- Pairs with r < 0 take r = -1, -2, -3, ... in order. The j-th such pair is at level n_j with 0 <= n_j - 8j/3 <= 7.34. Its other value is s = n_j + j, about 11j/3.
- Pairs with r >= 0 lie near the diagonal: s - r is 0, 1 or 2. Each positive m that is not an s of the first kind enters at level 2m - 2 to 2m + 2.
- The gap sequences are not eventually periodic (none found up to n = 9000), so no finite-automaton proof.

**Attack.** Copy the poster's pigeonhole proof. Suppose m >= 1 never appears. For n >= 2m, each near-diagonal candidate (n+m, 2n-m) and its mirror must then be blocked:
a coordinate already used, or n-m already in L2. Count the blockers over a window of levels [2m, 2m+K]. Coordinates are used about 2 per 3 levels and diagonal values at a
known rate, so the count fails for K a small multiple of m. The empirical facts above (consecutive negative r, entry level 2m ± 2) are the invariants to prove by strong induction.
**P = 0.35.** Risk: the near-diagonal band may need an exact description, as in Wythoff-type games, before the counting closes.

## 2. Is A_3 = {n : n is a 3-digit palindrome in some base} of natural density 1?

**Source.** https://mathoverflow.net/questions/519586, posted 11 December, score 2, no answer. OEIS A060873 has a comment asserting density 1 with no proof.
**Known (from the post).** The ratios |A_3 ∩ [1,10^k]|/10^k are 0.776, 0.841, 0.886, 0.918 and 0.942 for k = 4 to 8. The poster proved |A_3 ∩ [1,x]| >> x/log x by bounding the
numbers that are palindromes in two bases. A_k for k >= 4 has density 0.

**Search.** Zenodo: (palindrome OR palindromes OR palindromic) AND ("some base" OR intrinsic OR "three-digit" OR "3-digit" OR "natural density" OR "almost all"). The hits are
Lychrel and palfree-square records, none on this question. GitHub: nothing relevant. arXiv: palindromes in "different bases", "some base", intrinsic, three-digit. The only
related paper is 0909.5452 (palindromes in two bases, Wilkins's conjecture), which does not address density.

**Experiment** (`pal.py`, sieve to 2×10^7, 20 s). The density of the complement of A_3 in (X/2, X] is 0.287, 0.199, 0.143, 0.102, 0.073 and 0.066 for X from 10^3 to 2×10^7.
Times X^(1/6) that is 0.91, 0.92, 0.98, 1.02, 1.07, 1.09. The heuristic: n has 3 digits in base m for m in (n^(1/3), n^(1/2)], it is a palindrome there with probability about 1/m,
and the expected number of such bases is (1/6) ln n, so P(none) is about n^(-1/6). The data match this closely, so density 1 is very likely true.

**Attack.** Do a second-moment (Turán–Kubilius) count over m in [N^(1/3+ε), N^(1/2-ε)]:
- "n is a palindrome in base m" means n ≡ ⌊n/m²⌋ (mod m). That set is a Beatty sequence of slope m³/(m²-1).
- So the expectation is (1/6 - 2ε) ln N + O(1).
- For the variance, count the n that are palindromes in both bases m and m'. Within a stretch where both leading digits are fixed, the two conditions are congruences
  that the Chinese remainder theorem combines when the leading digits agree mod gcd(m,m'). Averaging over leading digits should give N/(m m') on average.
- Chebyshev then gives density 1.

**P = 0.25.** The crux is the gcd(m,m') terms. Divisor-in-interval events have the same divergent expectation and do NOT reach density 1 (Ford). Here the moving offset ⌊n/m²⌋
should break that correlation, but the proof must show it. The poster invites AI-produced answers, so others may be working on it.

## 3. Domination, matching and minimum degree in triangle-free graphs

**Source.** https://mathoverflow.net/questions/519804, posted 17 December, updated 18 December, no answer.
**Question.** For a connected triangle-free graph G on n >= 3 vertices, is γ(G) <= ν(G) - δ(G) + 2? Here γ is the domination number, ν the matching number and δ the minimum degree.
**Known (from the post).** True for all 20,671,522 connected triangle-free graphs with at most 13 vertices, and for random graphs and families up to 22 vertices. Equality for
K_{d,d}, C_5, C_5[2], C_5[3] and the Andrásfai graphs And(3) and And(4). A minimal counterexample can be assumed to have every edge at a vertex of degree δ.

**Search.** Zenodo: ("domination number" AND "matching number") AND ("triangle-free" OR "minimum degree") gave 0 hits. Two broader queries gave unrelated hits (bondage,
domination perfect graphs). GitHub: 6 issue hits, none on this inequality. arXiv: nothing with domination + matching + minimum degree.
**Lead, not read:** arXiv 2104.01092 (Caro, Davila, Pepper, 2021) proves TxGraffiti inequalities between domination and matching numbers. Read it before any work: it may contain this inequality or the tool.

**Experiment** (`dom.py`, 50 s, exact branch-and-bound). The test covered all 596 connection sets of connected triangle-free circulants of odd order 11 to 27 and even degree 4 to 2n/5 (isomorphic copies not removed), plus 255 random 4-regular
triangle-free graphs on 11 to 17 vertices (no random 6-regular graph was generated in time). There was no counterexample to the inequality. A stronger edge form also held in every
graph: for some edge uv, V minus (N(u) ∪ N(v)) can be dominated by ν - δ vertices. In a triangle-free graph N(u) and N(v) are disjoint, so {u,v} dominates at least 2δ vertices.
By hand, K_{N,N} minus a disjoint union of K_{2,2} gives equality (γ = 4 = ν - δ + 2).

**Attack.**
1. Prove the edge form. Pick an edge uv and let H = G - (N(u) ∪ N(v)).
2. Use Gallai–Edmonds or Hall to extend a maximum matching of H by δ - 2 + 2 edges into N(u) ∪ N(v). Triangle-freeness sends every neighbour of N(u) outside N(u).
3. Use γ <= ν on the non-trivial components of H, and König for the vertices isolated in H, which the poster says is the step that fails naively.

**P = 0.20.**

## Reserve: the path and random leaf removal (MO 519876, 20 December)

Conjecture: for every tree T other than P_n and every k, P[d_T(X,Y) >= k] < P[d_P(X,Y) >= k], where X and Y are independent survivors of uniform random leaf removal.
Search: nothing on Zenodo, GitHub or arXiv ("random leaf", "leaf removal", "leader election" with tree). Experiment (`sp.py`, exact): no violation for any spider with one
pendant vertex, n <= 39, 60 and 90, any k. The gap at k = 1 shrinks like 0.215·n^(-3/2). A full proof for all trees looks out of reach in two hours (P about 0.1). A proof for
caterpillars may be within reach.

## Dropped because already claimed or settled elsewhere

- Bias of the median of pairwise independent uniforms (MO 519948): Zenodo 25634906, 25 December 16:02 UTC, "How much independence does split conformal prediction need?".
  It finds a worst loss of order n^(-1/3) under pairwise independence. My LP, restricted to exchangeable laws on 4 cells, already gives bias >= 0.021 at n = 65, about 0.17 n^(-1/2).
- Real roots of the labelling average of matching matrices (arXiv 2612.29742, Conjecture 6.6): Zenodo 25635226, 25 December, "Real roots of the labelling average of matching
  matrices". Before finding it I tested about 313,000 random graphs on 8 to 11 vertices and found no non-real root. The tolerance was 1e-3, because repeated roots made smaller tolerances flag rounding noise.
- Area–bounce involution on Dyck paths (arXiv 2612.37690, Conjecture 1): the paper cites a separate proposed proof.
- Earlier today's lists (`fresh-questions/`) and the excluded topics were not re-opened.
