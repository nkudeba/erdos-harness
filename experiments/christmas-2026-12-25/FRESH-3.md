# Fresh open questions, third scouting (25 December 2026, 20:43 to 21:30 Toronto)

Done by an agent. **This version replaces the one reported at 21:14, which had four errors** (see "Corrections").
Searches used the public interfaces of Zenodo, GitHub (issues, repositories), arXiv and Stack Exchange. No PDFs were opened. "Nothing found" means in those places, not "new".

| # | Question | Prior answer found? | State |
|---|---|---|---|
| 1 | Domination: γ <= ν - δ + 2, triangle-free (MO 519804) | none found | **full proof drafted below, not refereed** |
| 2 | Wythoff-like game (MO 519988) | none found | being settled by the coordinator |
| 3 | Path and random leaf removal (MO 519876) | none found | open; P about 0.1 |
| - | Density of 3-digit palindromes (MO 519586) | **yes, twice** | dropped |

Only two good candidates remain, not three.

## 1. Domination, matching and minimum degree (MO 519804, 17 December, no answer when read at 20:46)

https://mathoverflow.net/questions/519804. **Question:** G connected, triangle-free, n >= 3. Is γ(G) <= ν(G) - δ(G) + 2?
Known (post): true for all such graphs with n <= 13; equality for K_{d,d}, C5, C5[2], C5[3], And(3), And(4).

**Search.** Zenodo: "domination number" AND "matching number" with triangle-free or minimum degree (0 hits); "domination number" AND "triangle-free" (4); domination, matching and
"triangle-free" (3); the newest 75 of 497 domination records. GitHub issues: by topic, by question number, and inside `lefttosolve2/open-math-agents`. arXiv: three queries. None is this inequality.
**Unread lead:** arXiv 2104.01092 (TxGraffiti, 2021) proves domination and matching inequalities. Only its abstract was read. Read it before any claim.

**Draft proof** (by hand, one pass, no referee). δ <= 2 follows from γ <= ν, so let δ >= 3. Take the Gallai-Edmonds sets D, A, C, with a = |A| and components D_i of D, ν_i = ν(D_i).
Then ν = a + |C|/2 + Σν_i. C is dominated by |C|/2 vertices.

*Lemma Q.* If H is factor-critical with at least 3 vertices and x is in H, some dominating set of size ν(H) contains x. Take an odd ear decomposition starting at x. In the first cycle
(length 2k+1) x covers its two neighbours, and k-1 vertices cover the rest. Each later ear with 2j inner vertices needs at most j.

1. **Some D_i is a single vertex.** Take such v of least degree and w in N(v). Then N(v) ⊂ A. Use (A \ N(v)) ∪ {v,w}: a singleton u with N(u) ⊂ N(v) has N(u) = N(v), so w covers it.
   Size: ν - d(v) + 2.
2. **A non-empty, no singleton.** There are at least a+1 components, and A matches into distinct ones.
   - a >= δ-2: Lemma Q picks, in the matched components, sets containing the partners of A. A itself is left out. Size ν - a.
   - a <= δ-3: put t = δ-a-2 >= 1. Each D_i has minimum degree >= δ-a, so case 3 gives γ(D_i) <= ν_i - t. The saving is at least (a+1)t >= a+t = δ-2.
3. **ν = floor(n/2)** (G factor-critical or with a perfect matching). For an edge uv, N(u) and N(v) are disjoint and {u,v} dominates both. Let W = (N(u) ∪ N(v)) \ {u,v},
   R = V \ (N(u) ∪ N(v)), d(u)+d(v) = 2δ+e, I = isolated vertices of G[R], R1 = R \ I. The target is to dominate R with floor((|R|+e)/2) vertices.
   - Vertices of I have all their neighbours (at least δ) in W, and |W| = 2δ+e-2. Pair them by common neighbours; at most e stay unpaired if e >= 1, at most 1 if e = 0. R1 costs at most |R1|/2.
     This suffices if e >= 1, or if n is even.
   - Left: G δ-regular, n odd, so δ >= 4 is even and |W| = 2δ-2. Any two vertices of I share a neighbour. One vertex must be saved, and only if |I| is odd and γ(G[R1]) = |R1|/2.
     Then (Payan-Xuong; Fink et al.) the components of R1 are C4's or coronas H∘K1.
   - |I| >= 5: some w in W covers three vertices of I. Saved.
   - A corona with |H| >= 2: a leaf y and x in I share w in W, and the support of y is covered by its neighbour in H. Saved.
   - A C4: if a vertex c of it shares w with x in I, one vertex covers the other three. Otherwise every c has N(c) ∩ W = W \ N(x), which is impossible for adjacent c. Saved.
   - So R1 is t copies of K2, and each splits W into halves of size δ-1. If t >= 2, take K2's with halves (P1,Q1), (P2,Q2). Since |P1∩P2| = |Q1∩Q2| and |P1∩Q2| = |Q1∩P2|,
     some w in N(x) and w' in W cover x and both K2's. Saved.
   - t = 1, |I| = 3: if no w covers all of I, at least δ+2 vertices of W cover two of them, so one lies in P1. It covers x1, x2, y; a neighbour of x3 in Q1 covers x3, s. Saved.
   - Left: n = 2δ+1 or 2δ+3. G is not bipartite, so n >= 5δ/2 (Andrásfai-Erdős-Sós), which leaves (n,δ) = (11,4) and (15,6). For (15,6) G = C5[3] and γ <= 3. (11,4) is checked below.

**Checks.** `d11.py`: all 12,600 labelled completions of connected 4-regular triangle-free graphs on 11 vertices have γ <= 3. Lemma Q held for 56,766 (graph, vertex) pairs, n <= 11.
`dom.py`: no counterexample among 596 circulant connection sets (odd order 11 to 27) and 255 random 4-regular graphs, repeats not removed; some edge met the target of case 3 every time.
**P(correct after a referee pass) about 0.85.** Read first: case 2, and the ends of case 3.

## 2. A Wythoff-like game (MO 519988)

https://mathoverflow.net/questions/519988. Posted 25 December 12:38 UTC, edited once at 13:29 UTC; 0 comments, 0 answers at 21:14 Toronto.

**Wording.** "Positions are the numbers 2^a3^b with (a,b) ∈ V = {(a,b) ∈ N^2 : a+b ≡ 0 (mod 3)}. A move consists in dividing the current number by a power of 8, 27, 12 or 18, the quotient
being an integer. The player who announces 1 wins. Thus, for k >= 1, the moves are (a,b) → (a-3k,b), (a,b-3k), (a-2k,b-k), (a-k,b-2k)." "Let S be the set of P-positions (winning for the
player who has just announced them): x ∈ S if and only if no move from x leads into S. Define f: S → Z, f(a,b) = (a-2b)/3. Conjecture. f is a bijection from S onto Z."
- Proved in the post: each row b = t has exactly one element (u_t,t) of S; f is injective; every integer q >= 0 is attained (pigeonhole on q_0..q_{3q} in [-2q, q-1]).
- "Question. Does f attain every negative integer?" Equivalently: for every m >= 1 is there (a,b) in S with 2b-a = 3m?
- The post says its argument "does not adapt directly", because (2t-3m,t) exists only if t >= 3m/2. Its code finds 1 to 2001 for n_max = 4000.

**Search: no answer found.**
- Zenodo: `Wythoff` (all 42 records read by title); `("P-positions" OR "P-position" OR "generalized Wythoff" OR GDWythoff OR "splitting pairs" OR "cold positions") AND (game OR Nim)` (15 of 26);
  `(bijection AND "onto the integers") OR "three-move" OR "divisible by 3" AND game` (1); `(queens OR Nim OR "take-away game" OR "subtraction game") AND (bijection OR permutation) AND integers` (1).
  A wider "impartial game" query was read only for its newest 50 of 436.
- GitHub issues: `Wythoff "P-positions"`, `"Wythoff-like game"`, `"generalized Wythoff"`, `GDWythoff` (0), `"splitting pairs" game`, `519988`, `mo-519988`, and Wythoff or P-positions in titles of
  `lefttosolve2/open-math-agents` (agents that work through MathOverflow questions). Repositories: `Wythoff game` (6 newest of 38), `"P-positions"`. Queries joining quoted phrases by OR returned noise.
- arXiv abstracts: `"generalized Wythoff"`/GDWythoff; Larsson + Wythoff; Fraenkel + Wythoff; Wythoff + lattice, modulo, congruence, sublattice or blocking; "splitting pairs"; "P-positions" + bijection or permutation.
- Nearest, all different games by their abstracts: 1005.1555 and 1206.4485 (GDWN, (1,2)-GDWN: they keep the main diagonal and use all of N^2), 1608.01025 (m-modular), 2204.11805 (Corner the Empress),
  Zenodo 10148298 (Wyt(f)), Zenodo 8273217 (greedy permutations with prescribed differences; "Z" results there are the closest in spirit and worth a look).
- Not searched: OEIS, journals behind paywalls, full texts.

**Experiment** (`wy2.py`, `wy3.py`). Through level 9000 all m up to 4501 appear. With a = n+r, b = n+s, r+s = n: negative r are taken in the order -1, -2, -3, ...; pairs with r >= 0 have s-r in {0,1,2};
every m that is not an s of the first kind enters at a level between 2m-2 and 2m+2.

## 3. The path and random leaf removal (MO 519876, 20 December, no answer when read)

Conjecture: for T ≠ P_n on n >= 4 vertices and 1 <= k <= n-1, P[d_T(X,Y) >= k] < P[d_{P_n}(X,Y) >= k], X and Y independent survivors. The post checked all trees with n <= 22.
Search: one query on each of the three sites, nothing relevant. `sp.py` (floating point, not exact): no violation for a path with one pendant vertex, n = 4 to 39, 60, 90, k <= n-2.
The smallest gap at k = 1 is about 0.215 n^(-3/2).

## Dropped: already answered elsewhere

- **3-digit palindromes, density 1 (MO 519586).** Z. He, "Three-digit palindromes in variable bases have density one", 10.5281/zenodo.25130690, registered 12 December; and a Lean proof merged in
  `lefttosolve2/open-math-agents` PR 348146 on 24 December (review: issue 351561, "already settled elsewhere"). Seen on GitHub; not checked by us.
- **Median of pairwise independent uniforms (MO 519948).** Zenodo 25634906, 25 December: for pairwise independent calibration scores the largest loss "has the exact order n^(-3/4) log n". That loss is the bias
  of an order statistic, so it appears to answer the pairwise case. d-wise independence, d >= 3, is not mentioned for this quantity in the abstract. My LP lower bounds fit: n^(3/4)·bias goes from 0.41 to 0.48 for n = 17 to 65.
- **Real roots of the averaged matching determinant (arXiv 2612.29742, Conjecture 6.6).** Zenodo 25635226, 25 December, found by title only.
- **Area-bounce involution (arXiv 2612.37690).** The paper cites a separate proposed proof.

## Corrections to the 21:14 report

1. Palindromes were ranked second with "nothing found". Both answers were public. The Zenodo list had 22 hits and I read 12; the GitHub query was too loose.
2. The median record was described by its n^(-1/3) result, which is about another setting. The relevant one is n^(-3/4) log n.
3. The domination question got P = 0.20 and a vague attack, although the reduction above was mostly in hand.
4. The leaf-removal check was called exact and covered all k. It used floating point and k <= n-2.

Lesson: read the whole hit list, and search GitHub by the MathOverflow number (`519586 palindrome` found the claim at once).
