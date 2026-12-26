# Prior-art search 2: turn orders, walks on Laves lattices, percolation at degree 5

**Corrected at 20:17.** The 19:38 version said that no counterexample to Conjecture 18 was found. That was wrong: one has been public since 15:50 UTC
(10:50 Toronto) today. My first Zenodo query missed it, because its description uses none of the words "turn order" or "picking sequence".

25 December 2026, 19:24 to 19:38 and 20:15 to 20:20 Toronto. Done by an agent. Pages were read through a tool that returns a small model's summary of the page, so
wording and numbers below should be checked at the link before anyone relies on them. Nothing was signed in to, posted, or downloaded.

## Summary

| Question | Found? | What |
|---|---|---|
| A. Conjecture 18 of arXiv:2612.33660 | **Yes: disproved in public** | H. C. Jung, Zenodo, 25 December: a smooth counterexample for every n >= 2, neither convex nor concave. **The strictly convex case is stated there as open.** B. Arslan, Zenodo, 24 December: the contraction inequality of our draft note |
| B. Upper bounds, eight Laves lattices | No | Only Archimedean lattices and Z^d have moved |
| C. Bond percolation, the three degree-5 lattices | **One lead, unread** | Chen and Wierman, conference abstract, "... Archemedian Lattices of Degree 5". Probably about site percolation; not confirmed |
| Issue 267 | Claim confirmed | Same formula, with a written computer-assisted proof; no review, no Lean |

## A. Turn orders

**The disproof: Henry Chan Jung**, "The Behind-First End-of-Game Law: A Variance Lock, Profile-Dependent Constants, and a Smooth Counterexample".
Versions, by Zenodo's creation time (UTC, 25 December): 1.0.0 https://zenodo.org/records/25634623 (15:50), 1.0.1 https://zenodo.org/records/25637814 (18:12),
1.0.2 https://zenodo.org/records/25641643 (21:38). Unrefereed. Read: the record pages of 1.0.0 and 1.0.2, not the PDF or the reproduction archive.
- **Counterexample, already in 1.0.0:** Conjecture 18 is false as stated for every n >= 2, by one strictly decreasing C-infinity staircase on [0,1], flat to all orders at x = 1, "neither convex nor concave".
- **Stated as open there:** the strictly convex C-infinity profile with a flat end.
- **Wording:** v_k = 1 + 10^(-k) shows that Eq. (19) is one-sided; a two-sided fix is given.
- **Positive law, conditional:** for all n, if round spreads satisfy delta_{r-1} <= rho_n delta_r after a lock at some r_1 <= R/2. Constant sqrt(2) n^5 / 28 for a non-zero end slope; an explicit C(n,p) for ends like (1-x)^p.
- **Constants:** exact values on (1-x)^p, n = 2, p = 3 to 7: 47/7, 883/15, 25406/31, 93421/7, 38588879/127. So 4/3 is not a universal constant.

**What this leaves of `turn-orders/NOTE-DRAFT.md`** (my reading; the PDF must be read first):
- **Point 1:** "the conjecture is false" is no longer new. What Jung leaves open is a *convex* counterexample, and ours is described as convex. Two cautions: our slope "takes the values 2^(-j^2)", which I read as constant on pieces, so it may be convex but not *strictly* convex; and exp(-2/(1-x)), which is strictly convex (f'' = 4x f/(1-x)^4), is numerical only in our note.
- **Point 2:** the inequality is Arslan's Lemma A. Jung and Arslan both have conditional versions of the law.
- **Point 3** (Eq. (19) bounds the differences on one side only): also in Jung.
- The sentence "We make no claim of novelty" is not enough any more: the note should cite both.

**Three Zenodo records by Burak Arslan** (times are Zenodo's creation times, UTC):

| Record | Created | Title | Exact claim, as read |
|---|---|---|---|
| https://zenodo.org/records/25609802 | 24 Dec 17:58 | A tight example for the catch-up phase of the behind-first rule at n >= 3 | One round can make no progress for n >= 3, so a proof must work over several rounds. "This does not contradict Conjecture 18, which all measurements here support" |
| https://zenodo.org/records/25613647 | 24 Dec 20:28 | A contraction lemma for the behind-first rule, and the open cases of Conjecture 18 | See below |
| https://zenodo.org/records/25641701 (v6) | 25 Dec 21:48 | Balancing a decreasing sequence under a round-robin constraint | Mostly compares the rule with unconstrained LPT (majorization; proved for n = 2 and 3, three of four lemmas in Lean). Repeats that the work "settles the three open cases of Conjecture 18". Earlier versions: 25614942 (24 Dec 21:48), 25617076, 25625369, 25632363, 25635746 (v5) |

**What 25613647 contains** (its README was read in Zenodo's web preview):
- **Lemma A, proved:** D' <= max(D - e, delta), where e is the smallest gap inside the round. **This is the inequality in point 2 of `turn-orders/NOTE-DRAFT.md`** (dated 25 December).
- **Proposition D, proved under a condition (S1):** D_r <= C delta_r with C = n/(n-1), once the catch-up phase is over.
- **Proposition E, proved under a finiteness condition:** D_R <= C * Pi * delta_{R-1}, where Pi is the product of delta_r/delta_{r+1} over the b rounds where (S1) fails.
- **f'(1) = 0:** called "closed by Proposition E", but that b and Pi stay bounded is only *measured*, for (1-x)^d, d = 2 to 5, n = 2, 3, 5. For (1-x)^3 at n = 2 the worst ratio is 6.714.
- The note calls itself a reduction to two finiteness conditions plus a check on the profiles at issue. It does not claim a statement for all profiles.

**Arslan compared with our draft note (my reading):**
- Our counterexample (point 1) is not in any of Arslan's records. It does not contradict their proved statements: it would be a profile whose Pi is unbounded. It does contradict "settles the open cases" if that is read as covering every profile with f'(1) = 0.
- Arslan published the inequality of point 2 on 24 December; our note is dated 25 December. Our cases with proofs (f'(1) < 0 with constant 1 + o(1); |f'| comparable to a power of 1-x) go further than what I read there, where these are conditional or measured.
- Arslan does not mention "restricted LPT" or the scheduling papers on it (v5 README).

**Not read:** the text of Arslan's v6 (only inside a zip file) and the scripts.

**Nothing else found.**
- The arXiv paper has one version (20 Dec 2026). The record https://zenodo.org/records/25454263 is the author's own code and data.
- Near, but different: arXiv:2611.09685 ("Who Picks First?"), arXiv:2611.41596 (Borda drafts, EFX), arXiv:2610.00880 (duels).

## B. Self-avoiding walks on the eight Laves lattices

**No improvement on the 2005 upper bounds found.** What has moved nearby:

| Source | Date | Lattices | Laves? |
|---|---|---|---|
| J. Hernandez, https://zenodo.org/records/24986341 (v2) | 8 Dec 2026 | Certified two-sided bounds, Z^d, triangular, (3^4,6), (3^3,4^2), (3^2,4,3,4), (3,4,6,4), (4,6,12); (4,8^2) upper; kagome lower | No, by the record page; the PDF was not opened |
| J. Hernandez, https://zenodo.org/records/24625408 | 28 Nov 2026 | Lower bounds, eight Archimedean lattices | No |
| https://github.com/elder-plinius/V3R1T4S/pull/534 | 19 Oct 2026 | (4,8^2): mu <= 1.825551051 | No; cites Alm 2005 |
| T. S. Tomar, https://hexagonmath.org/2611.00474v2 | 15 Nov 2026 | Square: mu <= 2.6586513 | No |
| Q. He, arXiv:2508.01993 | Aug 2025 | Alm's method for weighted walks, with software | None seen |

- A second Zenodo query at 20:18, with other words (dual, tiling, Alm, dice, Cairo), found 13 records; the 10 shown have nothing on Laves lattices.
- Semantic Scholar lists 13 papers that cite Alm 2005. By title, none improves the Laves bounds.
- **Risk:** Hernandez uploads almost daily and has the programs for the Archimedean lattices; the duals would be a small step.

## C. Bond percolation on (3^3,4^2), (3^2,4,3,4), (3^4,6) and duals

**The lead.** Henry Chen and John C. Wierman (Johns Hopkins), "Improvements on the Bounds of Percolation Threshold for Archemedian Lattices of Degree 5":
https://www.math.fau.edu/combinatorics/abstracts/chen-henry-57-access.pdf
- An abstract for the 57th Southeastern conference (FAU). The conference was 9-13 March 2026; that the abstract belongs to it is inferred from the "57" in the file name.
- It applies a "dual stage substitution method" to Archimedean lattices "with nodes of degree at least five". No numbers appeared in any search extract. No paper was found.
- **Site or bond is not settled.** Three separate search extracts say that the opening line defines the *site* percolation threshold; none says bond. If it is bond, it covers our three lattices.
- I did not open the PDF: the reading tool saves PDFs to disk, and downloads were ruled out. **Someone should read this one page before any claim that the bounds are unchanged since 2003.**

**Other results, by kind:**

| Source | Kind | Covers our three? |
|---|---|---|
| Riordan and Walters 2007, arXiv:math/0702232 | 99.9999% confidence intervals, not proofs | Yes |
| Scullard and Jacobsen, arXiv:1910.12376; Parviainen, arXiv:0704.2098; arXiv:2610.31190 (k-uniform tilings) | Numerical estimates | Not proofs |
| Wierman, J. Phys. A 50 (2017) 295001 | Proof (substitution): kagome 0.522551 to 0.526490, (4,8^2), (4,6,12) | No |
| J. Hernandez, https://zenodo.org/records/25114722, 12 Dec 2026 | Computer-assisted, unrefereed: (4,8^2) 0.6542656 to 0.6849781; (4,6,12) 0.6830313 to 0.7079776; (3,4,6,4) 0.5044672 to 0.5418416 | No. Its last bound gives (3^4,6) <= 0.5418416 by inclusion, already in `percolation/RESULTS.md` |
| https://github.com/OpenRSI-Foundation/physics-commons/issues/2304, 17 Dec 2026 | Kagome only: 0.524250 < p_c < 0.524592, exact certificates, marked "AI-checked" | No. The method (a martini-lattice criterion on patches) may carry over |
| J. McBee, https://zenodo.org/records/25643647, 25 Dec 2026; https://github.com/lefttosolve2/open-math-agents/pull/278152 | Kagome only, unrefereed | No |

- A second Zenodo query at 20:19 (bond percolation; certified, rigorous, computer-assisted, substitution) showed 12 records, none on the three lattices or their duals.
- Semantic Scholar's list of papers citing Riordan and Walters (33) has no rigorous bond bound for the three lattices, by title.

## Issues 267 and 2936

**https://github.com/the-omega-institute/trureturing-research/issues/267**, "Minimum binary witness length for equality in the sharp prefix-to-factor palindrome bound", by AlyciaBHZ.
- **Opened** 2026-12-24 03:36:43 UTC, which is **23 December, 22:36 in Toronto**. Last updated one minute later. Open.
- **States:** L(n) is the least length of a binary word with P = n and F = 2n-1. L(1..6) = 1, 7, 14, 24, 32, 42 and L(n) = 9n-12 for n >= 7. It answers the question in section 5 of Khaziev, arXiv:2612.34732v1.
- **Proof: yes, written out and computer-assisted.** Sections: prior results, upper construction, lower bound and reduction to one cut, odd obstruction for all k >= 3, a Python script. The computer closes n = 3 and n = 6 and the base of the odd case; the step to all n is an argument in the text. Some steps say only that checking suffices. I did not check the mathematics.
- **Words:** y = 01100010111 (001011)^(n-4) 0001011, and W = x 0110 x^R B with x and B cut from y.
- **Review: none shown. Lean file: none** for this theorem. It says: "The literature check was bounded. No priority or new Lean acceptance claim."
- One comment, by the author, pointing to 2936.

**https://github.com/the-omega-institute/trureturing-requests/issues/2936**, "[Formalization] Exact minimum binary witness length for Khaziev's sharp prefix-to-factor palindrome bound", same author, 24 Dec 2026, open.
- A request to prove the same theorem in Lean, with acceptance criteria. It links an existing Lean file with the definitions. No proof, review, commit, pull request or comment is attached.

**Do these repositories have A, B, C or the arcs?** Nothing found by title with GitHub's issue search in `trureturing-research`, `trureturing-requests` and the main `trureturing`. Nearest:
- Drafts: research #424 and trureturing #37493 (Borda drafts and EFX, a different problem).
- PG(2,q): requests #3690 (25 Dec: sets on a conic in PG(2,17) with no three chords concurrent; largest size six), #3146 (projective Sidon sets), #3166 (blocking sets). None is about (n,r)-arcs.
- Outside them, Zenodo 25132303 (12 Dec) has only (115,8) for q = 17 and nothing for q = 19, as `arcs/PRIOR-ART.md` already says.

## Queries

**What worked.** The web search never showed Jung's or Arslan's records, even when asked for author and title. Zenodo's public records API, newest first, did:
- Arslan: `"turn order" OR "turn orders" OR "picking sequence" OR "2612.33660"`;
- Jung: `"Conjecture 18" AND (Diaz OR "turn orders" OR "behind-first")`, with all versions.
- **Lesson:** ask Zenodo several times with different words, the conjecture's number and author included. My query with "behind-first" and "end-of-game law" was cut off after four records and I had not read on.


- **Zenodo API:** the above; `creators.name:"Arslan, Burak"`; `"behind-first" OR "restricted LPT" OR "recursively balanced" OR "end-of-game law"`; `"connective constant"`; `(Laves OR "Archimedean lattice(s)" OR "snub square") AND (walks OR percolation OR connective)`; `"percolation threshold" AND (bond OR Archimedean)`; `percolation AND (snub OR "elongated triangular" OR "3^3,4^2" OR pentagonal OR "degree five")`; `creators.name:"Hernandez, Juan" AND (lattice OR lattices)`; `"self-avoiding" AND (dual OR duals OR tiling OR tilings OR Alm OR dice OR Cairo)`; `"bond percolation" AND (certified OR rigorous OR "computer-assisted" OR substitution) AND (lattice OR lattices)`.
- **GitHub issue search:**
  - research: `turn order`; percolation, connective constant, self-avoiding, projective plane, Laves, turn orders, Thue-Morse; arc(s), Laguerre, PG(2, Archimedean, lattice.
  - requests: the second set; PG(2,17), PG(2,19), F_17, F_19, arcs, complete arc.
  - trureturing: percolation, walks, Laves, turn orders, PG(2,17), PG(2,19), 2612.33660; Khaziev, palindromic length.
  - open-math-agents, physics-commons, solved-conjectures, V3R1T4S: turn orders, behind-first, 2612.33660, Laves, snub square, connective constant and similar.
- **Hexagon search:** percolation; connective constant; self-avoiding; turn order; behind-first (0 works).
- **arXiv search:** "connective constant"; "turn orders" OR "picking sequences"; percolation threshold bounds bond; percolation threshold rigorous bounds Archimedean (no results).
- **Web search,** open and limited to github.com, zenodo.org, arxiv.org, openreview.net, hexagonmath.org, fau.edu, jhu.edu: about 45 queries built from the topic words of the task (behind-first, restricted LPT range, Thue-Morse, end-of-game law, counterexample; Laves lattice names with connective constant; the three lattices with rigorous bounds, substitution method, Wierman, Chen).
- **Citation lists (Semantic Scholar):** Alm 2005; Riordan and Walters 2007.

## Not searched, or searched badly

- **mathoverflow.net:** refuses the search tool. Left alone.
- **ams.jhu.edu** (Wierman's publication list): 403. Left alone.
- **FAU's abstract index:** its pages now redirect to addresses that return 404.
- **openreview.net:** one query, and the tool reduced it to percolation. Treat it as not searched for A and B.
- **PDFs and zip files:** none opened (Chen and Wierman; Hernandez's papers; Arslan's v6 archive; Jung's paper).
- **GitHub code search** needs a sign-in, so files inside repositories were not searched, only issues and pull requests. Later result pages were not all read: pages 2-4 of the arcs search in requests (94 hits), page 2 of the first physics-commons list. The arcs search in research was read in full (42 titles).
- **Long Zenodo API answers** were cut after 10 to 12 records, so older hits may be missing.
- Not searched: MathSciNet, zbMATH, Google Scholar, X.
- Requests to one site were made one at a time, except one re-read of issue 267 next to another GitHub page (probably served from the tool's cache). I did not time the three-second gap.
