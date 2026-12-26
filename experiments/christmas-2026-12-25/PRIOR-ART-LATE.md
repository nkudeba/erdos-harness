# Late prior-art check, 25 December 2026, 23:23 to 23:35 Toronto

Done by a subagent following the house rule "search again before telling anyone it is new". I made no posts and no commits, and
edited no other file. No names of people went into any query. Requests to the same host were at least 3.5 s apart (6.5 s for the GitHub
search API). Raw responses are in the session scratchpad, not in the repository.

Earlier searches: `wythoff-mod3/REFEREE.md` section 5, `reverse-add/PROOF.md` "Prior art", `FRESH-4.md` section 1.

## 1. MathOverflow 519988 (Wythoff-like game, values (a − 2b)/3 of the P-positions)

| Source | Query | Hits | What was read |
|---|---|---|---|
| Stack Exchange API | `/questions/519988`, `/answers`, `/comments`, `/posts/519988/revisions` (one fetch each, 23:23–23:24) | 0 answers, 0 comments, score 0 | Last activity and last edit at 13:29 UTC (revision 2: title changed to "A Wythoff-like game: are all negative integers attained?"). Nothing has changed since this afternoon. |
| GitHub repos | `519988` | 0 | (This query gave 43 noise hits earlier today.) |
| GitHub repos | `wythoff mod 3`; `wythoff-like game`; `wythoff game negative`; `subtraction game P-positions` | 0; 0; 0; 1 | The 1 hit is a one-heap game (Fraenkel's Mark). Not related. |
| GitHub repos | `wythoff`, sorted by last update | 82 | The first try got a 403 rate limit. I retried after the reset time that `/rate_limit` gave. Read the newest 40 (back to April 2026), with descriptions. The December ones: deleted-diagonal Wythoff strips, a CGT library, a German demo (README read: classical Wythoff), the (a,a) grid refutation, a human-experiment repo, gap certificates, sparse Wythoff, kaleidoscopes, a Kimberling column, a Knott archive, suffix-removal word games. None is this game. |
| GitHub issues | `519988 mathoverflow` | 5 | All are unrelated PRs numbered #519988, the same as earlier. |
| GitHub issues | `519988 repo:lefttosolve2/open-math-agents`; `519988 repo:the-omega-institute/trureturing` | 0; 0 | These are the two agent-claims trackers that use `mo-NNNNNN` names. |
| GitHub issues | `wythoff-like game`; `wythoff P-positions bijection`; `"Wythoff-like" in:title,body` | 2; 2; 3 | Read all of them: the level-one Wythoff-with-terminal-positions PR (atlas-lean #8961, Renard–Rigo variant), t-Wythoff refutation (RSI-Labs #624), a French game-theory course audit, two OEIS primefree-row reviews. None is this game. |
| GitHub issues | `wythoff in:title`, by update | 86 | Read the newest 40 (back to 2 Dec 2026). They are OEIS Wythoff-array reviews, atlas-lean Wythoff PRs (terminal positions, mex sequences, pass, Beatty) and toric Wythoff coarsening. None is about moves (3k,0), (0,3k), (2k,k), (k,2k) or a + b ≡ 0 (mod 3). |
| GitHub issues | `mathoverflow wythoff` | 37 | Read 30 (newest). OEIS and MO reviews (mo-468217, mo-89053) and preregistrations. Not 519988. |
| GitHub issues | `wythoff mod 3`; `"P-positions" "mod 3"` | about 21.8 million each | Not phrase-matched, so this is noise. I did not read them. I replaced them with the narrower queries above. |
| Zenodo API | `wythoff OR "wythoff-like" OR "wythoff game"`, pages of 10 | 42 | **All 42 titles read.** This is the same set as in REFEREE.md, plus two noise records from 22 and 25 Dec (sunflower-free families, the Bosma–Dekking–Steiner floor conjecture). The game-related hits are 10148298, 8273217, 25643261, 25550329, 25366055, 24964291, 24713868, 23124897, 23124804 and 10428948 (translations of Wythoff P-positions, 2023, title only). None is this game. |
| Zenodo API | `"P-positions" AND (mod OR modulo OR bijection OR integers OR MathOverflow)` | 7 | All read. Two-heap ALBUS (25602647, 24788826; abstracts read: Nim with forbidden removal sizes, a different game), Slow A-Nim, three-row Chomp, noise. |
| Zenodo API | `"P-positions" AND (game OR nim)`, every page | 16 | **All 16 read** (REFEREE.md covered only part of this query). Slow A-Nim (2), Sylver coinage, caterpillar game, Nim with a pass, Wythoff translations (2023), ALBUS (2), Chomp (2), the (a,a) grid refutation, Cash Nim, Hanoi stick-up, CRIM, a dataset, noise. None is this game. |
| Zenodo API | `("a + b" OR "a+b") AND "mod 3" AND game`; `"subtraction game" AND ("two heaps" OR "two-heap" OR "two-dimensional" OR "mod 3")` | 1; 1 | Noise; ALBUS again. |
| Zenodo API | `519988 OR 519961` | 1 | A 2017 biology figure. Noise. |
| arXiv API | `abs:Wythoff OR ti:Wythoff`, `abs:"P-positions"`, newest 40 by submission date | 40 each | The newest entries are from 21 Oct and 15 Dec 2026, so nothing from the last week. |
| arXiv listings | math.CO `pastweek` (21–25 Dec, 603 titles) | 4 keyword hits | Titles matched against wythoff, P-position, nim, impartial, subtraction game, combinatorial game. Hits: two papers on one-heap subtraction games (equivalence classes; three-move periods), LinkStones, nothing on Wythoff. I scanned the titles by regex, not every title by eye, and read no abstracts. |

**Verdict (519988): nothing found** in MathOverflow, GitHub repositories and issues, Zenodo, or arXiv (last week) that answers whether
the negative values are attained. This is not a claim that the result is new. Gaps: GitHub code search needs authentication and was not
run. Only the newest 40 of the large GitHub result sets were read. The arXiv listings were scanned by keyword, not read in full.

## 2. MathOverflow 519961, question 3 (reverse-and-add: is 26 sharp for every k ≥ 5?)

| Source | Query | Hits | What was read |
|---|---|---|---|
| Stack Exchange API | same calls as above for 519961 | 0 answers, 1 comment, score 0 | The one comment is the asker's own LaTeX note (24 Dec 13:45 UTC). The last edit is revision 7, "Remove duplicated link", 24 Dec 14:07 UTC. Nothing has changed since this afternoon. |
| GitHub repos | `519961` | 1 | The same unrelated repo as before (`51996132`, March 2026). |
| GitHub repos | `reverse add trailing zeros`; `196 palindrome trailing`; `lychrel trailing zeros` | 1; 1; 0 | The asker's repo. pushed_at is still 2026-12-24T09:26Z, so there have been no commits since it was read this afternoon. |
| GitHub repos | `reverse-and-add`, by update | 955 | Read the newest 50 (back to 13 Dec). The number-theory ones: **mirroradd** (created 25 Dec, pushed 23:50Z; README read: counts of reverse-and-add images, predecessor multiplicity, overlaps; no trailing zeros), **decimal-reverse-add** (23 Dec; README read: growth words, length increments; no trailing zeros), reverse-add-certificates (16 Dec, palindromic targets), lychrel-bases-50-98-146 (19 Dec), a Lean4Human 196 repo (16 Dec), lychrel-196 tool (16 Dec). Everything else was software noise. |
| GitHub repos | `lychrel`, by update | 108 | Read the newest 40. The ones from 20–26 Dec: lychrel-research (README read: a sealed archive; no "trailing"), LychrelF, lychrel-base6 families, lychrel-markov-automata (Zenodo 25632130), lychrel-base10-4run carry-transducer no-go, lychrel-lean, lychrel-self-similar (README read: no "trailing"). None is about trailing zeros. |
| GitHub issues | `519961 mathoverflow` | 5 | Unrelated PRs numbered #519961. |
| GitHub issues | `519961 repo:lefttosolve2/open-math-agents`; `519961 repo:the-omega-institute/trureturing` | 0; 0 | |
| GitHub issues | `mathoverflow reverse-and-add trailing` | 3 | All read (Collatz, a sublinearity preregistration, maximin share). Unrelated. |
| GitHub issues | `"trailing zeros" palindrome in:title,body` | 55 | Read 39 by title. Mostly LeetCode palindrome tests. Three p196-algorithm PRs from October (two-run returns, marker counts) are older than the question and are not about forced zero-free gaps. |
| GitHub issues | `"trailing zeros" reverse add in:title` | 1 | A 2023 bit-twiddling PR. Unrelated. |
| GitHub issues | `reverse-and-add trailing zeros`; `196 palindrome trailing zeros`; `reverse and add sharp bound 26`; `"reverse-and-add" in:title` | 780; 563,805; 5,025,402; 7,139 | Not phrase-matched, so this is noise. I did not read them. I replaced them with the narrower queries above. |
| Zenodo API | `"reverse-and-add" OR "reverse and add" OR "196 palindrome" OR "196-palindrome" OR Lychrel`, pages of 10 | 38 | **All 38 titles read.** I searched every description for "trailing" or "zeros". Matches: 23174911 (left-zero padding, Oct 2026; abstract read: leading zeros kept before reversal, not trailing-zero gaps) and 19395252 (palindromes as n + reverse(n)). New since 16 Dec: base-6 families, a Lean mod-9 invariant, Markov automata (25632130, 25 Dec; abstract: Lychrel gadget certificates). None is about steps between trailing zeros. |
| Zenodo API | `"trailing zeros" AND (palindrome OR reverse OR reversal)` | 2 | Both read: OEIS A084022 palindromic multiples, and a digit-reversal algorithm. Unrelated. |
| arXiv API | `abs:"reverse and add" OR abs:"reverse-and-add" OR abs:Lychrel`; `abs:palindrome AND abs:reversal`; `abs:"trailing zeros"` | 1; 40; 11 | The newest entries are from 1 Dec, 28 Nov and 15 Nov 2026, so nothing from the last week. |
| arXiv listings | math.NT `pastweek` (244 titles), math.CO `pastweek` (603 titles) | 1; 3 | Titles matched against palindrom, revers, lychrel, trailing, digit. Hits: Hankel ranks of algebraic digits, and three papers on palindromic length of words. Unrelated. Titles were scanned by regex, not read in full. |

**Verdict (519961 q3): nothing found** in MathOverflow, GitHub repositories and issues (including the asker's repo, unchanged since
24 Dec 09:26Z), Zenodo, or arXiv (last week) that gives an infinite family, or sharpness of 26 for every k ≥ 5. This is not a claim that
the result is new. The same gaps apply as for question 1.
