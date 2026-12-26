# Christmas 2026 loop: final report

Written 25 December 2026, about 22:30 Toronto, and updated until midnight. Everything is on branch `harness-loop`, committed locally; nothing is pushed,
posted or sent. The day's full record is `LOG.md`. **No result below has been reviewed by a mathematician.** Each one needs a person's review before
anyone else sees it.

## 1. Mathematical results

| # | Result | How it was checked | Earlier claims found | Folder |
|---|---|---|---|---|
| 1 | **MathOverflow 519988** (posted today): in the Wythoff-like game on a + b ≡ 0 (mod 3), f(a,b) = (a−2b)/3 is a bijection from the P-positions onto ℤ. The post asked for the negative values. | Lean 4 + Mathlib proof (`f_bijOn`, standard axioms only, kernel replay); hostile referee: correct; two independent brute-force programs | none (Zenodo, GitHub, OEIS, arXiv; coverage partial) | `wythoff-mod3/` |
| 2 | **Three arcs above S. Ball's table:** (205,12) in PG(2,19) (table 204; five inequivalent arcs), (222,14) in PG(2,17) (table 221), (168,11) in PG(2,17) (table 167) | Two checkers by the agent, one by me, and `domain.py` with a frozen checker | none (Zenodo, GitHub, arXiv by topic; zbMATH, MathSciNet and Scholar not searched) | `arcs/`, `problems/arcs/` |
| 3 | **Self-avoiding walks on the Laves lattices:** certified upper bounds below the published ones on all eight lattices, and five better lower bounds (e.g. D(4,6,12) ≥ 4.4717456, published 4.46305) | Every bound confirmed by a referee's own program written before it opened ours, and recounted | none found; the published values come from a 2005 table we read only second-hand | `saw-laves/` |
| 4 | **Bond percolation, six certified bounds:** (3^2,4,3,4) in [0.403, 0.4254]; (3^3,4^2) in [0.40873, 0.43093]; (3^4,6) in [0.42765, 0.44266]. Published intervals we found: [0.3472, 0.5] for the first two, and for (3^4,6) an upper bound of 0.5526 stated (0.5418 implied) | Exact checker (integers and fractions) and the referee's own program, on every segment | none found; published values second-hand; the Chen–Wierman abstract is unread (opening it is a download) | `percolation/` |
| 5 | Turn orders (arXiv:2612.33660, Conjecture 18): refutation in Lean (Theorem 7); a corrected law on paper only (Theorems 4, 5, 6, 8 are not in Lean). **Not ours first**: H. C. Jung (the refutation, Zenodo 25634623, 25 Dec) and B. Arslan (the key inequality, Zenodo 25613647, 24 Dec). Ours alone, as far as we saw: the strictly convex case with a flat end (`counterexampleB_strict`), which Jung lists as open | Lean (standard axioms); referee | yes, see left | `turn-orders/`, `PRIOR-ART-2.md` |
| 6 | Shortest binary word with the sharp palindromic-length bound: L(n) = 9n − 12 for n = 4 and every n ≥ 6 (L(5) = 32). **Not ours first** (GitHub issue 267, 24 Dec). Our full Lean proof may answer issue 2936 of the same organisation, which asks for one | Lean; referee | yes | `pal-length/` |
| 7 | **MathOverflow 519961, question 3** (posted 24 Dec): the reverse-and-add bound 26 is sharp for every k ≥ 5, by the family m_j = 7 4^j 701041339892 5^j 3 | Symbolic proof on digit words with runs, two independent programs; hostile referee: complete (own exact check j < 600 and own symbolic engine); my exact check j < 600. Not Lean | none (the asker's own notes list it as not proven; GitHub repositories and issues) | `reverse-add/` |

Dropped after checking: the hexagonal upper bound for the second term of the Riesz energy on the sphere (posted five days earlier); MO 519804 (domination; our draft is correct with gaps we can fill,
but a public repository stated and claims to prove it on 24 December); MO 519586 (answered twice in public); MO 519948 and arXiv 2612.29742 (claimed on
Zenodo today). 
How interesting these are (my view): 1 is a complete answer to a small question asked today; 2 to 4 improve published tables (2 by one point in each of three entries; 4 by a wide margin; 3 by the margins listed in `saw-laves/`);
5 and 6 came second, with one Lean-checked case of our own in 5; 7 is a small complete answer to one of four sub-questions.

## 2. Harness changes (all on `harness-loop`, all with tests; full suite at 22:16: only the 8 failures that also fail on `main`)

**Stricter gates** (flagged as the house rules require; none was weakened):
- Claim ledger (r1-judges F1–F13; F7 is still open and F12 fixed only in part): a refuted lemma no longer validates what rests on it; judges are not shown refuted claims as given, nor the authors' pitch or
  others' approval (F6); earlier rejections are shown (F8); judges no longer accept text they did not read (F11); literature demotions stay.
- Eight soundness gaps from the red team (`audit.py`, `long_compute.py`, `harness.py`); a script jail (`jail.py`) wired in after its own red team.
- Evidence: a failed search is never "nothing found"; required sources per kind of claim; **GitHub issues, GitHub repositories and Zenodo required** for theorems,
  logic, physics and records; the web novelty prompt and its system prompt now agree; `coverage` reports hit lists cut short (`cut`).
- Novelty judge reads every page of works, up to `novelty_pages` (default 4); a "new" verdict with unread works becomes "unchecked" (r4-review).
- Build track: refused, known or restated rungs count toward the stall (`program_weak_rungs`).
- `domain.py` (new): problems beyond the Erdős catalogue, with verifiers beyond Lean (frozen certificate checkers, SAT/UNSAT, finite models, simulations).
  Checker self-test refuses garbage and known-bad artifacts, forges settings, and needs at least one refused corrupted value. Logs of foreign problems carry
  only allowed keys, numbers and short codes; no hash fragments; foreign predictions stay in the run folder, out of the pushed `atlas-data/`.
- `knowledge/solved` only for catalogue problems known to be settled.

**New tools:** `evolve.py` (program search with held-out scoring), `laws.py` (law finder against null models), referee calibration (`calibration/`), the
anchor and fresh-pairs tests of the significance scale.

**Judge calibration:** the engine's referee (protocol A) was right in all 48 verdicts (two judges on 24 hard items), naming the planted error in all 30 rejections; protocol D 32 of 32; a
reader of the bare statement 20 of 20. The 0–3 significance scale separated a paper's main theorem from a side result (fresh-pairs test passed).

## 3. What worked, for the next loop (also in CLAUDE.md)

- Search by topic on Zenodo, GitHub issues **and repositories**, and arXiv before anything else, and read every hit. Four of today's results (sphere energy, turn
  orders, shortest word, domination) were claimed elsewhere first, and at least five more questions were dropped for the same reason.
- Small exact experiment that measures the quantity the proof will need; then Lean early; then a hostile referee who reads the source first, writes their own
  checker, and forges certificates as well as damaging them.
- Lean found nothing wrong that a referee missed today. The referees found what Lean cannot: a wrong headline, a false sentence in the notes, an earlier claim.

## 4. Disclosures

Told during the day: the Zenodo user-agent retry; papers saved to a temp folder without asking; `fetch_forum.py` posing as Chrome (now honest); a blocked
number-theory writer; WSL harness must live under the home folder; the Windows sandbox does not block reads or network; outages; the laws.py verdict; judge-prompt
changes; the PII/hash decision; prior art for arcs; the turn-order and shortest-word corrections; the parking reversal; the 437 MB certificate folder moved out;
the adversary-judge deviation; the forged certificates; the novelty check's new sources. (The 437 MB folder, the papers in a temp folder and, below, the
oversized page were reported in chat only; LOG.md has no entry for them.)

Not yet told before this report:
- If GitHub or Zenodo is down, a claim stays "validated-unchecked".
- OpenAlex refused all day; a free key gives $1 a day (operator's decision).
- `fetch_forum.py` now exits 1 when a refresh fails, so `experiments/idea-engine-2026-10-02/step3/sample_open.py:99` will stop there.
- The arcs agent put an author's name into one Zenodo query, against its no-names rule. The pairs agent's tool saved one oversized page (deleted). An arc
  prior-art agent sent two requests to one site less than 3 s apart; one query with our parameters was blocked before sending.
- The Thue–Morse 2-adic half-law already follows from Bugeaud–Yao (worth telling its author; operator's decision).
- Two scout questions were already claimed by others (one GitHub repository, one Zenodo record).
- Hook 20 loses error texts that only went to the log, for foreign problems.
- A false sentence of mine ("−m always appears in row 3m to 3m+2") was in PROOF.md and CLAUDE.md for 45 minutes; the referee caught it; corrected.
- I removed a line of floating-point path values from the percolation results by mistake, and restored it at once.
- The domination referee did not build the earlier repository's Lean proof: that would run outside code and needs your approval.

## 5. Left for the operator

- Decisions: whether to prepare a public package (asked, not answered); the page count of the novelty judge (cost up to 4 calls instead of 1); an OpenAlex key;
  telling the Thue–Morse author; keeping the adversary judge although the literal calibration rule would drop it.
- Known holes, not fixed today: program children skip the audit; `audit_passes` accepts a missing kernel replay; Lean compiles a final proof before the ban scan;
  proofs with over 20,000 characters of output fail; `long_compute.py` cannot start on Windows; a search script that lies and exits 0, or a checker that tests a
  true but irrelevant property, still fools the gates; a disguised `eval` in a checker; uncounted simulation retries; Windows and WSL keep separate look ledgers;
  no run of `domain.py` with a real model (no `claude` CLI here).
- Before anything is posted: a person reads each result; strip the username and local paths; choose a licence; check whether the employer must approve; disclose
  the AI's role and the lack of human review.

## 6. Late items (22:15 to midnight)

- Reverse-and-add (row 7): proved, refereed complete. The referee's non-mathematical points were fixed: both scripts now refuse
  `python -O`, a wrong note about the mutation tests was corrected.
- MO 519638 (unit fractions 1/n, n ≥ 4, into triples x + y = z): no answer either way (`unit-triples/`). A public repository
  (24 Dec) claims every tail from 1,589,940 on in Lean, and a lefttosolve pull request (26 Dec, 03:28 UTC) reduces the question to
  finite prefixes. Ours: a parity lemma in Lean (each triple has at most one odd entry), SAT covers to 80,000, and why a finite
  cover cannot be glued onto the tail result. Nothing worth telling anyone.
- MO 519804 (domination): the referee's n = 15 SAT run finished, UNSAT as needed. Still dropped as claimed elsewhere.
- Scout 4 (`FRESH-4.md`): two more questions left (de Bruijn zero-sum triples, rowmotion), both judged unlikely.
- Final full suite at about 22:35: only the 8 failures that also fail on `main`. Usage at the end: 5-hour window under 10%, weekly 50%.
- Hourly job deleted at the end.
- Last prior-art sweep, 23:25-23:35 (`PRIOR-ART-LATE.md`): nothing found for rows 1 and 7 on MathOverflow, GitHub, Zenodo (every hit
  read) or arXiv's past week. GitHub code search (needs a login) and arXiv abstracts were not covered.
- A fact-checker read this report against the log at 23:20; its nine corrections are in.
