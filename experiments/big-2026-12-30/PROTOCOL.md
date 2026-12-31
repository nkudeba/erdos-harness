# Big problems, 30 December 2026: protocol

Operator, 2026-12-30: "Solve something big and meaningful. Iterate on the harness until it gets there."

Written before any attempt exists. What follows changes as the loop learns; each change is dated below with its reason.

## What rounds 2–4 taught (experiments/proof-ideas-2026-12-29/RESULT.md)

- Soundness is not the bottleneck: 28 of 30 direct attempts were sound under hostile referees.
- Problem choice is.
  - The Erdős problems that were open and unclaimed in December 2026 were crowded with AI work.
  - The two we went deep on, #1060 and #1056, sit behind walls. #1060 needs prime values of nonlinear polynomials
    (Bunyakovsky-type), which our own barrier theorem says. #1056 needs many independent relations at one prime.
  - So every round ended in barriers and records. Those are real, but they are not resolutions.
- Independent attempts converge on the crowd's first idea, unless they are handed the frontier and a distinct lens.

## Changes in this run

1. **Wider, better targets.** Triage curated lists by experts, not only erdosproblems.com: Ben Green's 100 open problems,
   Erdős prize problems, the Kourovka Notebook and other combinatorics lists, and TCS/logic lists
   (`triage/A-green.md`, `B-erdos.md`, `C-lists.md`, `D-tcs.md`).
2. **A wall test before any attempt.** A problem whose resolution would imply or need a famous open conjecture, or
   that runs into a known barrier theorem, is rejected at triage. Rounds 2–4 found the wall only after attacking.
3. **Screen by attempting.** The direct attempt is the harness's strong arm: 14 of 15 on problems resolved in 2026. So
   the screen is one direct attempt per shortlisted problem, not an opinion. A hostile referee reads each one. Traction
   means a sound result beyond the public frontier that points at the full problem.
4. **Depth where there is traction**, in rounds:
   - each brief carries the frontier itself (statements and key lemmas quoted from the sources), not a summary;
   - each attempt gets a distinct lens; one attempt per round tries the other direction (disproof);
   - **the crux step:** after each round, a synthesis names the one statement that would finish the problem given
     what is proved, tests it numerically, and the next round attacks it, with one attempt trying to refute it;
   - attempts may compute (Python sandbox) to find the structure before proving it.
5. **Checks as before:** a hostile referee with no notes on every claim, writing their own checks; a novelty search by
   topic words before calling anything new; Lean for a complete answer where the statement allows; Atlas for every
   Erdős update.

## What counts

- **Success:** a refereed, novelty-checked proof or disproof of a problem on one of the curated lists. Lean-checked if
  feasible. It is not a resolution until a human has reviewed it, and reports will say so.
- **Partial:** a sound result beyond the public frontier that a list's author would count as progress.
- Records, witnesses and barriers are reported, but they are not the goal.

## Pacing

- Stop launching at 85% of the 5-hour window. Keep the weekly limit below about 80% (it resets 5 January 2027).
- Every outcome is recorded in this folder, and Erdős outcomes in the Atlas. Each commit is pushed.

## Predictions (written before the first attempt)

Filled in after triage, before the screen: for each shortlisted problem, P(settled in this run).

### Shortlist and predictions (2026-12-30, after triage, before any attempt)

Every list is heavily mined: about 35 of Green's 100 headings were settled by AI work from September to December 2026,
nearly every Erdős prize problem drew 5–40 agent repositories in December, and the famous Boolean-function conjectures
were claimed in 2026. No triage rated any candidate above 3/10. Triage lesson (B-erdos.md): the reachable leftovers are
yes/no statements where a known proof works in a neighbouring case and fails for a nameable reason.

P(settled in this run), my estimate before attempts:

| id | problem | source | P |
|---|---|---|---|
| e41 | B_3 sets: liminf A(N)/N^{1/3} = 0 ($500; even h proved) | Erdős #41 | 0.03 |
| e50 | distribution of φ(n)/n has no point of finite positive derivative ($250) | Erdős #50 | 0.03 |
| e120 | Erdős similarity problem, lacunary sequences (partial target) | Erdős #120 | 0.04 |
| gs | Gopalan–Servedio: sum of degree-1 Fourier coefficients of a degree-d Boolean function is O(√d) | O'Donnell #20 | 0.02 |
| trans | transitive Boolean functions have sensitivity Ω(n^{1/3}) | Chakraborty–Kayal–Paraashar | 0.02 |
| lac7 | linear arboricity conjecture for Δ = 7 | West's list | 0.02 |
| g27 | smallest A ⊂ Z/p with no unique sum: the log-log gap | Green P27 | 0.03 |
| aper | strongly connected aperiodic synchronizing automata reset within n−1 | Volkov's list B2 | 0.03 |
| srin | Srinivasan: PTFs for inner product mod 2 need 3^n monomials | O'Donnell #23 | 0.05 |
| turan | Turán: graph properties have sensitivity ≥ n−1 | Turán 1984 | 0.04 |
| peb | Graham pebbling, test case π(L□L) ≤ 64 | Open Problem Garden | 0.03 |
| g16 | Zhao: A ⊂ [N] of size N^{1/3−o(1)} with no x+2y+3z coincidence | Green P16 | 0.03 |

P(at least one settled) ≈ 0.3 if independent. Screen: one direct attempt each, then a hostile referee on every claim.

## Changes during the run

- **2026-12-30, resources.** The app restarted mid-screen with all 10 attempts running, and the operator asked to keep WSL
  from taking the machine's resources. ~/.wslconfig now caps WSL (4 threads, 6 GB, 2 GB swap, gradual reclaim, off after 2
  idle minutes). Briefs now forbid WSL and long or heavy computations, and at most 5 agents run at once.
- **2026-12-30, resume, don't restart.** Stopped attempts are resumed from their transcripts (SendMessage), which keeps
  their partial work; srin-1 had already found its certificate when it was stopped.
- **2026-12-30, the brief's prior-art check missed a 2019 paper.** The srin brief said "no paper since 2010 addresses the
  question"; Amano–Tate 2019 had answered it, under the name "XOR lemma for PTF length". The novelty search found it
  through Semantic Scholar's list of papers CITING a source the brief named (Sezener–Oztop 2015). Fix: before any
  attempt, a FORWARD-CITATION search on the problem's source and on every paper the frontier names, plus a search under
  the generalized names of the object (here: XOR of ANDs, THR of parities), not only the problem's own name.
- **A forward-citation search misses the frontier of a heavily cited source** (31 Dec). The trans brief said n^{1/8}; Chaubal–Gál (ECCC 2020, TCS 2023) had n^{1/6}, and the forward-citation check of Huang 2019 (thousands of citing papers) did not surface it. For such sources, also search the exact quantity and class ("transitive" + "sensitivity" + an exponent) on ECCC and DBLP, and read the newest survey table critically: CKP 2025's table still said n^{1/8}.
- **Agent-written proof repositories on GitHub carry the frontier** (31 Dec). PRIOR-ART-2 said nothing above N^{1/5} was known for Zhao's question; in fact an agent-written Lean proof of N^{1/4−ε} had been merged on 19 Dec (lefttosolve2/open-math-agents, PR #194558) and an unreviewed N^{0.263} claim posted on 12 Dec (1337isnot1337/solved-conjectures, issue #1715). Our two refereed constructions (0.208, then 1/4 − o(1)) were both behind it. Before any attempt, and again before calling anything new, search these repositories' code, issues and PRs by the problem's name and by the source's label (e.g. "Green16", "zhao"), not only Zenodo and arXiv.
  - Harness change: `evidence.py` REGISTRIES now includes 1337isnot1337/solved-conjectures (open-math-agents was already there; GitHub's issue search returns pull requests too). Novelty agents must run `python evidence.py` on the problem's name, as well as web searches; the prior-art agents of this run used web search alone.
