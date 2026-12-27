# Where the Collatz attempt got stuck, and what would unblock it (27 December 2026)

One entry per obstacle: stage, what blocked, what would have unblocked it, whether the harness has that capability.
The three that matter most come first.

## 1. Prior art: both suggested record targets had been overtaken weeks before, in places the harness does not search
- **Stage:** finding prior art, choosing a target.
- **What blocked.** The brief proposed (a) the Krasikov–Lagarias exponent 0.84 and (b) the cycle-length bound or Hercher's m. Neither was
  still open as a record:
  - (a) is claimed up to depth 25 (gamma = 0.937, Müller on Zenodo), and then made moot: Mazur's ProofAtlas releases claim
    pi_1(x) >= c x with explicit constants (Lean-checked, review open). Positive lower density of the predecessors of every a is also claimed.
  - (b) is claimed at 29.9T steps (Levchenko, Zenodo, 26 Dec, one day before this run), m >= 170 (Gu, 15 Dec) and m >= 136 (Bonam, 23 Dec).
  - The decisive pages were on **rstation.ai** (lambda_k table, the conditional uniform linear bound) and **proofatlas.ai** (Mazur's Lean
    releases). `evidence.py` searches neither. It searches arXiv, zbMATH, the site page, GitHub issues and repositories, Zenodo and datacite.
  - Zenodo returned 640 records for "+Collatz +cycle". I read the titles of about 75 (newest first, and best match) and three records.
    I did not read them all, so "nothing else" cannot be claimed.
  - **This cost us.** The final search, sorted newest first with a narrower query ('+Collatz +(Krasikov OR "linear program" OR
    predecessor)', 85 hits), turned up directly relevant prior art that the first pass had missed among the hits it did not read:
    - two-sided exact KL certificates at level 20 (Zenodo 25252515);
    - a claimed Lean proof of Applegate–Lagarias Conjecture A (Zenodo 23025918);
    - explicit predecessor constants, which take target T6 (Zenodo 25600855).
    The harness's own rule ("read every hit, or narrow the query until you can") was right. I narrowed too late.
- **What would unblock it.**
  - Add rstation.ai (per-problem paper pages `problems/<topic>/papers/<n>/v<k>`) and proofatlas.ai (per-result pages with the exact Lean
    statement) to `evidence.py` sources and to `OPEN_CLAIMS`.
  - A **front-velocity flag**: claims on the target's topic words in the last 30 days. Collatz cycles had more than 15 Zenodo records in
    December 2026 alone. A record target in a front that fast should be refused or re-checked the same day.
  - A **leaderboard extractor** per quantity: the largest claimed value, its source, its date and how it was checked. That is what a record
    agent needs first. Today it is assembled by hand from 10 pages.
- **Harness:** lacks all three. `--engine-literature-scan` asks only whether a paper settles the whole problem. For Collatz the honest answer is no, so
  the gate passes, while every sub-target was already taken. **The scan should run per typed target**, not only per problem.

## 2. The engine's frontier map would have been six months stale, and the judges cannot value an audit
- **Stage:** choosing a target; judges.
- **What blocked.** A map built from model memory (cutoff June 2026) puts the frontier at 0.84 and at 355.5e9 steps. In December 2026 the
  frontier was at positive density and at 29.9T steps. The useful work left for a small budget was **replication**: independent exact
  re-certification of unreviewed tables (Part B of REPORT.md) and a consistency ruler for cycle claims (Part A).
  - The engine's significance scale rates replication 0, so the engine would never choose it.
  - Yet replication is what adds trust to the dozens of unreviewed AI-era claims that now sit in front of every famous problem.
  - Even our replication was partly duplicated. The KL tables already had two independent two-sided certifications (dpalmqvist/kollatz,
    and Zenodo 25252515), which I found only after the runs. A ledger would have pointed us at claims with no replication yet, such as
    Hercher's Corollary 29, Gu's 170 minima or Levchenko's rotating cut.
- **What would unblock it.**
  - A target type `replicate` (an independent program and checker for a claimed number), valued by how much unreviewed weight rests on the
    claim, not by novelty.
  - A per-problem **claims ledger** with a status for each claim: page read / statement read / certificate re-checked / kernel re-run /
    human-reviewed. MAP.md is a hand-made version.
- **Harness:** lacks it. `results_library.py` holds our own validated results, not other people's claims with a check status.

## 3. No LP solver, no exact arithmetic library in the sandbox; the KL program was solvable only because of its special structure
- **Stage:** missing tool.
- **What blocked.**
  - WSL has no scipy, HiGHS, GLPK or GMP headers, and `pip install` would be a download that needs approval.
  - The Krasikov–Lagarias program is an LP family. I solved it because it reduces to the eigenvalue of a monotone, 1-homogeneous min-sum
    operator (power iteration, 3 lines of C), and I certified it with a feasible vector checked in exact Python integers.
  - A general record agent would have been stuck: Applegate–Lagarias tree-search programs, weighted cycle LPs and Hercher-style
    relaxations need a real LP or MILP solver plus an exact dual-certificate checker.
- **What would unblock it.**
  - HiGHS or SoPlex (exact mode) and python-flint or gmpy2 in the sandbox allowlist, with a standard "exact dual certificate" checker
    template beside the existing pysat route.
  - The same "prefer a decision procedure" rule CLAUDE.md states for SAT, extended to LP.
- **Harness:** has SAT (pysat), has not LP. Needs the user's approval to install.

## 4. compass.py: is there an honest ruler for Collatz?
- **Stage:** choosing between ideas.
- **What I found.** There are honest rulers, but only inside method families whose ceilings are already known.
  None measures the core (every orbit reaches 1).
  - (i) **KL depth k.** Instance: a depth k and a target lambda. Certificate: a positive vector. Check: exact, as in `kl/klcheck.py`.
    It is honest, but there is one known method, the ladder's ceiling is x^1, and the line is superseded. The compass gate would find no
    "known methods in literature order" to rank.
  - (ii) **Cycle-length rungs.** Instance: a rung (K, N) of the ladder (`cycles/ladder.py`). An exclusion certificate is either a
    verification to X0 (exabytes of work) or a rotating-cut transcript (1.8e13 grid positions). Nothing fits the ruler's seconds-per-instance budget.
  - (iii) **Residue-class descent sieves mod 2^k.** Instance: a class not settled by plain stopping-time descent. Certificate: a parity
    word, or a merge into a settled class. The check is fast and exact. Known methods are ordered: Terras stopping time, then Barina's mod-3^k
    sieves, then Angeltveit's path merging. This is the one honest compass ruler for Collatz. But "warmer" there means "faster
    verification", which is barrier 3 of MAP.md and says nothing about all n.
  - (iv) **m-cycles.** Instance m. Certificate: continued-fraction and linear-form computations. Each instance is a research project.
- **Verdict.** The compass can rank recipes for verification sieves, and only those. For the core it should answer `NO RULER`, which its
  design allows.
- **Harness:** the compass has the right refusal. A ruler template for "sieve efficiency" (iii) would be cheap to write if someone wants to
  rank verification ideas.

## 5. domain.py could hold the KL certificate only in principle
- **Stage:** checker / verifier format.
- **What blocked.**
  - The `certificate` verifier takes a JSON artifact. The depth-16 KL certificate is 14.3 million integers (120 MB gzipped).
  - "Record" semantics (`known_best`, direction max) fit badly: lambda_k at fixed k is a fixed number; the record is the depth reached and the
    digits certified.
- **What would unblock it.** An artifact given by file plus sha256, read by a streaming checker. Record keys that can be a pair
    (depth, value).
- **Harness:** lacks it. `domain.py` has the right trust model (the checker is frozen by hash and must refuse bad artifacts;
    `kl/test_klcheck.py` shows our checker refusing 12 of 12 damaged or forged copies).

## 6. Lean: where it would have helped, and why it was not used
- **Stage:** Lean.
- **What blocked.**
  - (a) A Lean check of a KL certificate needs 3^(k-1) inequalities. Kernel `decide` timed out at 3,003 cases in this harness, and
    `native_decide` is banned. Mazur's Lean x^0.90 releases use `native_decide`, so the harness's own audit would refuse them as they stand.
  - (b) The highest-value Lean task here is target T8: kernel-replay Mazur's positive-density development and run the harness's statement
    identity audit (`audit.py`, Comparator) against a statement we write ourselves.
    - It needs the 55 KB supplement plus a 915 KB pinned library, which is a download that needs the user's approval.
    - Its toolchain is Lean v4.30.0-rc2; our `~/formal` is on Mathlib v4.32.0-rc1.
    - I did only a reading check of the statement shown on the page (REPORT.md, Part C): it says what the prose says.
- **What would unblock it.** The user approves the download. Then a separate Lake project pinned to their toolchain, `leanchecker`
  replay, and Comparator against our own challenge statement.
- **Harness:** has `audit.py` and Comparator. Lacks a "replay someone else's Lean release" mode with its own toolchain pin.

## 7. Compute and memory
- **Stage:** compute.
- **What blocked.**
  - KL depth 19 needs about 6 GB per double vector; depth 24 took 117 GiB for its claimant.
  - The next cycle rung by verification needs X0 ~ 2^75 (GPU-years).
  - Two cores of a shared machine reach depth 18 numerically and depth 17 with exact certificates (Python checker, about 10 minutes and 4 GB per certificate at depth 17).
- **What would unblock it.** For KL: nothing worth buying, since the line is superseded. An exact checker in C with 128-bit or GMP
  arithmetic would take exact checking to depth 18 or 19 cheaply; there are no GMP headers in WSL.
- **Harness:** `long_compute.py` handles time, not memory.

## 8. A step we could not re-check
- **Stage:** checker.
- **What blocked.** The published cycle bound at 2^71 (K >= 137,528,045,312) rests on Hercher's Corollary 29. That corollary is a five-week
  C++ residue-class computation, and its code is not in the paper. Our ruler shows that the simple method and Hercher's Theorem 27 both stop
  at K = 72,057,431,991 when X0 = 2^71: they need 3780.4 * 2^60 and 2835.3 * 2^60 respectively, against 2048 * 2^60.
  The jump to 137.5e9 is exactly the part we cannot check.
- **What would unblock it.** Hercher's program, or a re-implementation of Lemma 26's case analysis: a week.
- **Harness:** n/a.

## 9. Atlas record for Collatz (#1135) is stale
- **Stage:** finding prior art (inside the harness).
- **What blocked.**
  - Collatz is Erdős #1135 in the Atlas: score 1, partial 51, untried, no `reviewed.json` entry, forum cache of 11 Sep 2026.
  - Its rationale gives -8 for "carries a proof claim on its site claims page". The live thread, fetched today, shows "Proof claims (0)"
    and only historical comments.
  - Nothing in the Atlas knows the 2026 claims in MAP.md.
- **What would unblock it.** The main session records a finding (I may not write outside this folder). For example:
  `python3 atlas-data/record_finding.py --problem 1135 --score 1 --rationale "2026: positive density of convergence (Mazur, Lean, unreviewed); cycle length >= 2.99e13 steps and m >= 170 claimed (Dec 2026); KL ladder superseded" --requirement "any record target must be checked against rstation.ai, proofatlas.ai and Zenodo the same day" --source experiments/records-2026-12-27/collatz/MAP.md`
  - It could also check why the claims signal fired.
- **Harness:** has the tool; the finding needs the main session.

## 10. Small environment snags (each cost minutes)
- The Windows `python3` is a pyenv `.bat` shim. It breaks multi-line `python -c` and any argument containing `|`. Write scripts to files.
- A background job started with `nohup ... &` inside `wsl -e bash -lc` dies when that call returns. Use the tool's own background mode.
- **Process slip, mine.** Several search queries contained authors' surnames used as method names: "Krasikov Lagarias", "Hercher",
  "Barina", "Mazur", and the Zenodo query "+Krasikov". RULES.md says never to put a person's name in a search query. Topic words
  ("difference inequalities 3x+1", "m-cycles", "verification 2^71", "positive density predecessors") would have served.
  - A harness-side guard would catch this: a query linter in `evidence.py` that flags capitalised surnames found in the bibliography.
- Springer answered 503 "Backend is unhealthy" twice for Barina's paper. I left it, so Barina's own wording of the cycle bound was not read;
  Hercher's Corollary 29 and Wikipedia were.
