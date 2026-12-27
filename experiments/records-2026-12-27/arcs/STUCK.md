# Where the arcs agent got stuck (27 Dec 2026)

One entry per place. Stage / what blocked / what would have unblocked / does the harness have it.

## 1. Choosing a target: no living table for q >= 23 (stage: finding prior art, choosing a target)

- **What blocked.** Ball's live table stops at q = 19. For q = 23..31 the "current" lower bound of a cell is spread over
  Braun 2019 (Table 3), Braun's 2021 update, Daskalov 2024/25 (JACODESMATH 11(2), new arcs for q = 29, 31 plus Tables 1-2
  of the older values), Daskalov–Metodieva 2011/2020, Dospayev's Zenodo set (7 versions), and a single-arc Zenodo record
  (25340682, (218,9) in PG(2,31)). I had to assemble the q = 23 and q = 29 rows by hand from five sources, and for q = 31 I
  could not be sure (a 2020 Daskalov–Metodieva paper on three PG(2,31) arcs was not read).
- **What would unblock.** A per-table "current bounds" file in the harness (`atlas-data/records/<table>.json`) with, per
  cell, value, source and date, updated whenever an agent reads a new source. The arcs problem files
  (`problems/arcs/*.json`) only exist for the three cells already beaten.
- **Harness:** lacks it.

## 2. Reading a PDF table without saving the PDF (stage: missing tool)

- **What blocked.** Daskalov's 2024/25 tables are only in a PDF. The rules forbid saving PDFs; Windows' pdftotext (xpdf 4.00)
  does not read stdin, and WSL has no pdftotext or PDF library.
- **Workaround.** `scratchpad/pdftext_mem.py`: curl the PDF to stdout, inflate its streams with zlib in memory and print
  the Tj/TJ text. It recovered both tables (mangled ligatures, but the numbers were clean).
- **Harness:** lacks an in-memory PDF-to-text helper; the workaround should become one (evidence.py could use it).

## 3. Background jobs in WSL died silently (stage: compute infrastructure)

- **What blocked.** A job started with `nohup ... &` as the last command of `wsl -e bash -lc '...'` was killed when the
  WSL call returned (the first repair queue never ran; I noticed only because `campaign.log` did not exist). An earlier
  `pkill -f "<pattern>"` matched the invoking shell's own command line and killed it (exit 15).
- **What unblocked.** `setsid nohup ... < /dev/null &` followed by a short `sleep`; kill by PID file, not `pkill -f`.
- **It happened again later**, twice: a `for p in $(pgrep -f "div\.sh"); do kill $p; done` inside a `bash -lc` whose own
  text contained `div.sh` killed that shell before it relaunched anything; and a driver loop over `$GROUPS` did nothing
  at all, because `GROUPS` is a bash builtin (the user's group ids) and assigning to it is silently ignored. Each cost a
  few minutes and was visible only as "no output".
- **A third time it broke the core limit.** A lane script ended with `exec ./div.sh`; the process then showed as
  `/bin/bash /home/.../div.sh`, my kill matched only `./div.sh`, and that lane kept running beside two others from 06:05
  to 06:28 (3 cores against a limit of 2). Found only in the final "is anything left" check.
- **What would unblock all three.** One launcher that records every PID it starts in a file and one stopper that kills
  exactly those PIDs (and their process groups), plus a final check that lists every process under the agent's folder.
- **Harness:** `long_compute.py` exists but is not WSL-aware; a two-line launcher helper (`wsl_bg`) with a PID file would
  have saved ~5 minutes and a silent failure.

## 4. Group enumeration in pure Python does not scale past order 60 (stage: missing tool / compute)

- **What blocked.** `groups.py 23 ... 700` (all cyclic subgroups up to order 700, with normalizer extensions) was still in
  its first phase after 10 minutes: every cyclic subgroup costs phi(d) permutation powers of length q^2+q+1 in Python.
- **What unblocked.** `mkgroups2.py`: enumerate subgroups of the conic stabiliser inside PGL(2,q) with 2x2 arithmetic and
  map only one representative per class to PGL(3,q); Singer subgroups via the Frobenius matrix; monomial groups directly.
  30 classes for q = 23 in under a minute, including orders 79-553.
- **Harness:** no group-theory tool (GAP is not installed in WSL). With GAP, conjugacy classes of subgroups of PGL(3,q)
  would be exact instead of "deduplicated by an orbit invariant" (which can merge two classes and never try one).

## 5. No way to calibrate a repair variant on the real task (stage: checker / method choice)

- **What blocked.** The only calibration available is "reach a value known to exist from a start below it" (25 Dec set,
  q = 19). Whether a variant is better at reaching table+1, which may not exist, cannot be measured. Line sacrifice
  (repair3) scored 16/42 on the calibration set, the same as repair2 with restarts (16/42 on 25 Dec), so the choice
  between them is blind.
- **What would unblock.** A held-out set of cells where table+1 was found by someone AFTER a frozen date (e.g. Dospayev's
  29 cells, with the pre-improvement starts) would be a real benchmark for "beat the table" search methods.
- **Later evidence, after the fact.** Running both variants on every start settled part of it on the real task: the
  (388,18)-arc and one (292,14)-arc came only from repair3 (repair2 from the same start: 8 and 2 over-full lines); the
  (293,14) came only from repair2; the (362,17) and (454,17) came from both. That is 5 cases, enough to say "run both",
  not to rank them.
- **Harness:** `compass.py` has the right shape (frozen ruler, held-out instances) but no arcs ruler.

## 6. The wins came from seed diversity, which the 25 Dec pipeline threw away (stage: method)

- **What blocked.** The orbit solver keeps ONE union of orbits per (group, r), and a new seed overwrites it. On 25 Dec and
  in my first pass today each group was solved once. The (293,14)-arc came from the SAME group (order 12) as the 292s,
  but from a different tabu seed: seed 1's 289-point union repaired to 292 four times and never to 293; seed 2's
  289-point union repaired to 293 in 0.08 s. The (454,17)-arc in PG(2,29) came from a group whose orbit optimum was 3
  below the table, i.e. from a start nobody would rank first.
- **What unblocked.** `reseed.sh` / `div.sh` / `divq.sh`: several tabu seeds per group, one folder per seed, repair of
  every union within 4 of the table, the repair target climbing from table-1.
- **Harness:** lacks it. A search stage should keep a pool of distinct near-optimal starts per symmetry and spend the
  repair budget across the pool, not on the single best start.

## 7. pysat's CaDiCaL cannot be interrupted, and a SIGALRM handler never fires inside the solver (stage: tool)

- **What blocked.** `conic_sat.py` and the first `lns_sat.py` set a time limit with `signal.alarm` and
  `solve_limited(expect_interrupt=True)`. With `cadical153`/`cadical195` pysat raises "Limited solve is currently
  unsupported by CaDiCaL" when the alarm fires. With Glucose the Python handler waits for the C call to return, so the
  "20 s" call ran for minutes. The conic SAT calls I reported as "undecided in 60 s" were really killed by the outer
  `timeout` (200 s for r = 14, 100 s for r = 15-18).
- **What unblocked.** Glucose 4 plus `threading.Timer(per, s.interrupt)`, which pysat documents and which works because
  the solve call releases the GIL. Measured: calls stop on time.
- **Harness:** CLAUDE.md praises pysat/CaDiCaL for decisions but says nothing about time limits; any model-written
  script that copies the obvious `signal.alarm` pattern gets a silent hang or a crash. The sandbox should offer a
  `solve_with_timeout(cnf, secs, assumptions)` helper.

## 8. No exact way to decide "one more point" (stage: method / what would settle a cell)

- **What blocked.** Every push from a record arc stalled at exactly one over-full line: 293 -> 294 at r = 14 (q = 23,
  4 x 60 s of repair), 454 -> 455 at r = 17 (q = 29). The upper bounds are 300 and far above 455, so nothing says the
  next point is impossible, and repair cannot tell "impossible from here" from "not found yet".
- **What would unblock.** An exact large-neighbourhood search (`lns_sat.py`): keep most of the arc by SAT assumptions
  and let the solver choose the rest exactly; an UNSAT proves that no (n+1)-arc contains the kept part. Built and
  started at 05:10, see REPORT for the outcome. A full decision (no arc fixed) at 553 or 871 variables with
  cardinality constraints is far beyond 60 s for CaDiCaL/Glucose; the harness has no MIP solver (no OR-tools, no HiGHS)
  for the Kramer-Mesner ILPs that Braun and Dospayev solve exactly.
- **Harness:** partly (pysat); no MIP solver.
