# Where the covering-arrays attempt got stuck (27 Dec 2026)

## 1. Prior art: the wrong table was the reference (stage: finding prior art). The most costly entry.
- **What blocked.** The task names Colbourn's tables. They sit behind an ASU Cloudflare Access login, and auto mode
  (rightly) refused archive copies and mirrors. I then used covering-arrays.org, the official successor. But the live
  frontier is the ca-tools table (coveringarraytools.org, GitHub `chrispbsmolen/ca-tools`, Zenodo deposits per pull request).
  Many AI-assisted submitters have worked it daily since November 2026.
  - About 1 h 30 min went into targets that ca-tools had beaten weeks before: CA(290; 3, 32, 5) against my 313,
    CA(845; 3, 58, 7), CA(54; 3, 18, 3), CA(128; 3, 32, 4).
  - I found ca-tools only through a Zenodo query by topic words, after I had a candidate.
- **What would have unblocked it.** Search Zenodo and GitHub by topic words ("covering array", "covering arrays") FIRST,
  newest first, and treat any "maintained table" or "records" repository as the reference. Then diff the official table
  against it before choosing targets.
- **Harness.** It has the rule (CLAUDE.md, "Before working on a fresh open question", step 1). It lacks a records-source
  registry: per record class, which tables exist and which one is the live frontier (here ca-tools is ahead of
  covering-arrays.org, which is ahead of Colbourn). A cheap `records/sources.json` plus a "diff the tables" step would have
  prevented this.

## 2. Target choice cannot see what other agents are doing right now (stage: choosing a target)
- **What blocked.** Even ca-tools lags its own open pull requests. The RMS-gap idea was natural, and at least four other
  parties had the same one: Bergeron with Claude (RMScopies, Oct), tns-research (Nov), Bai XunDi (Dec), and a GPU polish (Dec).
- **What would have unblocked it.** Read the open pull requests and recent Zenodo deposits of the live table before picking.
  Prefer entries whose last change is old AND which nobody has touched recently: CITED-only rows next to VERIFIED rows with a
  big jump, e.g. t = 3, v = 6, k = 20 at 620 against 596 at k = 19.
- **Harness.** Lacks a "recently attacked" signal for record tables, the analogue of reading the forum thread before an
  Erdős problem.

## 3. Compute: 4-core VM at load 6 to 7, my jobs at nice 19 (stage: compute)
- **What blocked.** RULES say a 12-core machine, but WSL reports `nproc` = 4. Other agents' jobs at nice 0 took most of
  it. My two jobs ran at about half a core each.
  - A general SAT instance (S3 starter m = 9, k = 17) was undecided after 11 min of wall time.
  - The q = 7 local search managed about 700 steps/s. The descent from RMScopies(7, 1) removed no row in 20 min.
  - Competitors on ca-tools use CUDA polishers on T4 and L4 GPUs.
- **What would have unblocked it.** A real allocation, e.g. a per-agent cgroup or `taskset` of 2 cores that others cannot
  take, or running on the Windows side's other cores. Also say in RULES that WSL sees only 4 cores.
- **Harness.** `long_compute.py` exists, but no scheduler shares the machine between concurrent agents.

## 4. Tools: SAT interrupt and background jobs (stage: missing tool)
- **What blocked.**
  - pysat's `solve_limited(expect_interrupt=True)` with a `threading.Timer` did not interrupt CaDiCaL 1.5.3. Jobs died at
    the outer `timeout` with nothing printed. Those cases are recorded as "undecided".
  - `nohup ... &` inside `wsl -e bash -lc` died with the session.
  - `pkill -f <pattern>` matched its own `bash -lc` command line and killed the calling shell (exit 15) twice.
- **What would have unblocked it.** A small harness helper `run_solver(cnf, seconds)` that uses a conflict budget or a
  subprocess solver with a DRAT proof, plus a documented background-job recipe for WSL (`setsid`, PID files, kill by PID).
- **Harness.** Partly has this: `long_compute.py` for long jobs. Lacks a SAT wrapper with a working timeout and proof
  output. My UNSAT claims therefore have no DRAT certificate.

## 5. Certificates for UNSAT (stage: checker)
- **What blocked.** "No S3 starter with m = 9 and k >= 17 under cyclic structure X" and "no S4 starter with m = 6, k = 23"
  are solver verdicts under symmetry breaking. I did not produce or check a proof.
- **What would have unblocked it.** CaDiCaL via subprocess with `--lrat`, then `cake_lpr` or `drat-trim`. The harness's
  `domain.py` has an `unsat` verifier kind. Wiring the search scripts to it is the missing piece.

## 6. Downloads and arrays of others (stage: missing fact)
- **What blocked.** Post-optimising the live record arrays (ca-tools' `table/arrays/*.txt`, Zenodo files) is the method that
  wins most entries now. Fetching them is a download that needs the user's approval, so I rebuilt bases only from published
  constructions (RMS, RMScopies) that I re-implemented and checked.
- **What would have unblocked it.** A standing approval to read plain-text array files from named public repositories into
  a quarantine folder.
