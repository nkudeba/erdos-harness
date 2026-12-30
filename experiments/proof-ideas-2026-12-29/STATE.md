# Running state (for whoever picks this up)

- Proposer folders: `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\pi\<n>-<A|B>` (brief.md, ANSWER.md).
- Batches (order.json): 1 = 1141, 387, 435, 1037, 152 (launched 2026-12-29 ~20:40 UTC); 2 = 259, 990, 678, 283, 1148;
  3 = 258, 1179, 884, 997, 619.
- After a batch finishes: `python judge_prep.py prep <pi> <scratchpad>\pi-judge <items>`, one judge agent per item reading
  only `pi-judge\<n>` (note.md, brief.md, X.md, Y.md) and writing `grade.json`:
  `{"X": {"grade": "hit|partial|miss", "verdict_correct": true|false, "complete": true|false, "why": "..."}, "Y": {...}}`.
  Then `python judge_prep.py collect <scratchpad>\pi-judge` writes grades.jsonl and prints the tally.
- The operator never opens note.md. Copy every ANSWER.md into `answers/<n>-<arm>.md` here when the test ends.
- Pacing: check the 5-hour usage between batches; stop before 85%. After batch 1's proposers: 22%.
- Progress (2026-12-29 ~22:45 UTC): batch 1 graded for 1141, 435, 1037 (grade.json, not yet unblinded); judge for 387
  launched; 152-B still running (judge 152 when it lands). Batch 2 proposers launched at the same time.
- The proposers' prompt and the judge prompt are in the session; the judge prompt asks for grade.json in the shape above,
  reading only its folder.
- After the test: write RESULT.md (prediction vs outcome), then aim the better arm at open problems (step 7 of the plan),
  starting with fresh questions (recent MathOverflow / arXiv / newly added Erdős problems), which is where the two December
  proofs came from.
- Progress (2026-12-29 ~22:05 UTC): graded 1141, 435, 1037, 387, 678, 259; judges running for 990 and 152. Batch 2 still
  out: 283 A/B, 1148 A/B. Batch 3 launched (258, 1179, 884, 997, 619) at 34% of the 5-hour limit.

## Test finished (2026-12-29 ~23:30 UTC), commit 876d17a: see RESULT.md
- A 14 hits, B 12; B better 0, A better 2; all 14 of A's hits `sound` by no-note hostile referees.
- Step 7 = direct-attempt loop on OPEN problems (RESULT.md, item 4). Pilot set-up, in progress:
  - today's problem DB: scratchpad\fresh\problems-2026-12-29.yaml (via scratchpad\fresh_open.py, PYTHONUTF8=1);
  - forum/claims fetched for 956 738 1144 1143 1131 1017 911 885 1062 1201 (atlas-data/forum/<n>.json);
  - a triage agent writes scratchpad\triage\candidates.md (statement, known, claims, fit, ranking);
  - then per chosen problem: 3 proposers with the arm-A brief (statement from the page; partial results allowed, labelled),
    folders scratchpad\open\<n>-<k>\; then a no-note hostile referee per answer; repair once on `gap`; literature search by
    topic words (evidence.py) on anything `sound`; record every outcome in the Atlas (record_finding.py, no asking).
  - Pacing: 5-hour window resets 00:40 UTC; stop before 85%.
- 2026-12-30 ~00:10 UTC: Atlas findings for the ten committed (3704b35); ranker claim-pattern fix + re-rank (a5050f7).
  Six direct attempts running: scratchpad\open\1131-{1,2,3} (lower bound 2 - O(1/n)) and 911-{1,2,3} (size Ramsey).
  Next: a no-note hostile referee per ANSWER.md (same prompt as the test's referees, verdict sound|gap|wrong); repair a `gap`
  once; literature search by topic words on anything sound; record every outcome in the Atlas; commit (auto-push).
  main is behind harness-loop again (operator approved one fast-forward on 2026-12-29; ask before the next).
- ~00:20 UTC: 1131-1 claims the full open bound (min I >= 2 - C/n, via Christoffel functions); two referees running in
  scratchpad\open-ref\1131-1 and 1131-1b (ref.json). 1131-2 claims partials (Hall-deficiency / Christoffel); referee in
  open-ref\1131-2. Still running: 1131-3, 911-1..3. If both 1131-1 referees say sound: literature search (arXiv, MathOverflow,
  Zenodo, GitHub, the site's claims; topic words: Lagrange interpolation L2 norm, Christoffel function, Erdős–Szabados–Varma–
  Vértesi, Brutman–Toledano), then Atlas record_finding for #1131 (unverified, AI, informal), then a Lean feasibility check.
- ~00:30 UTC: 1131-1 referee (a) SOUND (open-ref\1131-1\ref.json); referee (b) still running. 1131-2 referee SOUND
  (conditional on Hall deficiency D; not the open statement). 1131-3 = conditional on phase compression T_c; referee running.
  Prior-art agent writing scratchpad\lit1131\REPORT.md: Ghuffy1/erdos-1131-exact-minimum (Lean "minimal value" project),
  palomar-registry PALOMAR-2026-12-15-000057 (106/105 counterexample), Rafik preprints.org 202601.0875 (claims O(1/n) lower bound).
  Do NOT record #1131 as new until that report is in; record outcome either way.
- ~02:30 UTC 12-30: pilot written up in RESULT.md (#1131 blind rediscovery of arXiv:2612.04889; #911 settled on Palomar).
  Full re-fetch of 639 unsolved: 17 Palomar Lean resolutions recorded. Round 2: prior-art-first triage (open/round2/TRIAGE.md)
  picked #1060, #1056, #951, #677; 12 direct attempts running in scratchpad\open\<n>-<k>\ (briefs list known claims, ask for
  progress beyond them). Next: no-note hostile referee per answer that claims something new; a topic-word novelty check on any
  sound claim against TRIAGE.md's sources plus erdosproblemaday.com/erdosproblems.ai; Atlas; commit.
- ~04:00 UTC 12-30: round 2 done and written up (RESULT.md): 11/12 sound; main results of #1056, #677, #951 already
  public; #1060's general barrier and a(11) <= 5.03e41 beyond the record. Round 3 (frontier ratchet) running: 6 attempts
  on #1060 and #1056 in scratchpad\open3\<n>-<lens>\, briefs = round-2 brief + refereed results + novelty report + a lens
  (1 avoid the crowd, 2 import a tool, 3 build the missing ingredient). Next: referee per problem, novelty check, Atlas.
- ~05:35 UTC 12-30: round 3 done and written up (5/6 sound and beyond the frontier; all barriers). Round-4 briefs
  written (scratchpad\open4\<n>-<k>\): constructive only, no barrier target; #1060 aims at unconditional sup f = infinity,
  #1056 at pentads/K >= 6 via duplication chains or counting. Launch after the 05:40 UTC usage reset.
- ~07:00 UTC 12-30: round 4 #1060 refereed (sound x3, none constructive; f(n) = 101 record, exact 2r+1 count). #1056
  round 4: answers 1 (duplication chains: r+2 congruences give a class of 3r+2) and 3 (unsure) in; answer 2 (counting)
  still running; then one referee for the three, Atlas, RESULT.md round-4 section.
- ~18:30 UTC 12-30: operator said yes; #1060 published as result 8 of christmas-2026-result (commit 138dba4, folder
  erdos-1060/: RESULT.md, CHECKS.md, check_records.py, check_barrier.py). Before that: a fresh prior-art check (46 sources,
  none had it; Zenodo refused, DataCite used) and a hostile referee of the write-up (no false statement, 16 fixes made).
  Both reports are in open/round4/1060/. Nothing else published; OEIS A212490 not edited.
