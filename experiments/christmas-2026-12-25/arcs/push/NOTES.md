# push: more (n,r)-arcs above S. Ball's table by "exact symmetric optimum, then leave the symmetry"

Work folder in WSL: `~/arcsP` (sources copied from the colleague's `~/arcsC`; the colleague's files are untouched).
Repository copies of my programs and results: this folder (`arcs/push/`), found arcs in `found/`.

## Table as read at 17:23 Toronto, 25 Dec 2026 (page signed 14 December 2026)

Read once (one request, after two redirects to http://web.mat.upc.edu/simeon.michael.ball/codebounds.html).
The page covers q = 3,4,5,7,8,9,11,13,16,17,19 only; there is no table for q >= 23, so q >= 23 is skipped.
Open entries (lower-upper):

| q | open entries r: lower-upper |
|---|---|
| 11 | 5: 43-45, 9: 89-90, 10: 100-102 |
| 13 | 4: 38-40, 5: 49-53, 6: 64-66, 10: 118-119, 11: 132-133, 12: 145-147 |
| 16 | 6: 78-82, 7: 93-97, 9: 129-130, 10: 144-148, 11: 159-164, 12: 180-181, 13: 195-199, 14: 210-214 |
| 17 | 3: 28-33, 4: 48-52, 5: 61-69, 6: 79-86, 7: 95-103, 8: 114-120, 11: 167-171, 12: 185-189, 13: 205-207, 14: 221-225, 15: 239-243, 16: 256-261 |
| 19 | 3: 31-39, 4: 52-58, 5: 68-77, 6: 87-96, 7: 105-115, 8: 126-134, 9: 147-153, 12: 204-210 (colleague: 205), 13: 225-230, 14: 244-250, 15: 267-270, 16: 286-290, 17: 305-310, 18: 325-330 |

Closed entries usable for calibration: q=11 r=2..4,6,7,8; q=13 r=2,3,7,8,9; q=17 r=2,9,10; q=19 r=2,10,11; q=16 r=2..5,8,15.

## Prediction (written 17:25, before the first run)

- Expected number of entries beaten in this session (beyond the colleague's (205,12) in PG(2,19)): **1** (mean ~1.2).
  P(at least one) = 50%.
- Most likely, in this order: q=19 r=17 (306; the colleague's repair already reached one overloaded line), q=19 r=16 or r=18
  (symmetric optimum table-1, repair reached 2-3 overloaded lines), a q=17 entry with large r (12..16), q=19 r=12 -> 206.
- q=11 and q=13: 0 entries (small, heavily searched planes, gaps of 1-2; prescribed-group searches have covered them).
- Small r (r <= 8) at any q: 0 entries; the colleague's repair was far off there (8-19 overloaded lines).
- Repair improvement: dynamic line weights will re-find table values from table-1 starts clearly more often than the plain
  swap tabu (I expect >= 2x the success rate on the calibration set).

## Run log

(times Toronto; each entry: what, inputs, outcome)
- 17:24 groups.py for q=17,13,11 (orders 2..60, seed 1): 63, 83, 54 orbit problems (`~/arcsP/prob{17,13,11}`).
- 17:40 `repair2.c` written (any q <= 32; options: line weights PAWS-style, plateau probability, smoothing, kick from best,
  stop at first success). Calibration set `calib.sh` (q=19, starts = colleague's orbit optima below the target, 5 s per run,
  2 seeds, 42 runs): r=3 30->31, r=12 204->205, r=7 103->105, r=9 145->147, r=17 303->305, r=14 242->244.
  | config | found | r=3 | r=12 | r=7 | r=9 | r=17 | r=14 |
  |---|---|---|---|---|---|---|---|
  | colleague's repair (plain swap tabu, kick 3 random swaps) | 9/42 | 0/8 | 4/8 (0.0-0.7 s) | 0/8 | 1/8 | 4/4 | 0/6 |
  | repair2 w=0 (swap tabu, aspiration, kick from best) | 10/42 | 1/8 | 4/8 (0.4-1.3 s) | 0/8 | 0/8 | 4/4 | 1/6 |
  | repair2 w=1 pflat=0.5 smooth=10 (line weights) | 6/42 | 0/8 | 1/8 | 0/8 | 0/8 | 4/4 | 1/6 |
  An earlier probe (r=12 from the A4 204, 20 s, 4 seeds): weights 0/4 (best V=3); the colleague's repair 2/4, both within 0.5 s.
  **Line weights hurt here.** Successes come in the first second or never: the solution sits next to the symmetric start,
  and a long walk leaves it. So the next change is restarts from the symmetric start (rsec option).
  The 171->172 (r=10) and 304->305 (r=17) starts are trivial (a free point exists), so they were dropped from the set.
- 18:12 Zenodo record 10.5281/zenodo.25010037 v1.6 (metadata read once): for q=17 it has only m_8(2,17) >= 115.
  So a q=17 gain must also beat 115 at r=8; all other q=17 entries compare with Ball's table.
- WSL restarted at 17:25, 17:51, 18:15 and 18:40 (all processes lost); sweeps are now resumable (skip groups already in the log).
- 18:50 restart option `rsec` (every rsec seconds: back to the symmetric start, weights and tabu reset, re-add points):
  | config | found | r=3 | r=12 | r=7 | r=9 | r=17 | r=14 |
  |---|---|---|---|---|---|---|---|
  | w=0, restart every 0.5 s | **16/42** | 2/8 | 6/8 (0.2-1.3 s) | 0/8 | 0/8 | 4/4 | 4/6 |
  | w=0, restart every 1.0 s | 14/42 | 0/8 | 6/8 | 0/8 | 0/8 | 4/4 | 4/6 |
  | w=0, restart every 0.2 s | 14/42 | 0/8 | 6/8 | 0/8 | 0/8 | 4/4 | 4/6 |
  Restarts from the symmetric start raise the success rate from 9-10/42 to 14-16/42; the +2 cases (r=7, r=9) stay at 0.
  Chosen for the campaign: w=0, rsec=0.5.
- 18:52 campaign A launched (`jobsA.txt`, 454 jobs): every colleague orbit solution of an open q=19 / q=16 entry with
  n >= table-3 (196 q=19, 258 q=16 starts), target table+1, 12 s each, restart every 0.5 s, 3 threads; log `~/arcsP/campaign.log`,
  any arc above the table converted + checked + copied to `found/` inside `job.sh`.
- 18:48 q=17 sweep (groups g00000-g00049 done, exact): best orbit unions vs table (Zenodo for r=8):
  r=3 27/28, r=4 48/48, r=5 61/61, r=6 78/79, r=7 94/95, r=8 114/115(Zenodo; table 114), r=9 137/137 (closed),
  r=10 154/154 (closed), r=11 166/167, r=12 182/185 (tabu), r=13 204/205, r=14 219/221, r=15 238/239, r=16 256/256.
  Table values reproduced for r = 4, 5, 9, 10, 16 (and 114 at r=8).
- Tools added: `orbsolve4.c` (orbsolve3 + collect pass: up to K maximal orbit unions within `slack` of the exact optimum,
  each written as a separate start), `mkcollect.py`/`collect.sh` (restartable), `features.py` (per start: full lines,
  outside points on 0/1/2 full lines, group order, success), `check16.py` (second PG(2,16) checker: exp/log field
  tables, lines from pairs of arc points; shares no code with check_arc.py; tested PASS/FAIL on the (120,8) and (210,14) arcs).
- First campaign-A observation: the 19 (78,6)-arcs of PG(2,16) from 19 different groups all have 195 full lines and every
  outside point on >= 3 full lines (f0=f1=f2=0); repair from them fails (best V=2 at 79).
- 18:56-18:57 campaign A re-found (205,12)-arcs in PG(2,19) from FOUR different orbit optima: the 204-optima of g00055 (A4),
  g00035 and g00066, and the 203-optimum of g00067 (a deficit-2 start). All four pass check_arc.py and check_independent.py.
  Secant distributions (projective invariants) differ, so these are 4 pairwise inequivalent (205,12)-arcs;
  the g00066 one has the same distribution as the colleague's arc ({0:2,1:3,2:11,3:1,9:21,10:65,11:103,12:175}):
  | start | 0 | 1 | 2 | 3 | 8 | 9 | 10 | 11 | 12 |
  |---|---|---|---|---|---|---|---|---|---|
  | g00055 (204) | 4 | | 9 | 4 | 2 | 21 | 68 | 91 | 182 |
  | g00035 (204) | 4 | | 9 | 4 | 1 | 25 | 62 | 95 | 181 |
  | g00066 (204) | 2 | 3 | 11 | 1 | | 21 | 65 | 103 | 175 |
  | g00067 (203) | 4 | | 9 | 4 | | 31 | 50 | 105 | 178 |
  None reached 206 within the 12 s runs. Same entry as the colleague's, so no new entry (205 above the table as read at 17:23).
- 19:00 q=17 sweep finished (63 groups). Best orbit unions now equal the table for every open r except r=11 (166/167) and
  r=12 (184/185); r=3 28 (order 3, tabu), r=6 79 and r=13 205 (order 6, tabu), r=7 95, r=12 184, r=15 239 (order 8, tabu),
  r=14 221 (order 4, tabu), r=16 256 (order 48, exact), r=8 114 (Zenodo has 115).
- 19:00 campaign A stopped after 231 of 454 jobs; the rest deduplicated (`dedupe.py`: at most 2 starts per
  (q, r, n, secant distribution), since many groups give the same arc), leaving 226 jobs. Queue now: `jobs206.txt`
  (push the five 205-arcs to 206, 60 s, restart every 0.5 s or 3 s, 2 seeds), then q=17 (109 deduplicated starts with
  n >= table-3), then the rest of campaign A.
- Campaign A, first 231 jobs: closest misses (best V = overload excess at table+1): q19 r=14 244->245 V=1, r=17 304/305->306 V=1,
  q16 r=9 129->130 V=1 (130 is the upper bound), q19 r=16 285->287 V=2, r=18 324->326 V=2, q16 r=7 93->94 V=2.
- 19:01-19:08 push to (206,12): 20 runs (five 205-arcs: my four + the colleague's; 60 s each; restart every 0.5 s or 3 s;
  2 seeds): every run ends with best V = 1 (one line with 13 points). No 206.
- 19:08 queue: q=17 starts then rest of campaign A on 2 threads; 1 thread: point-level LNS (`trivprob.py` makes a
  trivial-group orbit problem; orbsolve3's LNS frees 60 points, half of them on one line, and solves the rest exactly,
  with sideways moves) from the g00055 205-arc toward 206, 240 s.
- **19:10 (222,14)-arc in PG(2,17)** — above the table as read at 17:23 (Ball: 221-225) and not in the Zenodo set
  (which has only r=8 for q=17). Start: the 221-point orbit union of g00057 (order 4, subgroup of the conic stabiliser
  PGL(2,17); tabu, not exact), repair2 with restarts every 0.5 s found 222 after 2.1 s (17,796 swaps).
  File `found/q17_r14_n222_q17r14n221g00057_s1.txt`. check_arc.py: PASS, n=222, max 14 on a line, secant distribution
  {0:4, 8:1, 9:2, 10:7, 11:12, 12:43, 13:80, 14:158}. check_independent.py: PASS (same distribution, sum checks True,
  largest line from pairs 14). The other r=14 start (g00055, 221) failed in its 12 s (V=1).
- 19:12 point-level LNS from the g00055 205-arc (240 s, 81 LNS sub-solves of up to 3e5 nodes): stays at 205. No 206.
- 19:13 push from the (222,14)-arc to 223 (3 x 60 s) and 5 more seeds x 30 s on each r=14 221-start: queued on 1 thread.
- q=17 repair so far (12 s per start, deficit-0 starts): best V=1 (one excess point) at r=3 (29), r=5 (62), r=13 (206),
  r=15 (240) and on all 17 deduplicated r=16 starts (257); V=2-3 at r=6 (80 from 79), r=7 (96); V=6-9 at r=4, r=6 from 78.
- 19:15 q=13 sweep (83 groups) matches the table for every r = 2..12 (closed r=2,3,7,8,9 reproduced; open r=4,5,6,10,11,12
  equal to the table, nothing above). Queue rebuilt: q=17 rest, then q=13 (83 deduplicated starts), then rest of A, 2 threads.
  After the q=11 sweep: extra tabu seeds on the 30 q=17 groups of order <= 16 (`reseed.sh`) for more starts.
- 19:15 a second (222,14)-arc in PG(2,17), from the 220-point tabu union of g00058 (order 3, cyclic) — a deficit-2 start.
  Both checkers PASS; same secant distribution as the first (possibly equivalent). `found/q17_r14_n222_q17r14n220g00058_s1.txt`.
- Push to (223,14): 2 x 60 s from the 222-arc so far, best V=2.
- **19:17 (168,11)-arc in PG(2,17)** — above the table as read at 17:23 (Ball: 167-171), not in the Zenodo set.
  Start: the 165-point tabu union of g00057 (order 4, subgroup of PGL(2,17) on the conic) — deficit 2, target 168 directly
  (3 points added, then swaps; 89,932 swaps, 6.3 s). File `found/q17_r11_n168_q17r11n165g00057_s1.txt`.
  check_arc.py PASS: n=168, max 11 on a line, secant distribution {0:3, 2:8, 3:4, 7:2, 8:15, 9:51, 10:61, 11:163};
  check_independent.py PASS (same distribution, sum checks True, largest line from pairs 11).
  Other r=11 starts: 166 (g00045, g00048, g00054) V=4-5; 165 (g00051) V=1.
- 19:16-19:18 more (222,14)-arcs from g00057 (seeds 2, 3), g00055 (221-start, seeds 2, 3) and g00045 (219-start, order 12,
  deficit 3). All pass both checkers, all with the same secant distribution {0:4, 8:1, 9:2, 10:7, 11:12, 12:43, 13:80, 14:158}.
- 19:21 push (222,14) -> 223: 3 x 60 s, best V=2. 10 more runs from the 221-starts (seeds 2-6, 30 s) all gave 222 again.
- 19:25 first feature table (`~/arcsP/features.txt`, all starts run so far). Success by entry (starts with a success / starts):
  q19 r=12 4/5, q17 r=14 5/5 (incl. deficit-3 starts 218 and 219 -> 222), q17 r=11 1/5; every other entry 0
  (q19: 0/91 over 13 entries, q16: 0/149 over 8 entries, q17: 0/99 over 10 entries, q13: 0/17).
  The start features do not separate successes from failures: successful starts have 118-159 full lines and
  f0 = f1 = 0 in most cases (no outside point that is free or on only one full line), exactly like failed starts.
  **Success is a property of the entry, not of the start**: where it works, nearly every start of the entry works
  (also deficit 2-3 starts and starts from groups of order 3, 4, 6, 8, 12, 16, 24); where it fails, all starts fail.
- 19:29 q=11 sweep (54 groups) reproduces every table value r = 2..10 (open r=5 43, r=9 89, r=10 100 equal to the table;
  nothing above). Queue C (2 threads): rest of q=17, q=13, q=11 (41 deduplicated starts), then the rest of campaign A.
  Third thread: push from the (168,11)-arc to 169 + more seeds on the 165-starts, then reruns (40 s, 2 new seeds) of every
  start whose run ended at V=1 (102 jobs, q=17 first). Fourth thread: `reseed.sh` (2 more tabu seeds on the 30 q=17 groups
  of order <= 16, r = 3, 5, 11-16).
- 19:24-19:27 six more (168,11)-arcs (g00057 seeds 2-5, g00051 seeds 3-4; both 165-starts, order 4 and 8 conic subgroups);
  all 7 have the same secant distribution. Push 168 -> 169: 3 x 45 s from the 168-arc + 8 runs from 165-starts, best V=2.
- 19:38 q=13: all 83 deduplicated starts (n >= table-3, every open r) failed (no 39/50/65/119/133/146).
- 19:40 reseed seed 2 gave 50 new deduplicated q=17 starts; queued with targets table+1 (r=11: 169, r=14: 223; job.sh now
  counts only 169/223 as new for these two r).
- 19:39 the computer restarted (all runs lost; files kept). Before that: q=11 repair (41 starts) found nothing;
  near-miss reruns (40 s, 2 new seeds) at q=17 r=13 and r=15 stayed at V=1; r=14 reruns gave 222 again.
  Partial symmetry (`liftjob.sh`: cyclic subgroups of the order-48 group g00001, q=17 r=16, orders 2-4, 83-163 orbits,
  tabu from the 256-optimum): no subgroup gives 257 (25 subgroups). lift.py builds only cyclic subgroups, so subgroups
  of order 6-24 were not tried.
- 20:17 restarted as asked: q=17 r=11 (target 169), 12 (186), 14 (223), 15 (240) and q=16 r=7 (94), r=9 (130);
  134 jobs (deduplicated starts n >= table-4 from sol17, the reseeded sol17s2/s3, the colleague's sol16, plus pushes from
  the found 168- and 222-arcs), 30 s each, seeds 21 and 22, restart every 0.5 s, 4 threads.
- 20:25 invariants (`invariants.py`: secant distribution + multiset of point types, i.e. the sorted secant sizes through
  each arc point). Different invariants prove inequivalence; equal ones do not prove equivalence.
  - q=19 r=12, n=205: my 4 arcs and the colleague's have 5 different invariants -> **5 pairwise inequivalent (205,12)-arcs**
    (the g00066 arc shares the colleague's secant distribution but not its point types).
  - q=17 r=11, n=168: all 8 arcs have one invariant (>= 1 class; probably one arc).
  - q=17 r=14, n=222: all 14 arcs have one invariant (>= 1 class; probably one arc).
- 20:27 all 26 arcs in `found/` re-checked: check_arc.py PASS and check_independent.py PASS for every one (`found_checks.txt`).
- 20:33 the requested queue (134 jobs) finished with no gain: q=17 r=11 best V=2 at 169, r=12 V=2 at 186, r=14 V=2 at 223,
  r=15 V=1 at 240 (all 30 runs), q=16 r=7 V=2 at 94, r=9 V=1 at 130 (= the upper bound).
- 20:36 last batch: 34 starts that ended at V=1 (q=17 r=3, 5, 13, 16; q=19 r=14, 17), 55 s, restart every 2 s.

## Summary (written 20:40; tables as read at 17:23 Toronto, Ball's page dated 14 Dec 2026; Zenodo 10.5281/zenodo.25010037 v1.6 for q=17)

| q | r | table | ours | inequivalent arcs (by invariants) | starts that worked (group order) | checkers |
|---|---|---|---|---|---|---|
| 17 | 11 | 167-171 | **168** | >= 1 (8 arcs, one invariant) | 165-point tabu unions of g00057 (4) and g00051 (8), subgroups of PGL(2,17) on a conic | check_arc + check_independent PASS (8/8) |
| 17 | 14 | 221-225 | **222** | >= 1 (14 arcs, one invariant) | 218-221-point unions of g00057 (4), g00055 (4), g00058 (3, cyclic), g00045 (12), g00031 (16) | both PASS (14/14) |
| 19 | 12 | 204-210 | 205 (colleague's entry) | **5** with the colleague's (4 new ones here) | 204-optima of g00055 (A4, 12), g00035 (24), g00066 (8); 203-optimum of g00067 (6) | both PASS (4/4) |

Not improved (best orbit union = table, repair failed): q=11 all 3 open entries, q=13 all 6, q=16 all 8 (r=9 and r=7 one
or two excess points short), q=17 r=3, 4, 5, 6, 7, 8, 12, 13, 15, 16, q=19 all except r=12.
Prediction check: I predicted 1 new entry (q=19 r=17 most likely, q=17 large r possible, q=11/13 none). Outcome: 2 new
entries, both at q=17 (r=11, r=14); q=19 r=17 and the other q=19 guesses failed; q=11/13 none, as predicted. The repair
improvement prediction (line weights >= 2x) was wrong: weights halved the success rate; restarts gave +50-60%.

What improved the repair: restarting from the symmetric start every 0.5 s (calibration 16/42 vs 9-10/42); line weights
(PAWS breakout) made it worse (6/42); point-level LNS with exact sub-solves and cyclic-subgroup (partial symmetry) tabu
found nothing extra. Using MANY starts mattered more than the search itself: tabu (non-exact) unions of small groups
(orders 3-8) and deficit 2-3 starts produced the q=17 gains.

What the successes have in common: success is a property of the entry, not of the start. In the three entries that moved,
almost every start moved (q19 r=12 4/5, q17 r=14 5/5 incl. 218->222, q17 r=11 2/5); in the other 40 open entries no start moved (several hundred deduplicated starts, 12-60 s each).
Start features (number of full lines, outside points on 0/1/2 full lines, group order) do not separate them. The arcs found
have a few very short secants (q19 r12: 2-4 empty lines plus 9-11 lines with 2-3 points; q17 r11: 3 empty + 12 lines with
2-3 points; q17 r14: 4 empty lines), i.e. the extra point is paid for by concentrating the deficit on a few lines.
- 20:42 last batch done: all 34 runs end at V=1 (q=17 r=3, 5, 13, 16; q=19 r=14, 17). No gain.
  No process of mine is left running in WSL (checked 20:42). Logs copied to `logs/` (campaign.log with NUL bytes from the
  reboot stripped).
