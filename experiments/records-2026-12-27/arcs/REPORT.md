# (n,r)-arcs above the published tables, 27 Dec 2026 (topic `arcs`)

Agent run 03:45-06:45 Toronto in WSL (`~/rec-arcs`, `nice -n 19`, every job under `timeout`). Nothing here is reviewed
by a mathematician. Nothing was committed, posted or published. All my WSL processes were stopped at 06:28.

**Rule breach, stated plainly:** the limit was 2 cores. From 06:05 to 06:28 three of my lanes ran at once (a `div.sh`
that I believed killed had been restarted by `exec` under its full path, which my kill pattern did not match), and
around 04:15 a conic SAT run overlapped the sweep and the repair queue for a few minutes. Neither was intended.

## Results

Four cells above the best lower bound I could find, each with an explicit point list:

| cell | found | best I found in print or online | point list (in `found/`) |
|---|---|---|---|
| m_14(2,23) | **293** | 291, M. Braun, arXiv:1808.02702 = J. Combin. Des. 27 (2019), Table 3 | `q23_r14_n293_R2q23r14n289g00030_s1.txt` |
| m_17(2,23) | **362** | 361, same table | `q23_r17_n362_Da5g00035n361_s5.txt` |
| m_18(2,23) | **388** | 387, same table | `q23_r18_n388_Da6g00035n384_s106.txt` |
| m_17(2,29) | **454** | 453, A. Dospayev, Zenodo record 25132303 (v1.6 of doi:10.5281/zenodo.25010037, 12 Dec 2026), which raised 452 (Daskalov 2024/25, Table 1) | `q29_r17_n454_q29r17n451g00021_s1.txt` |

Equivalently projective codes [293, 3, 279]_23, [362, 3, 345]_23, [388, 3, 370]_23 and [454, 3, 437]_29.

Line spectra (number of lines meeting the arc in k points):
- (293,14): {0: 5, 2: 12, 3: 4, 10: 4, 11: 32, 12: 98, 13: 144, 14: 254}, 553 lines.
- (362,17): {0: 8, 10: 4, 12: 4, 13: 18, 14: 43, 15: 92, 16: 144, 17: 240}, 553 lines.
- (388,18): {0: 7, 13: 3, 14: 15, 15: 37, 16: 81, 17: 168, 18: 242}, 553 lines.
- (454,17): {0: 4, 1: 4, 2: 16, 3: 4, 13: 10, 14: 31, 15: 146, 16: 334, 17: 322}, 871 lines.

Also in `found/`: four (292,14)-arcs (three different spectra), a second (362,17) and a second (454,17) file (same
spectrum as the first in each case, so possibly equivalent). raw/ in WSL holds three more 454s from other starts.
The 292s are superseded by the 293 and are kept only as a record of the search.

**Checks, all PASS on every file in `found/`:**
1. `check_arc.py` (the 25 Dec checker, own field arithmetic, counts every line);
2. `verify_arc2.py`, written today from the definition and sharing no code with (1): normalises points by the last
   non-zero coordinate, builds every line as the point set {P + tQ} u {Q} and checks it equals the solution set of its
   equation, checks q+1 points per line and q+1 lines per point, cross-checks sum k = n(q+1) and sum k(k-1) = n(n-1).
   Its `--selftest` builds 7 corrupted copies (a repeated scalar multiple, an extra point on a full line, one point
   short of the claim, r lowered by one, a point swapped onto a full line, a zero vector, r = 0) and refused all 7 for
   each of the four record files. It refuses to run under `python -O`;
3. `frozen_check.py`: the harness's frozen checker `problems/arcs/checkers/arc.py`, after matching its sha256
   (aa30cfe5...) with the value pinned in the problem files. PASS at the claimed (q, r, n); FAIL at r - 1 for each
   record file, and FAIL at n + 1 for the 293;
4. `domain.py validate` and `domain.py selftest` on harness problem files for the four cells (`spec/`, built by
   `mkspec.py`): "4 valid", and 11 of 11 corrupted copies rejected for each.

What a certificate test shows, exactly: n distinct points of PG(2,q), at most r on each of the q^2+q+1 lines.

### How they were found

All four came the same way: a prescribed collineation group, a tabu-search union of point orbits a few points short
of the table (no exact phase), then point-level repair (`repair2`: swap tabu on the number of over-full lines,
restart from the symmetric start every 0.5 s, target raised by one after each success; `repair3` adds "line
sacrifice": at a restart, forbid the points of up to 4 of the 30 least-used lines).

- (293,14), q = 23: subgroup of order 12 of the conic stabiliser PGL(2,23) (`prob23/g00030`, 61 orbits), tabu seed 2,
  289 points; repair2 reached 292 after 410 iterations and 293 after 0.08 s. Seed 1 of the same group had given a
  different 289 that repaired to 292 four times but never to 293.
- (362,17), q = 23: subgroup of order 8 of PGL(2,23) (`prob23/g00035`, 85 orbits), tabu seed 5, 361 points (= table);
  repair2 (1.2 s) and repair3 (0.6 s) both reached 362.
- (388,18), q = 23: the same group of order 8 (`g00035`), tabu seed 6, 384 points (3 below the table); only repair3
  moved it (384 -> 386 -> 387 -> 388 in 10.4 s); repair2 from the same start ended with 8 over-full lines.
- (454,17), q = 29: subgroup of order 28 of PGL(2,29) (`prob29s/g00021`, 49 orbits), first tabu seed, 451 points;
  repair2 (1.6 s) and repair3 (5.8 s) both reached 454. A second group (`g00026`, order 14) also reached 454.
- Every push one point further (60 s per variant from each record file) stalled at one or two over-full lines.

## What I tried, in order (q = 23 unless said otherwise)

| stage | what | outcome |
|---|---|---|
| prior art | Ball (q <= 19, read 25 Dec, not re-read today), Braun 2019 Table 3, Braun 2021 update, Daskalov 2024/25 (q = 29, 31), Daskalov-Metodieva 2011 abstract, Dospayev Zenodo (all versions) + GitHub, Zenodo record 25340682 | q = 23 and q = 29 rows assembled by hand (PLAN.md, `tools/table.txt`) |
| orbit sweep, 42 groups (groups.py, order <= 60) | exact (<= 60 orbits) or tabu, all r | closed values 24, 254, 277 reproduced; table reached at r = 4, 6, 7, 8, 9, 11, 21, 22; 1-6 short elsewhere |
| orbit sweep, 30 structured groups (`mkgroups2.py`: conic-stabiliser subgroups, Singer subgroups with the Frobenius normaliser, monomial groups; orders 4-553) | same | only r = 5 improved (79 = table, Singer 79:3); the big groups are weak |
| repair campaign | about 400 jobs of 12 s (repair2 two seeds, repair3 one seed) from every orbit union within 3-4 of the table; 835 repair jobs over the whole run, all lanes | r = 14: 292 (04:16), then 293 (04:37) from a reseeded start |
| conic SAT (CaDiCaL) | internal points + conic forced (the closed (277,13)), plus external points with at most 1 per secant, 2 per passant, 13 per tangent, r = 14..18 | r = 14: SAT at 290 and 291 in 0.3 s, undecided at 292 (killed by the outer 200 s timeout; the script's own 60 s alarm never fired, STUCK 7); r = 15..18 undecided at table+1 (killed after 100 s each). The record arcs are not of this shape (table below) |
| conic MaxSAT (RC2) | same model, optimisation | right at q = 7 (15 = m_3(2,7)), too slow from q = 11 |
| q = 29 sweep | 40 structured groups, all open r | table reached by orbits alone at r = 8, 9, 12, 14, 19, 20 |
| q = 29 repair (20 s) | every union within 3 of the table | **r = 17: 454** (05:01); none of the table-level starts moved (closest r = 13, one over-full line) |
| exact LNS (`lns_sat.py`, Glucose 4) | keep most of the 293 by assumptions, re-choose the rest exactly, target 294 | at least 49 calls in about 17 min: 9 UNSAT (each proves that no 294-arc contains the kept part; they came from the smallest neighbourhoods, about 20-40 freed points), 40 undecided in 20 or 50 s; no 294. Stopped at 05:29 to give the core back to seed diversity |
| seed diversity (`div.sh`, `divq.sh`) | tabu seeds 4-8 on 11 groups near the winners at q = 23, then seeds 61-67 on the four groups of order 6-8; seeds 2-7 on 12 groups at q = 29; repair of every union within 4 of the table | **(362,17)** (05:41, seed 5) and **(388,18)** (05:59, seed 6), both from the order-8 group `g00035`; more 292s and 454s; nothing better than the four records |

Conic classes of the (292,14)-arcs (C = conic, 24 points; I = internal points, 253; E = external points, 276):

| file | n | I | C | E |
|---|---|---|---|---|
| q23_r14_n292_q23r14n289g00030_s1 | 292 | 135 | 1 | 156 |
| q23_r14_n292_q23r14n289g00030_s2 | 292 | 133 | 2 | 157 |
| q23_r14_n292_q23r14n289g00030_s13 | 292 | 135 | 2 | 155 |
| q23_r14_n292_q23r14n289g00032_s13 | 292 | 135 | 12 | 145 |

The record arcs are far from "I u C plus external points": the SAT model was the wrong family for r = 14.

Closest misses at the end (one over-full line at table+1, i.e. the repair could place table+1 points with a single line
holding r+1): q = 23 at r = 9, 10, 15, 16, 20, 21, 22; q = 29 at r = 13 and 14. Those are the cells I would try next.

## Prior art searched, last at about 05:05-05:15 (the r = 17 and r = 18 cells of q = 23 rest on the same sources)

For each of the four cells, nothing above the value in the "best" column was found in:
- Braun 2019 (arXiv:1808.02702, Table 3) and Braun 2021 (arXiv:2106.05908, which changes only q = 16, 25, 27, 29, 31);
- Daskalov 2024/25 (JACODESMATH 11(2), 93-104), Tables 1-2 and new arcs for q = 29, 31 (its q = 29, r = 17 value is 452);
- Dospayev's Zenodo concept 10.5281/zenodo.25010037, all 7 versions (latest 1.6 = record 25132303, 12 Dec 2026: for
  q = 23 only the (195,10)-arc; for q = 29 the (453,17)-arc, stated as improving 452) and his GitHub repository (last
  push 13 Dec 2026);
- Zenodo searches `"(n,r)-arcs"`, `"(n, r)-arcs"`, `arcs AND "PG(2,23)"`, `"projective plane" AND arcs AND "lower bounds"`,
  `"Griesmer" AND "GF(23)"`, `"m_r(2,q)"`, `title:arcs AND title:"projective"` (every hit read; 3 records about arcs in
  PG(2,q), the third being record 25340682, (218,9) in PG(2,31));
- arXiv searches `"(n,r)-arcs"`, `arcs projective plane bounds`, `"PG(2,23)"`, `Griesmer codes dimension three` (titles
  of every 2024-2026 hit read; none is an arc table);
- a web search for new arcs in PG(2,23) (only Daskalov-Metodieva 2011, whose q = 23 values predate Braun 2019).

Not searched: Google Scholar's citing lists, MinT, anything behind a paywall, and a search for PG(2,29) as such outside
Zenodo and Dospayev's files. OpenAlex refused anonymous search under load (429 with a retry time); one retry after the
named wait returned noise. Ball's page stops at q = 19 and is not relevant to these cells.

## Harness problem files

`spec/pg2-23-14.json`, `spec/pg2-23-17.json`, `spec/pg2-23-18.json`, `spec/pg2-29-17.json`, with `spec/checkers/arc.py` (byte copy of the frozen
checker), `spec/artifacts/conic-<q>*.json` (self-test objects: a conic, and three corrupted copies) and
`spec/found/pg2-<q>-<r>-<n>.json` (the arcs as JSON). `python3 domain.py validate` passes all four, and `domain.py
selftest` with each arc rejects 11 of 11 corrupted copies. The statements carry no personal name; the source field
cites the publication. The main session can copy `spec/` into `problems/arcs/` if it wants the cells tracked; I wrote
nothing outside my folder.

## Predictions (PLAN.md, written before any run) against outcomes

- "P(at least one q = 23 entry beaten) = 45%": three q = 23 entries beaten (r = 14 by 2, r = 17 and r = 18 by 1).
- Per entry I had given r = 14, 17 and 18 10% each, the same as r = 15, 16; the mid-range r did best, as guessed, but
  nothing singled out these three.
- "Expected about 1.2 entries" at q = 23: 3.
- "Sweep reproduces closed values 24 and one of 254/277: 80%": all three reproduced.
- "q = 29/31 not reached: 70%": wrong. q = 29 was reached and gave a third result; q = 31 was not reached.

## Files

- `found/`: point lists and `.check` outputs (check_arc.py + verify_arc2.py).
- Checkers: `verify_arc2.py` (independent), `frozen_check.py` (the hash-pinned harness checker), `mkspec.py`.
- Search: `mkgroups2.py`, `repair3.c`, `conic_sat.py`, `conic_maxsat.py`, `lns_sat.py`, `reseed.sh`, `div.sh`,
  `divq.sh`, `q29lane.sh`; `tools/` has copies of the campaign scripts (`job.sh`, `runq.sh`, `mkjobs.py`, `status.py`,
  `table.txt`, `repair2.c`, `orbsolve3.c`, ...).
- `PLAN.md` (targets and probabilities before running), `STUCK.md`.
- WSL `~/rec-arcs` keeps the logs (`campaign.log`, `found.log`, `sweep23*.log`, `sweep29.log`, `div.log`, `div29.log`,
  `lns/`) and every orbit solution.
