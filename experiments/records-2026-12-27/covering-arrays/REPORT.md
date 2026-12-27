# Covering arrays: attempt on the best-known tables (27 Dec 2026)

**Result: no record.** Every array built here is valid (independent checker), but none beats the best-known size once
the newest table, Smolen's ca-tools table, is consulted. One array, CA(313; 3, 32, 5), beats both the Colbourn-derived
table (349) and the published RMScopies construction (324). ca-tools has had CA(290; 3, 32, 5) since 30 Nov 2026.
No result here has been reviewed by a mathematician.

Wall time was about 2 h 25 min, from 03:41 to 06:05 by the WSL clock. I used at most 2 cores at nice 19 on a 4-core WSL VM
whose load was 6 to 7 from other agents, so my jobs ran at roughly half a core each.

## Where the tables are (this cost the most time)

| Source | Status on 27 Dec 2026 | Used |
|---|---|---|
| Colbourn, `public.asu.edu/~ccolbou/src/tabby/catable.html` | Behind an ASU Cloudflare Access login (HTTP 302 to SSO). Auto mode refused archive copies and mirrors as unauthorized access. | No |
| covering-arrays.org (Wagner and Simos, successor of Colbourn's tables, "includes the latest release of Colbourn's tables") | Public. Each page carries its rows as embedded JSON. | Yes: `tables/best_known_2026-12-27.json` (t = 2..4, v = 2..8), `tables/fetch_tables.py` |
| ca-tools / coveringarraytools.org (C. Smolen, GitHub `chrispbsmolen/ca-tools`, Zenodo doi:10.5281/zenodo.24168008) | Public. 20,080 entries, open submissions, many AI-assisted, very active in Nov and Dec 2026. Far ahead of covering-arrays.org on every entry I checked. | Found only after the main search. Filtered copy: `tables/catools_t3_v3-8_k120.csv` (t = 3, v in {3,4,5,7,8}, k <= 120) |

I found covering-arrays.org through the reference list of arXiv:2612.15106. I found ca-tools through a Zenodo search for
"covering array", whose newest hits are ca-tools pull-request deposits. **The table to beat in December 2026 is ca-tools,
not Colbourn's.**

## Step 0: the harness's Test B2 programs against the table

All 20 proposer programs (`h-covarray-*-answer.txt`, ideas i1 to i12 of both arms) ran on 10 held-out-size instances, each
under a 10 s limit. Test B2 allowed 2 s. Every returned array went through an independent pair check. Script:
`step0/extract_run.py`. Raw results: `step0/results.json`.

| k | v | best program N | program | covering-arrays.org N | gap |
|---|---|---|---|---|---|
| 80 | 3 | 23 | g-r2-i5 | 21 | +2 (10%) |
| 150 | 3 | 25 | g-r2-i8 | 24 | +1 (4%) |
| 60 | 4 | 37 | g-r2-i5 | 36 | +1 (3%) |
| 110 | 4 | 42 | both-r1-i4 | 40 | +2 (5%) |
| 45 | 5 | 53 | g-r3-i9 | 50 | +3 (6%) |
| 90 | 5 | 61 | g-r2-i5 | 60 | +1 (2%) |
| 40 | 6 | 76 | g-r3-i9 | 73 | +3 (4%) |
| 70 | 6 | 91 | both-r1-i1 | 79 | +12 (15%) |
| 35 | 7 | 91 | both-r1-i1 | 91 | tie |
| 60 | 7 | 91 | both-r1-i4 | 91 | tie |

The programs were closer than "far from the table" predicted. They were within 1 to 3 rows on 7 of 10 instances. They tied
twice, at v = 7, where the table's entry is itself a product construction. They beat nothing. This is against
covering-arrays.org. ca-tools may be lower still at strength 2; I did not check it there.

## The real attempt, in order

1. **Choice of targets.** I read the covering-arrays.org tables for t = 3, 4 and v = 2..8, and looked for sources that are
   generic constructions and for jumps in N between neighbouring k. Targets, with probabilities written at the time:
   - (a) v = 3, k = 17..20 (58, 59), by an S3 "partition-type starter" with m = 9 (N = 6m + 3 = 57). P = 0.15.
   - (b) v = 4, k = 19..23 (127, 136, 152), by an S4 starter (N = 24m + 4). P = 0.1.
   - (c) the jumps right after the Raaphorst-Moura-Stevens (RMS) arrays CA(2q^3 - 1; 3, q^2+q+1, q): v = 5 from 249 to 349
     at k = 32, v = 7 from 685 to 973 at k = 58, v = 8 from 1023 to 1447 at k = 74. P = 0.3 against the table I could see.
2. **Starters (SAT, pysat CaDiCaL).** `search/s3starter_sat.py` is the general m x k starter, under the symmetry breaking
   "column 0 all zero, column 1 in {0,1}, rows sorted". It reproduces m = 7, k = 14 (1 s) and m = 8, k = 16 (7 s), which
   are the table's 45 and 51. `search/cyc_starter.py` adds a prescribed Z_n automorphism with fixed rows and columns.
   - v = 3, m = 9 (N = 57), k >= 17: every cyclic variant tried was UNSAT in at most 6 s (11 variants, `search/batch_cyc.sh`).
     The general m = 9, k = 17 instance was undecided after about 11 min.
   - v = 4, m = 5, k = 19: UNSAT (0.4 s). m = 6, k = 23: UNSAT (436 s).
   - v = 6 (PGL(2,5) starter), m = 5, k = 19: UNSAT (0.3 s).
   - These UNSATs hold under the symmetry breaking above, which is valid for any 2-transitive group acting per row. They
     have no DRAT certificate, so they are solver verdicts only.
   - ca-tools has since listed CA(54; 3, 18, 3) (21 Dec) and CA(63; 3, 21, 3) from a Z_3 starter with a constant column.
     So target (a) was beaten by another structure before I started.
3. **RMS extension (the one that worked, but too late to count).**
   - `search/rms.py` rebuilds an RMS-shaped array from two m-sequence blocks with a multiplier found by search. CA(127; 3, 21, 4),
     CA(249; 3, 31, 5) and CA(685; 3, 57, 7) pass the checker.
   - `search/extls.c` is a focused local search. It adds one column and e rows to a fixed base, and after each success it drops
     the extra row with the fewest uniquely covered items, then repairs.
     - From a spliced initial column (`search/splice.py`) it found CA(339; 3, 32, 5) in 4 s, which beats the 349 of
       covering-arrays.org.
     - The prior-art search then found the R package CAs, function `RMScopies` (m > 0 part by M. Bergeron "with Claude", 2026):
       CA(324; 3, 32, 5) and CA(325; 3, 33..36, 5).
   - `search/rmscopies.py` and `search/rmscopies_m.py` re-implement RMScopies for prime q from its documentation and R source.
     CA(324; 3, 32, 5), CA(325; 3, 34, 5) and CA(930; 3, 58, 7) pass the checker.
   - Row-deletion descent from RMScopies(5, 1) gave **CA(313; 3, 32, 5)** in 184 s: 11 fewer rows than RMScopies and 36 fewer
     than covering-arrays.org. Certificate: `arrays/CA_313_3_32_5.txt`.
   - The second prior-art search, ca-tools, has CA(290; 3, 32, 5), "tabu_general.c ... postop", entered 30 Nov 2026, and
     CA(323; 3, 32, 5) since 1 Nov. **So 313 is not a record.**
   - The same descent from RMScopies(7, 1) (930) did not remove a single row in about 20 min of contended CPU. ca-tools has
     CA(845; 3, 58, 7), from a GPU polish.
   - Extending RMScopies(7, 7) to k = 65 against ca-tools' 980. My re-implementation of RMScopies(7, 7) passes the checker:
     CA(931; 3, 64, 7), all 41,664 triples. My own extra layer of 49 rows for the 65th column started at 12,380 uncovered
     items and was at 8,051 when I stopped it after 150 s. This is a negative result, not a measured bound.
4. **What remained unbeaten in ca-tools for the entries I looked at.** At t = 3, v = 6, k = 20 is 620 (CITED, Chateauneuf-Kreher
   doubling) against 596 at k = 19, a jump of 24 that an "add a column" search could close. I had no base CA(<620; 3, 19, 6)
   that I could build myself in the time left. I did not fetch ca-tools' array files: that would be a download, which needs
   approval.

## How things were checked

`checker/check_ca.py` is written from the definition only: every t-set of columns must show all v^t tuples. It has no
`assert`, refuses to run under `python -O`, checks t >= 1, v >= 2, row lengths and the symbol range, and compares the claimed
N and k with the file.
- It accepted CA(51; 3, 16, 3) and refused a copy with one entry changed and a copy with one row deleted.
- It accepted every array named above, among them CA(313; 3, 32, 5): all 4,960 column triples show all 125 tuples.
- The search programs share no code with it.

## Prior art searched

- covering-arrays.org t = 2..4 pages.
- ca-tools `table/ca_table.csv`, filtered.
- Zenodo API for `"covering array"`, newest first: 50 of 115 hits read by title. The other 65 are older than Nov 2026 or are
  CT-competition and software deposits. Not all were read, so this coverage is partial.
- The R package CAs documentation and source for RMScopies (rdrr.io, GitHub ugroempi/CAs).
- arXiv:2612.15106 and arXiv:2510.13122 abstracts. arXiv:2510.17596 and Grömping's IWCT 2025 paper (via search results).
- Web searches on strength-3 bounds and RMS extensions.
- Not searched: GitHub issues of ca-tools, its open pull requests, and the arXiv listing for December 2026 as a whole.
