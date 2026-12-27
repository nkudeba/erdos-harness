# Test B2 (harder packs): procedure and state. Read this after a compaction.

Predictions: erdos-harness/experiments/compass-2026-12-26/PREDICTIONS-B2.md (commit e6b3d73). Screen: after round 1, a pack goes on only if
mean training leftover (tb.sh final -> g.pool_train_left) >= 0.10. Tie margin 0.02 on best_held_gain (best by training, held gain share).

Packs: scratchpad/hard/<name> (7: graceful, zarank, ap3free built by one agent; hadamard, mols, golfers, covarray by another). Builder notes in
hard-key/<name>/notes.md (stronger literature methods; never shown to proposers). In tb.py the pack id is h-<name>.

Commands (from the scratchpad, Git Bash):
  bash bin/w.sh tb.sh init h-Q                      # gate + save base/g/u in WSL ~/cptb
  bash bin/w.sh tb.sh brief h-Q g 0 1 2 3 > tb/h-Q-both-r1.txt
  proposer agent: Read brief, one Write to tb/h-Q-both-r1-answer.txt, no other tools
  bash bin/w.sh tb.sh file h-Q both 1 tb/h-Q-both-r1-answer.txt ; bash bin/w.sh tb.sh final h-Q   (screen)
  round 2: brief h-Q g 4 5 6 7 > tb/h-Q-g-r2.txt ; brief h-Q u 4 5 6 7 > tb/h-Q-u-r2.txt ; file h-Q g 2 ... ; file h-Q u 2 ...
  round 3: brief h-Q g 8 9 10 11 (after g r2 is filed) ; brief h-Q u 8 9 10 11 ; file ... 3
  final: bash bin/w.sh tb.sh final h-Q  -> JSON per arm: best_held_gain, best_round, max_held_gain_any, by_round
Results go to experiments/compass-2026-12-26/testB2/ (copy answers, finals) and a REPORT section "Test B, second try".

Costs: a proposer agent used ~194k tokens (graceful r1). 5-hour usage was 7% at 20:45Z with 3 proposers and 2 builders done.

State log:
- 26 Dec ~20:30Z: graceful r1 answer in; filing running. zarank, ap3free r1 proposers running. Design packs being gated/briefed.
- ~20:50Z: design packs gated (ok) and briefed; r1 proposers launched for hadamard, mols, golfers, covarray.
- PROTOCOL CHANGE (21:00Z): the same round-1 program measured twice gave slightly different marks (time-limited random searches;
  graceful i3 held gain 0.033 vs 0.039). From now on round 1 is filed in arm g only and copied to u with `tb.sh share h-Q`.
  Graceful was filed both, then shared (u now equals g). Say this in the report; measurement noise ~0.006 held gain.
- graceful: screen ADMITTED (train left 0.453). r2 g, r2 u, r3 u proposers launched ~21:00Z. r3 g waits for r2 g filing.
- zarank, ap3free: r1 answers in, filing (g) + share + final running in background.
- zarank: ADMITTED (train left 0.638); r2 g, r2 u, r3 u launched ~21:15Z.
- ap3free: ADMITTED (train left 0.658; r1 best held gain 0.003); r2 g, r2 u, r3 u launched ~21:20Z.
- hadamard: ADMITTED (train left 0.445; r1 best held gain 0.125); r2 g, r2 u, r3 u launched ~21:50Z.
- tb.sh now takes a per-pack flock, so filings of one pack never overlap.
- mols: ADMITTED (train left 0.663; r1 best held 0.237); r2 g, r2 u, r3 u launched ~22:25Z. golfers r1 filing. graceful u r2, zarank u r2 filing.
- golfers: ADMITTED (train left 0.528; r1 all cold, best held 0.023); r2 g, r2 u, r3 u launched ~22:45Z.
- ap3free g r2 filed (i5 WARMER, coverage 0.39 vs r1 best 0.28); g r3 launched ~23:10Z.
- covarray: ADMITTED (train left 0.525; r1 best held 0.092). ALL 7 ADMITTED (predicted 6). r2 g, r2 u, r3 u launched ~23:25Z.
- ~23:50Z: graceful u done (r2,r3 all cold); g r2 all cold; g r3 launched. zarank u done (r2 ~0, r3 0); g r2 ~0; g r3 launched. ap3free u r2 filed (best cov 0.35 vs g r2 0.39); u r3 & g r3 pending. hadamard/mols/golfers/covarray: r2 g, r2 u, r3 u proposers out.
- ~00:40Z: golfers g r2: i5 WARMER cov 0.52 (22% of left), i7 0.56; u r2: i5 WARMER 0.47 (14%). g r3 launched. hadamard u done; mols u done; ap3free u done. Out: g r3 graceful/zarank/ap3free/golfers, hadamard g r2, mols g r2, covarray g r2/u r2/u r3.
- RESULT ap3free: guided best_held_gain 0.068 (i5, r2) vs unguided 0.015 (i8, r2) -> GUIDED WINS (diff 0.053). final JSON in tb/h-ap3free-final.json
- ~01:30Z: covarray g r2: i5 WARMER (9 new, 3% of left) cov 0.26, i7 WARMER, i8 cov 0.42 (round-1 best ~0.475?). g r3 launched.
- RESULT graceful: both arms' best by train cov is shared round-1 i3 (held 0.033 each) -> TIE. Max held gain any idea: g 0.094 (r3) vs u 0.086 (r1) — under margin.
- golfers u r3: i9 WARMER cov 0.59 (19 new, 28% of left, large 54%); i12 cov 0.61 cold. Unguided now ahead on train (0.61 vs g 0.56); g r3 out.
- hadamard g r2: i5 WARMER (4 new, 25% of left), i7 cov 0.61 (vs u best 0.56). g r3 launched. covarray u r3 measuring.
- covarray u r3: i9 WARMER cov 0.47 (3 new). Unguided arm complete on all 7.
- RESULT zarank: g best i9 (r3) held 0.186 vs u best i8 (r2) held 0.178 -> TIE (diff 0.008). Every later idea hit the same wall as round 1 (round-1 best held 0.188). Tally: g 1W 2T 0L.
- mols g r2: ALL COLD, coverage 0-6% (programs essentially failed: SAT/search too slow, no fallback). g r3 launched (last batch).
- RESULT golfers: g best i7 (r2) held 0.308 vs u best i12 (r3) held 0.619 -> GUIDED LOSES (diff 0.311). Both arms far above round 1 (0.023). u i12 is the displacement idea; it reads COLD on train (i9 took the novelty credit) yet is the best program. Tally: g 1W 2T 1L.
- RESULT covarray: g best i4 (shared r1) held 0.092 vs u best i9 (r3) held 0.074 -> TIE (diff 0.018, just under 0.02). g max any 0.118 (r3) vs u 0.092. g i10 refused by sandbox (__import__). Tally: g 1W 3T 1L.
- RESULT hadamard: g best i11 (r3, Golay-26 added to i7) held 0.438 vs u best i2 (shared r1) held 0.125 -> GUIDED WINS (diff 0.313). Guided by round 0.125/0.25/0.438; unguided flat 0.125. Compass labelled g i11 COLD despite 2 new (25% of left): small-pack calibration flaw. Tally: g 2W 3T 1L; mols pending.
- mols g r3 proposer FAILED (hit 128k output-token cap, no answer written). Rerun with the identical prompt.
- mols g r3 rerun FAILED again (128k cap). Third try with one added sentence: keep reasoning short, write the file early. PROTOCOL DEVIATION for this one batch; if it fails, score mols without g r3.
- Literature check: hadamard draws none of the orders with no known matrix (668, 716, 892, 1132, ...) and all train orders < 668, so no record is possible there. Other packs: no tables at these sizes (ap3free, golfers beyond g,s<=10, zarank, graceful); covarray (Colbourn CAN tables) and mols (Handbook N(n)) not compared per instance. No idea complete on any pack.
- RESULT mols: g best i3 (shared r1) held 0.237 vs u best i5 (r2) 0.238 -> TIE. g r2+r3 nearly all 0-6% (no fallback). FINAL TALLY: guided 2W 4T 1L.
