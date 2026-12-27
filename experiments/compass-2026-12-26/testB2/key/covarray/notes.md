# covarray: notes for reviewers (not shown to proposers)

## The pack
- Instance `{"k": k, "v": v}`, 3 <= v <= 7, k >= v + 2, k*v in [size, 2 size) (train 40, 80, 160; held 200, 260, so
  k*v < 520: up to k = 173 for v = 3, k = 74 for v = 7). The size is k*v because the AETG baseline's cost grows with it;
  beyond k*v ~ 550 it stops converging in 1.6 s and a faster rewrite would gain.
- Mark linear in 1/N between T and L: (1/N - 1/T)/(1/L - 1/T), L = v^2 + 1 (no OA(v^2, k, v, 2) with k > v + 1),
  T = ceil(ln(v^2 C(k,2)) / ln(v^2/(v^2-1))), the size at which a uniformly random array is expected to miss < 1 pair
  (so random arrays score about 0, and L is unreachable: e.g. CAN(2,5,3) = 11, CAN(2,6,4) = 19, CAN(2,7,5) = 29 are
  above v^2 + 1). Check: column pairs via `len(set(v*col_i + col_j)) == v*v`; 0.016 s at the largest held sizes.
- Known: 01 AETG (Cohen-Dalal-Fredman-Patton 1997), best of 50 candidates per row, rerun with new seeds while time allows;
  02 Bush OA(q^2, q+1, q, 2) over GF(q) and the recursive product CA(N1+N2; 2, k1 k2, v) sharing the v constant rows
  (q the least prime power >= v, extra symbols fused for v = 6), or AETG when that is smaller.
- Gate: 01 0.47 / 0.36 / 0.26 (train), 0.27 / 0.24 (held); 02 0.49 / 0.38 / 0.32, 0.33 / 0.30. Leftover 0.51 / 0.62 /
  0.68, 0.67 / 0.70. No decoys (every instance has certificates; only "mark > 0" could be refused, and that is always
  possible).

## What the records look like
I could not open Colbourn's CA tables (the ASU page is behind an access wall from here). NIST's IPOG-F greedy table for
v = 3 gives k = 50: 26, 100: 30, 200: 33, 300: 35 rows; our AETG gives 28 at k = 50 and 33 at k = 100, so the baseline is
a normal greedy. From memory the records in Colbourn's tables are usually 20-35% below AETG at these sizes (e.g. v = 3,
k = 100 around 20 rows), which is roughly 0.45-0.6 on this scale against 0.3 for the known methods. Verify against the
tables before relying on these numbers.

## Stronger methods (the room)
- Better products: Roux-type and "CA(N; 2, k, v) x OA" constructions that share more rows; fusing and splitting symbols
  (CAN(2,k,v) <= CAN(2,k,v+1) - 2 type bounds); mixing OA blocks of different q.
- Cyclotomic and group-invariant arrays (Colbourn's cyclotomy, 1-rotational arrays of Meagher-Stevens; arrays invariant
  under a group acting on rows) give many records for strength 2.
- Simulated annealing / tabu search (Cohen-Colbourn-Ling; Torres-Jimenez) and post-optimization (Nayeri-Colbourn-Konjevod:
  freeing "don't care" cells and deleting rows) on top of a construction.
- Density algorithm (Bryce-Colbourn) and IPOG are greedy variants of similar strength to AETG.

## Estimate
One try from a strong proposer: better product variants plus a redundant-row removal pass: perhaps 5-15% fewer rows than
02, i.e. +0.03 to +0.08 mean mark. Records-level arrays need search that does not fit in 2 s of Python at the held sizes,
so leftover should stay above 0.5. SAT is hopeless at k*v >= 200 for N near the records.

## Doubts
- The 1/N scale with T as zero is my choice; the gate requirements hold, but a reviewer may prefer N/L directly.
- Records are not verified (see above).
