# zarank: Zarankiewicz z(n; 2, 2)

## Pack
- Instances {"n": n}, n uniform in [size, 1.2 size), excluding n = q^2+q+1 for prime powers q (there PG(2, q) meets the bound).
  Train 150/400/1000, held 2000/3000 (n up to 3599).
- Mark: B = floor(n(1+sqrt(4n-3))/2) (exact, via isqrt), L = 2n-1; 0 if E <= L, else 1 - ln(1+B-E)/ln(1+B-L).
  Check is exact (rows as bitsets: the other rows meeting row r in its columns must be disjoint); returns 0 as soon as the
  running count of ones exceeds B. About 0.07-0.13 s at n = 3600; certificates up to about 1.3 MB of JSON.
- Why a log scale: every plane-based construction is within a few % of B (gap of order n against B of order n^1.5), so a linear
  scale from L to B would give the known method about 0.75-0.99.
- Gate (ok): 01 greedy 0.149/0.107/0.080, held 0.065/0.058; 02 plane-fill 0.189/0.188/0.223, held 0.210/0.148.
  Leftover 0.81/0.81/0.78, held 0.79/0.85. Single instances of 02 reach 0.64 when n is just above a prime plane size.

## Known methods
- 01: row-by-row greedy with the Reiman row degree as cap (about 0.53-0.66 B).
- 02: PG(2, p), largest prime p with p^2+p+1 <= n, then greedy fill of the extra rows, then (transposed) the extra columns.
  A new row can hold only one column of the plane, so the fill is weak when n is far above the plane size.

## Stronger methods / best known values
- Reiman 1958 (bound); Brown, Erdos-Renyi-Sos (polarity/plane constructions); Furedi (z = (q+1)(q^2+q+1) at plane sizes,
  and sharper results near them); Damasdi, Heger, Szonyi, "The Zarankiewicz problem, cages, and geometries" (2013): exact or
  near-exact values for n = q^2+q+1-d with small d by deleting d points and d lines of PG(2, q) with many mutual incidences.
  Exact values in general only for small n (about n <= 31; Guy, later Dybizbanski-Dzido-Radziszowski).
- The room: the plane of the NEXT prime or prime power (q = 25, 27, 32, 49 are relevant near these sizes; 02 uses primes only)
  with careful deletion (points of a line, lines through a point, Baer subplanes, unitals), recursive planes inside the extra
  block, affine planes / partial planes, local search on the deleted sets.
  Measured: naive deletion from the next prime plane already gives 0.17-0.36 (mean about 0.25), against 0.13-0.41 for 02.
  Near a plane size the best known constructions are within about q/2 of B, i.e. marks about 0.6-0.75.
- Mark 1 means E = floor of the Reiman bound. For these n it is not attained by any known construction and is believed
  unattainable (it is attained only at plane sizes and a few tiny n such as 5 and 6).

## Estimate and doubts
- A strong proposer in one try (next-plane deletion, prime powers, max with 02): about 0.3-0.4 mean.
- The log scale compresses: real progress shows as gains of about 0.05-0.15 per instance. Gains are still well above STEP 0.01.
- No decoys.
