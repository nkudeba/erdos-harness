# ap3free: Salem-Spencer sets, r_3(N)

## Pack
- Instances {"N": N}, N uniform in [size, 1.5 size). Train 1000/4000/15000, held 50000/150000 (N up to 224999).
- Mark: e = ln s / ln N, theta = log_3 2; mark = clip((e - theta)/(3/4 - theta), 0, 1).
  0 at N^theta (the ternary set is between 1 and about 1.55 times that, so it scores 0 to about 0.5); 1 at N^(3/4).
- Check: bitset per middle element ((hi >> (y+1)) & (lo >> (N-y+1)), with lo the reversed set), exact; cross-checked against
  brute force on 3000 random sets. 0.02-0.035 s at N about 2*10^5 with 3300 elements; worst case O(s N / 64).
- Gate (ok): 01 ternary 0.398/0.198/0.098, held 0.108/0.144; 02 product-fill 0.398/0.273/0.266, held 0.244/0.234.
  Leftover 0.60/0.73/0.73, held 0.76/0.77.

## Known methods
- 01: the ternary set {1 + m : digits of m in {0, 1}} (Szekeres, Erdos-Turan, Salem-Spencer). Greedy insertion gives exactly it.
- 02: {1 + a + (2s-1) t}: A an exactly optimal 3-AP-free subset of [0, s) (s <= 41, computed by me with branch and bound and
  pasted in), t over the ternary set; the best s for N; then greedy filling with bitsets. Equal to 01 near N = 1000-1500.
- Behrend's construction was tested and dropped. With its parameters chosen to maximise the sphere, the best sphere at these
  N is k = 2 (ternary digits), so it is a subset of the ternary set, and greedy filling returns exactly the ternary set (tested
  at N = 10^3 to 3*10^4). Gasarch-Glenn-Kruskal (survey II, arXiv 2501.01634) report sphere methods only win for N >= about 10^9.
  Base-5 (n^(0.68-eps)) and block/KD methods win only at astronomically large N.

## Best known / room
- Exact r_3(N) known up to about N = 186-211 (GGK; OEIS A003002 b-file reports r_3(211) = 43, i.e. exponent 0.703).
  GGK give bounds to 250 (e.g. sz(247) >= 48). I found no published tables of lower bounds for N = 10^3-10^5; at these sizes
  base-3 type sets with products and computer improvements are the practical state of the art.
- Mark 1 (N^0.75: 178 at N = 1000, 5623 at 10^5) is beyond anything known. The exponent of the exact values falls with N in
  the known range (0.77 at 50, 0.72 at 100, 0.70 at 211).
- Room: optimal blocks for larger s (my plain branch and bound reaches s = 45 in 0.1 s; larger s is feasible within 2 s),
  multi-level products of several blocks, the GGK "thirds" / splitting methods, local search or tabu (mainly at N ~ 10^3,
  where 120-135 elements, mark about 0.6, look plausible), Elkin / Hunter (asymptotic, not useful here).

## Estimate and doubts
- A strong proposer in one try: +0.05-0.15 over 02 (about 0.3-0.4 mean at held sizes, up to about 0.6 at N ~ 1000).
- Doubt: marks for 01/02 swing with N's position between powers of 3 (staircase of the ternary set). That is natural but noisy.
- Doubt: the claim that N^0.75 is beyond the best known comes from extrapolation, not from a published table.
- No decoys (only N = 1, 3 have no positive certificate).
