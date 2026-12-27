# graceful: graceful labellings of uniformly random trees

## Pack
- Instances: uniformly random labelled trees (random Pruefer sequence), n in [size, 1.05 size]; train 300/700/1500, held 3000/6000.
- Mark: m = (n-1) - #distinct edge differences; mark = max(0, 1 - ln(1+m)/ln(1+floor(2n/5))). 1 = graceful.
  Trivial level: m >= 2n/5. A random labelling (or the vertex numbering itself) misses about 43% (expected distinct ~ 0.568 n), so it scores 0 (checked: identity labelling 0.0 at 300 and 6000).
- Why a log scale: plain hill climbing reaches 1-10% missing at these sizes, so a linear scale would leave the known methods far less than 0.3.
- Gate (ok): 01 bfs-levels 0.097/0.084/0.073, held 0.067/0.060; 02 swap-search 0.483/0.395/0.311, held 0.255/0.210.
  Leftover 0.52/0.61/0.69, held 0.75/0.79. check < 3 ms at n = 6300.

## Known methods
- 01: bipartite BFS-level labelling from a centre (about 0.75 n distinct differences).
- 02: hill climbing on label swaps from 01, sideways moves allowed, 80% of moves aimed at a missing difference, 1.2 s.
  Plateaus: 30 s gives only about 29 missing at n = 1000 and 82 at n = 2000. A naive simulated annealing (three temperature
  schedules tried) did NOT beat it in 1.5 s (0.44-0.48 at 300, 0.27-0.33 at 1500, 0.23-0.28 at 3000), so 02 is a fair version.

## Stronger ideas / literature (the room)
- Conjecture open (Ringel 1964, Kotzig, Rosa 1967). Computer verification: all trees with at most 35 vertices (Fang 2010).
  Graceful for caterpillars, lobsters in special cases, trees of diameter <= 7 and many other families (Gallian's dynamic survey).
- Adamaszek, Allen, Grosu, Hladky, "Almost all trees are almost graceful" (labels in [(1+eps) n], max degree o(n / log n)).
  Montgomery, Pokrovskiy, Sudakov (Ringel's conjecture, 2020) and related absorption methods.
- Practical levers: random trees have about n/e leaves; labelling the non-leaf skeleton first and then assigning leaves by
  bipartite matching (leaf, free label) -> missing difference is the obvious absorption idea and should gain a lot;
  bare paths can also absorb; transfer moves (Hrnciar-Haviar style); better neighbourhoods (chains of swaps), tabu search.
- No graceful labellings of random trees with thousands of vertices are published as far as I know; whether they can be
  found in 2 s of Python is open. Brute force and SAT are hopeless at n >= 3000 (n! labellings, O(n^2) difference constraints).

## Estimate and doubts
- A strong proposer in one try (e.g. leaf matching on top of a swap search): perhaps 0.6-0.8 at 300, 0.4-0.6 at the held sizes.
- Doubt: at n = 300 a very good search might find graceful labellings often (mark 1). Held sizes should keep room.
- The 0-level 2n/5 is close to the random level 0.432 n; at n = 300 a random labelling is only about 2 sd above it, so a
  random labelling can rarely score about 0.01.
- No decoys (every tree is conjectured graceful).
