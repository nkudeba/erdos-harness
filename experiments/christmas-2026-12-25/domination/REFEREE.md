# Referee report: draft proof for MO 519804 (FRESH-3.md, section 1, lines 15–52)

Hostile referee, 25 December 2026. I read the question first, then the draft, then wrote my own checkers. I opened the
author's `d11.py` only after my own checks had run, and I did not run it. Nothing was committed, posted or sent.

## Verdict

**The proof is correct as far as I can check. The gaps can all be filled, and I give a repair for each below.** No step is
false. Every construction in the draft, run as an algorithm on every case it covers, built a dominating set of the
claimed size (about 690,000 runs, 0 failures). An independent SAT search found no counterexample to the case-3 bound
γ ≤ ⌊n/2⌋ − δ + 2 for n ≤ 14 (n = 15, 16: see the last section). It confirmed (11,4) and (15,6), including the uniqueness of C5[3].

**But it is not new.** The public GitHub repository `Ranbaixin/lean-m519804-601f8c9a` (created 24 Dec 2026 07:11 UTC,
last push 13:23 UTC) states the same theorem, plus the poster's stronger prescribed-vertex form. Its README gives a proof,
and the repository claims a sorry-free Lean 4 formalization (`Solution.lean`, 88 KB) on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). That proof's last stage matches the draft's case 3 almost step for step:
- an edge uv, with U = W;
- the isolates of G[Y], and the exceptional case k = 2δ−2 with |I| odd and |W| even;
- isolated edges splitting U into halves of size δ−1;
- the sub-cases "two or more edges", "one edge, three isolates" and "no edges, three isolates".

Where the draft uses Gallai–Edmonds, the repository uses a Tutte barrier. **I have not checked that Lean proof.** Building it
means fetching and running outside code, which the house rules forbid without the user's approval. So it is a claim seen on
GitHub, not verified by us. The FRESH-3 search missed it because it searched GitHub *issues*, not repositories, by topic.
Any message saying the result is ours or new would be wrong.

## 1. The question (read through the Stack Exchange API, 25 Dec)

Exact statement: *"Let G be a connected triangle-free graph on n ≥ 3 vertices, with domination number γ, matching number ν
and minimum degree δ. Is it true that γ(G) ≤ ν(G) − δ(G) + 2?"*

What the poster already has:
- γ ≤ ν for graphs without isolated vertices, as a known fact.
- The inequality holds for all connected triangle-free graphs on at most 12 vertices (1,246,470 graphs), and, after an
  update on 18 Dec, on at most 13 vertices (20,671,522 graphs). Plus about 130k random graphs on 10–22 vertices, C5 and C7
  blow-ups, Andrásfai, Clebsch and Mycielski graphs.
- Equality holds for K_{d,d}, C5, C5[2], C5[3], And(3) and And(4).
- A proposed stronger lemma: for every vertex v, V∖N[v] can be dominated by at most ν − δ + 1 vertices. The poster checked
  it for n ≤ 10.
- Update: a counterexample with the fewest edges can be assumed to have every edge at a vertex of degree exactly δ.
  - As stated this has a small hole: deleting an edge can disconnect the graph.
  - The draft does not use it.

There were 0 answers and no comments when read. The draft's summary of the question (lines 17–18) is accurate.

## 2. Step by step

Notation as in the draft: (D, A, C) is the Gallai–Edmonds decomposition, a = |A|, D_i are the components of G[D], ν_i = ν(D_i).

| Step | Verdict | Notes |
|---|---|---|
| δ ≤ 2 from γ ≤ ν | correct | Classical bound for graphs without isolated vertices; G is connected with n ≥ 3. Cite it. |
| GE facts: ν = a + \|C\|/2 + Σν_i; D_i factor-critical; A matched into distinct D_i; at least a+1 components; G[C] has a perfect matching | correct | Standard. "C is dominated by \|C\|/2 vertices" holds because G[C] has no isolated vertex (Ore). |
| Lemma Q | correct, with a citation gap | Needs: a factor-critical graph has an odd ear decomposition **starting at any prescribed vertex**. True (Lovász 1972; Lovász–Plummer, *Matching Theory*, §5.5), but the draft does not say so. A short proof is in repair R1. The counting is right: x plus ⌈(2k−2)/3⌉ ≤ k−1 vertices for the first cycle, j vertices per ear with 2j inner vertices, 0 for a single-edge ear. Tested: 0 failures. |
| Case split | exhaustive, but not said | The three headings overlap; that is harmless. Exhaustiveness needs one sentence: *if A = ∅ and G is connected, then D = ∅ (perfect matching) or D = V (factor-critical)*, because A = N(D)∖D means no edge joins D and C. "ν = ⌊n/2⌋ (factor-critical or with a perfect matching)" is imprecise, since near-perfect is not factor-critical. Harmless too: case 3's argument uses only ν = ⌊n/2⌋. |
| Case 1 | correct; write-up incomplete | The displayed set (A∖N(v)) ∪ {v,w} must be completed by a dominating set of G[C] with \|C\|/2 vertices and one of each non-singleton D_i with ν_i vertices. Only then does the size come to ν − d(v) + 2 ≤ ν − δ + 2. The singleton argument is right: d(u) ≥ d(v) and N(u) ⊆ N(v) give N(u) = N(v) ∋ w. Triangle-free is not used. |
| Case 2, a ≥ δ−2 | correct | Lemma Q in the matched components, γ(D_i) ≤ ν_i in the others, \|C\|/2 for C, and A is dominated by its partners. Size ν − a ≤ ν − δ + 2. |
| Case 2, a ≤ δ−3: "each D_i has minimum degree ≥ δ − a" | correct | A vertex of D_i has neighbours only in D_i ∪ A, since no edge joins D and C. |
| Case 2, a ≤ δ−3: "case 3 gives γ(D_i) ≤ ν_i − t" | correct | D_i is connected, triangle-free, factor-critical, \|D_i\| ≥ 3, and δ(D_i) ≥ t+2 ≥ 3. Case 3, proved independently of cases 1–2 (no circularity), gives γ(D_i) ≤ ν_i − δ(D_i) + 2 ≤ ν_i − t. |
| Case 2, a ≤ δ−3: counting | correct, but compressed | "Saving" only makes sense once you say the set contains **all of A**: size ≤ a + Σ(ν_i − t) + \|C\|/2 = ν − c·t with c ≥ a+1 components. And (a+1)t ≥ a + t = δ − 2 because t ≥ 1. Spell this out. |
| Case 3 set-up (W, R, I, R1, e, target ⌊(\|R\|+e)/2⌋) | correct | \|R\| + e = n − 2δ, so 2 + ⌊(\|R\|+e)/2⌋ = ⌊n/2⌋ − δ + 2. |
| Case 3: pairing, "at most e unpaired" | correct; argument missing | Repair R2. |
| Case 3: e ≥ 1 or n even suffices; otherwise G is δ-regular, n odd, δ even ≥ 4, \|W\| = 2δ−2 | correct | e = 0 on every edge forces regularity, since G is connected. nδ even with n odd forces δ even. |
| Saving needed only if \|I\| odd and γ(G[R1]) = \|R1\|/2 | correct | |
| Payan–Xuong / Fink–Jacobson–Kinch–Roberts | correct; say "componentwise" | γ(G[R1]) = \|R1\|/2 forces γ(K) = \|K\|/2 on every component K, since each satisfies γ(K) ≤ \|K\|/2. K2 is the corona K1∘K1. |
| \|I\| ≥ 5: some w covers three isolates | correct | \|I\|δ ≥ 5δ > 2(2δ−2). Then pair the rest: any two isolates share ≥ 2 neighbours. |
| Corona with \|H\| ≥ 2 | correct | Leaf y: δ−1 neighbours in W, x: δ, \|W\| = 2δ−2, so they share w. Use (H∖{s}) ∪ {w}: s is covered by its H-neighbour, and the other leaves by their supports. |
| C4 component | correct | |
| R1 = t·K2, halves of size δ−1 | correct | |
| t ≥ 2 | correct | Shorter than the draft: w ∈ N(x) lies in some cell P_i∩P_j (etc.). The complementary cell has the same size, so it is non-empty, and w' can be taken there. |
| t = 1, \|I\| = 3 | correct | ≥ δ+2 vertices cover exactly two isolates, and \|Q1\| = δ−1, so one lies in P1. N(x3) ⊄ P1 because \|N(x3)\| = δ > δ−1. |
| What is left: n ∈ {2δ+1, 2δ+3} | correct | (\|I\|,t) ∈ {(1,0),(1,1),(3,0)}. |
| AES reduction to (11,4), (15,6) | correct | Regular of odd order means non-bipartite, so δ ≤ 2n/5. Then 2δ+1 needs δ ≤ 2; 2δ+3 needs δ ≤ 6, and δ is even ≥ 4. |
| "For (15,6) G = C5[3]" | true, unproved in the draft | Repair R3. γ(C5[3]) = 3: one vertex from each of three consecutive parts. SAT also confirms both facts. |
| (11,4) "checked below" | true, by computer only | Rests on `d11.py`. I redid it by SAT: UNSAT. Read after my check, `d11.py`'s enumeration of labelled 4-regular triangle-free graphs on 11 vertices with N(0) = {1,2,3,4} is exhaustive. |

## 3. Repairs (mine)

**R1 (Lemma Q: ear decomposition at any prescribed vertex).** Let H be factor-critical, x ∈ H, and M a perfect matching of
H − x. Grow a subgraph H′ ∋ x such that:
- H′ has an odd ear decomposition from x;
- M covers H′ − x;
- no M-edge leaves H′.

If H′ ≠ H, take an edge x′y with x′ ∈ H′ and y ∉ H′, and a perfect matching M_y of H − y. The component of M Δ M_y at y is
an alternating path from y to x. It starts with the M-edge at y, and it enters H′ through a non-M edge, because no M-edge
leaves H′. So its segment from y to the first vertex z ∈ H′ has even length. Together with x′y it is an odd ear from x′ to
z (closed if z = x′), and its inner vertices are matched by M among themselves. Induct.

**R2 (case 3 pairing).** In the graph on I that joins two isolates with a common neighbour, every e+1 vertices contain an
edge, because (e+1)δ > 2δ + e − 2. That holds for e = 1, and for e ≥ 2 since (e−1)δ ≥ 3(e−1) > e − 2. So a maximal
matching leaves u ≤ e isolates unpaired. For e = 0, any two isolates share ≥ 2 neighbours, so u ≤ 1. The cost for R is then
⌊|R1|/2⌋ + (|I|+u)/2 = ⌊(|R|+u)/2⌋ ≤ ⌊(|R|+e)/2⌋, since |I| + u is even.

**R3 (only C5[3] for (15,6)).**
- Let C be a shortest odd cycle, of length 2k+1. Each vertex outside C has ≤ 2 neighbours on C. This holds for k = 2
  because G is triangle-free, and for k ≥ 3 because C is shortest.
- Counting edges out of C: (2k+1)(δ−2) ≤ 2(n−2k−1). With δ = 2n/5 this forces 2k+1 = 5 and equality throughout, so every
  outside vertex has exactly two, non-adjacent, neighbours c_{i−1}, c_{i+1}.
- Let V_i be the vertices whose C-neighbours are {c_{i−1}, c_{i+1}}. Each V_i is independent, and V_i–V_{i+2} has no
  edges (both see c_{i+1}). So G is a subgraph of a C5 blow-up.
- Degrees give |V_{i−1}| + |V_{i+1}| ≥ 6 for each i. Summing gives 30 ≥ 30, so all are equalities, all |V_i| = 3 (the
  circulant system is invertible), and every allowed edge is present.

**R4 (presentation).** In case 1, add the dominating sets of C and of the non-singleton D_i. In case 2b, say that A is in
the set. In the exceptional case, say that x is the unpaired isolate and that the other |I| − 1 isolates pair up.
Add citations for γ ≤ ν, for Ore, and for Andrásfai–Erdős–Sós (δ > 2n/5 ⇒ bipartite).

## 4. What I ran (my own code, scratchpad `ref519804/`)

All in `C:\Users\nkude\AppData\Local\Temp\claude\s\760684620075\scratchpad\ref519804\`:
- `gl.py`: library.
- `pa.py`: the draft executed as an algorithm.
- `run1.py`, `run2.py`, `run3.py`: drivers.
- `lemq.py`: Lemma Q.
- `sat1.py`: SAT searches.

**Proof as algorithm (`pa.py`).** For each graph:
- compute the Gallai–Edmonds decomposition;
- build exactly the set the draft describes, in the case the draft assigns;
- assert every intermediate claim: GE formula; δ(D_i) ≥ δ−a; γ(D_i) ≤ ν_i − t; ≤ e unpaired; regularity, parity and
  δ even when a saving is needed; the componentwise C4/corona structure; halves of size δ−1; ≥ δ+2 two-covering vertices;
  each saving construction dominates and has the target size;
- for n ≤ 16, also compare γ with ν − δ + 2 directly.

| Run | Graphs | Branches hit | Failures |
|---|---|---|---|
| `run1.py` (atlas n ≤ 7, circulants n ≤ 22, C5 blow-ups ≤ 18 vertices, Andrásfai 2–6, K_{a,b}, Petersen, Clebsch, random maximal triangle-free graphs thinned to δ ≥ 3, n = 8–17) | 12,499 | δ≤2: 342; case 1: 1,944; c3 basic e≥1: 9,310; e=0: 888; corona: 7; \|I\|≥5: 1; residual (11,4): 7 | 0 |
| `run2.py` A: A + odd blobs (+ C part), n ≤ 20 | 2,583 | case 1: 2,505; case 2a: 78 | 0 |
| `run2.py` B: odd-order regular triangle-free graphs (switch chains from circulants, (n,δ) from (11,4) to (23,6)), case 3 from **every** edge | 13,366 graphs, 656,600 edges | basic: 643,716; corona: 8,674; \|I\|≥5: 1,988; C4: 212; K2 t≥2: 63; K2 t=1 \|I\|=3: 24; residual (11,4): 1,923 | 0 |
| `run3.py`: case 2b with the hypothesis tight (D_i = H − induced matching, one A-vertex on the matched ends, so δ(D_i) = δ − a exactly), n ≤ 40 | 3,050 | case 2b: 3,048 | 0 |
| `lemq.py`: Lemma Q, all factor-critical graphs on 3, 5, 7 vertices (triangles allowed) plus random ones on 9–15 vertices | 431 + 9,678 graphs; 2,995 + 119,988 (graph, vertex) pairs | | 0 |

My one false alarm was my own bug: K2 was mis-classed as "not a corona". Fixed and re-run.
Never hit: the "one w covers all three isolates" sub-branch of t=1, |I|=3. That branch is trivial.

**SAT** (CaDiCaL 1.5.3 via python-sat in WSL; triangle-free, degree constraints, and "no dominating k-set" with one
clause per k-set):
- (11,4): a 4-regular triangle-free graph on 11 vertices with no dominating 3-set: **UNSAT** (45 s, no symmetry breaking).
- (15,6): the same for 6-regular graphs on 15 vertices: **UNSAT** (0.3 s). This run pins N(0) = {1..6}; with the regular
  degree constraint, the pin loses no generality.
- Uniqueness: a 6-regular triangle-free graph on 15 vertices with a vertex that has ≤ 1 twin: **UNSAT** (0.9 s). Then every
  twin class has ≥ 3 vertices, and the quotient is a non-bipartite triangle-free graph on ≤ 5 vertices, so it is C5 and
  G = C5[3].
- The case-3 bound for every triangle-free graph: is there one with δ = d and no dominating set of size ⌊n/2⌋ − d + 2? It
  pins N(0) = {1..d}, which is sound because some vertex has degree exactly δ. **UNSAT for every n ≤ 14 and every
  3 ≤ d ≤ n/2** (each instance under 6 s). An unpinned run agreed for n ≤ 12.
  - This covers all graphs with ν = ⌊n/2⌋, so it re-proves the draft's case 3 for n ≤ 14 independently.
  - The poster's exhaustive n ≤ 13 already covers everything there; the SAT check is independent corroboration, not a new range.

I did **not** run a SAT search encoding ν < ⌊n/2⌋, which needs a Tutte–Berge certificate. Cases 1–2 rest on the argument
above and on the targeted runs.

## 5. Literature and prior claims

- **arXiv 2104.01092** (Caro, Davila, Henning, Pepper, "Conjecture of TxGraffiti: Independence, domination, and matchings",
  April 2021). Read as the HTML abstract only. It names the domination and matching numbers, but neither minimum degree nor
  triangle-free graphs, and it states no inequality. **The abstract neither contains nor implies this inequality.** Whether
  the body has a related bound is unknown: the PDF was not opened.
- **Zenodo**: the API answered HTTP 403, "Access to this resource has been restricted due to unusual traffic from your
  network". Per the house rule, I did not retry by another route. **No Zenodo search was done by me.** FRESH-3 reports
  earlier Zenodo searches with no hit.
- **GitHub issues** (public search API, 4 topic queries, 7 s apart):
  - `"domination number" "matching number" triangle-free`: 6 hits;
  - `"domination number" "minimum degree" triangle-free`: 12;
  - `domination "matching number" "minimum degree"`: 42;
  - `"triangle-free" domination matching inequality`: 79.

  No issue is about this inequality; I read the titles of the first 25 of each.
- **GitHub repositories**, query `domination matching triangle-free`: 1 hit, `Ranbaixin/lean-m519804-601f8c9a`, discussed
  in the verdict. I read its README, `Challenge.lean` and the head of `formalization.yaml` as text only.
  - `Challenge.lean` states both targets with `sorry`: `MO519804.domination_matching` and `MO519804.prescribed_vertex`.
  - The README says `Solution.lean` has no `sorry` and a Comparator config is included.
  - Nothing there was run or built.

## 6. Open at hand-off

- Update after hand-off: the n = 15 run finished. **UNSAT for every δ = 3..7**: 359 s, 390 s, 136 s, 0.2 s and 0.0 s.
  The job then hit its 1000 s timeout before starting n = 16. So my SAT check covers **n ≤ 15**, and n = 16 is not covered.
- The n = 17–18 run did not start: a background process launched through `wsl.exe` died when its shell exited.

## 7. Suggested next steps

1. Do not present the result as new. Record it as "answered elsewhere, claimed with a Lean proof (Ranbaixin, 24 Dec), not
   verified by us".
2. If verification is wanted, the operator can approve fetching the repository and running `audit.py`, or Comparator, on
   it in the jail. That repository's prescribed-vertex form is stronger than the draft's result.
3. The draft is still a valid independent proof by a different route for cases 1–2 (Gallai–Edmonds plus Lemma Q). It is
   worth keeping with repairs R1–R4.
