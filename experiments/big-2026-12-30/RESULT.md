# "Solve something big and meaningful": what the run produced (30–31 Dec 2026)

All results are informal mathematics: refereed by independent hostile agents, never Lean-checked and never reviewed by a
human. None resolves its open problem. "Not found" means the searches listed in the NOVELTY files found nothing, not that
the result is new.

## Results that survived two referees and a novelty search

| Problem | Result | Referees | Prior art |
|---|---|---|---|
| Gopalan–Servedio-type question, G(d) for degree-d Boolean f (`results/gs/`) | G(d) <= 0.727269·d + 1.39 for every d; G(d) <= 0.7132816·d + 0.2·d^{1/3}(ln d)^{2/3} for d >= 25; limsup G(d)/d <= 0.7132816. Before: the trivial d for general f. Also G(d) <= ((√17−1)/4)d + 0.63 + 2.5/d (Theorem C). | 2 on each of Theorem C, the limit, and the effective bounds | NOVELTY-3, NOVELTY-5: not found |
| Zhao's question, Green problem 16, upper bound (`results/cg16/ANSWER-x2.md`) | limsup g(N)/N^{1/3} <= (6000/1127)^{1/3} ≈ 1.7461, below counting's (6N)^{1/3} ≈ 1.817 | 2 | NOVELTY-5: not found |

## Results with one referee, or checked by me

- Srinivasan's question (`results/srin/`): s_3 = 26 exactly; s_6 <= 675, so β <= 675^{1/6} ≈ 2.961765 (PTFs verified by my own exact
  checker at all 4096 points). 26 < 27 was a blind rediscovery of Amano–Tate 2019.
- Transitive sensitivity (`results/trans/`, `results/ctrans/`): s >= Ω(n^{1/5}), deg >= Ω(n^{1/3}) (maybe folklore); the conjecture is
  equivalent to s(f)^3 >= n for all transitive f; s >= (n/2052)^{1/3} when min(m0, m1) <= 3; equivariant Huang (prime-power case known);
  packing n/(k^2 − c0^2) (n/k^2 known).
- Turán's question on graph properties (`results/turan/`): holds for n <= 10; s >= min(n−1, 9); n = 11 reduced to Turán-tight 10-vertex properties.
- Erdős #41, #50: modest partial results (Atlas). #120: a barrier for one design style of proof (Atlas; "cannot be repaired" withdrawn).

## Rediscoveries and barriers

- Zhao lower bound N^{1/4−o(1)}: refereed twice, then found in an agent-written Lean proof (19 Dec) and in Yekhanin arXiv:2610.19960.
  The external N^{0.2627} claim was re-proved independently and shown optimal in its class.
- Proved barriers (unrefereed): degree-3 moment curve (genus-1 solution curve); check digits on base-14 schemes; ternary D-codes need rate
  > 2.4934, proved <= 2.5774, no block of dimension <= 7 suffices; smooth weights cap Zhao's upper constant at 1.59; every convex relaxation
  of G(d) is linear (about 0.69d), so o(d) needs integrality; transitive sensitivity reduces to fbs <= s^{4−δ}.

## What changed in the harness and protocol

- Novelty checks must search agent-written proof repositories (open-math-agents, solved-conjectures) by the problem's name: web search alone
  missed the Zhao 1/4 and 0.2627 claims. `evidence.py` REGISTRIES now includes solved-conjectures (`PROTOCOL.md`).
- Forward-citation search misses the frontier of heavily cited sources; read survey tables critically (`PROTOCOL.md`).
- A headline result gets a second independent referee before it is called sound, and the novelty check runs before it is called new.
- Each attempt is followed by a barrier attempt: the barriers above came from asking "what stops this route" after every failure.
