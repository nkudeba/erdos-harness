# Erdős #1131: three direct attempts (2026-12-29)

Problem: for distinct x_1..x_n in [-1,1], I(x) = ∫ Σ_k l_k(x)^2 dx. Best published bounds (ESVV 1994):
2 − O((log n)^2/n) ≤ min I ≤ 2 − 2/(2n−1). Numerics: min I ≈ 2 − 1.094/n.

Protocol: arm-A brief (`brief.md`), no web, Python sandbox; one fresh agent per attempt; then hostile referees that see only
the brief and the answer and write their own numerical checks.

| attempt | claims | referees |
|---|---|---|
| 1 (`ANSWER-1.md`) | **min I ≥ 2 − C/n for all n, absolute C** (the open sharp-order lower bound) | two independent: sound, sound (`ref-1a.json`, `ref-1b.json`) |
| 2 (`ANSWER-2.md`) | I ≥ 2 − (2+πD)/n − O((1+D)/n²), D = a Hall deficiency of the nodes against the zeros of P_{n−1}; conditional, not the open statement | one: sound (`ref-2.json`) |
| 3 (`ANSWER-3.md`) | I ≥ 2 − 8(1+T_c)/n, T_c = a phase compression; conditional; exact Legendre identities (A)–(C) | one: sound (`ref-3.json`) |

Attempt 1's idea: I(x) = tr(Q_x^{-1}) for the frame operator Q_x of the reproducing kernels. Two lower bounds: Σ λ_n(x_k)
(Christoffel function) and, by Hilbert–Schmidt Cauchy–Schwarz with the fixed test operator V = c·Q_z^{-1} built from the
Gauss–Lobatto nodes, 4/Σ ||V K_{x_k}||². A node-free pointwise estimate ||V K_y||² ≤ λ_n(y) + B/n² makes the two bounds
complementary: I ≥ max(t, 4/(t + B/n)) ≥ 2 − B/(2n). Numerically B/2 ≈ 2.4; the proof's B is crude (~10^8).

Status: **not new: a blind rediscovery of known results** (prior-art search, `PRIOR-ART.md`, 2026-12-30).
- Yi–Gill–Bu, arXiv:2612.04889 (Zenodo 10.5281/zenodo.24267981, 2026-11-16; arXiv v1 2026-12-03), Theorem 1.7: I > 2 − 5/n for
  n ≥ 3. Their §7 is essentially attempt 1's route: a duality lemma (Cauchy–Schwarz plus Σλ_n(x_k) ≤ I) with a certificate on
  the Legendre Gauss–Lobatto nodes and a configuration-free bound λ_n(y) + 3.83/n². They weight the nodes; attempt 1 does not.
- Also 2 − C/n: Liam Price (GitHub manuscript, 2026-10-23), Kaiwen Jin (2026-10-24, PR #5133), and a Lean proof by Plasma AI
  (plasma-ai/erdos-1131, Palomar PALOMAR-2026-12-03-000011: 2 − 807/n ≤ I, kernel check passed).
- The sharp constant is claimed too, Lean-checked by Plasma: lim n(2 − min I) = Γ(1/4)⁴/(16π²) ≈ 1.0942.
- Rafik's preprint's O(1/n) step is invalid (C depends on ε). The Ghuffy1 Lean project proves no 1/n lower bound.
- Why we attacked it anyway: the triage read only the site, whose claims page listed none of these, and the topic-word
  search ran after the attempts instead of before (CLAUDE.md, "Before working on a fresh open question", step 1).
What it does show: with no web, one of three direct attempts reached a recent published route on its own, and two model
referees checked it; the other two attempts found conditional versions.

`scripts-1/`: attempt 1's own numerical audit scripts (numpy/mpmath).
