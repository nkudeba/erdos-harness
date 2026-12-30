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

Status: **informal.** Checked by two model referees only: not Lean, not a human. Prior art: see `PRIOR-ART.md` (an
unrefereed Jan 2026 preprint, preprints.org 202601.0875, claims an unconditional lower bound of the same order by another
route). Not new until that check is done and a human has read it.

`scripts-1/`: attempt 1's own numerical audit scripts (numpy/mpmath).
