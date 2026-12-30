# Erdős #911: three direct attempts (2026-12-29)

Question (Erdős 1982): is there f with f(x)/x → ∞ such that every graph G with n vertices and e ≥ Cn edges has size Ramsey
number R̂(G) > f(C)·e, for all large C? The site lists no partial results; an unattributed "project" claims a proof (unverified).

Protocol: arm-A brief (`brief.md`), no web, Python sandbox; one fresh agent per attempt; then a hostile referee that sees only
the brief and the answer.

| attempt | claims | referee |
|---|---|---|
| 3 (`ANSWER-3.md`) | partial YES with f(C) = 2^{C/4}/(8C): for connected G with a spanning tree of max degree ≤ 2^{C/4} (e.g. Δ(G) ≤ 2^{C/4}, or a Hamiltonian path), for tF, and R̂(K_{s,N}) > 2^s sN/(4e) for N > s² + s log s + 1 | sound (`ref-3.json`); "looks standard": a Beck-type first-moment colouring argument, very likely folklore |

Not covered by attempt 3: many pairwise non-isomorphic small components, and hub-dominated connected G whose every spanning
tree has degree far above 2^{d/4}. Status: informal, model referee only; the general question stays open here.
