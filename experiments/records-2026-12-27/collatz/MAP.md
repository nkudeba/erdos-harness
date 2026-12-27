# Collatz (3x+1): frontier map, 27 December 2026

Written in the engine's format (KNOWN, BARRIERS, CORE, TARGETS). "Peer-reviewed" means published in a journal. Everything
marked **[2026 claim]** is self-published (Zenodo, GitHub, rStation, ProofAtlas, arXiv preprint), mostly AI-assisted, and
was **not** checked by us unless REPORT.md says so. Searches behind this map are listed in REPORT.md, section "Prior art".

Notation: T(n) = n/2 (n even), (3n+1)/2 (n odd); alpha = log2 3; pi_a(x) = #{n <= x : the T-orbit of n contains a}.

## KNOWN

**Almost all orbits (density methods).**
- Terras 1976, Everett 1977: almost every n (natural density 1) has a finite stopping time (some iterate falls below n).
- Allouche 1979, Korec 1994: almost every n has an iterate below n^theta, for every theta > log 3 / log 4 = 0.7925.
- Tao 2019 (Forum Math. Pi 2022): for any f(N) -> infinity, almost every N (logarithmic density) has an iterate below f(N).

**Predecessor counts, pi_a(x) >= x^gamma for a not divisible by 3, x large.**
- Crandall 1978 (some gamma > 0), Sander 1990 (0.25), Krasikov 1989 (3/7, difference inequalities mod 9), Wirsching (0.48, mod 27),
  Applegate–Lagarias 1995 (0.643 by Krasikov inequalities with LP; 0.81 by tree search), Krasikov–Lagarias, Acta Arith. 109 (2003):
  **0.84**, from a feasible point of the linear program LP^NT_11(lambda) at lambda = 1.7922310 (Theorem 2.2: a feasible point at
  lambda gives pi_a(x) >> x^(log2 lambda)). Their Table 2 lists lambda_k for k = 2..11. They hope lambda_k -> 2 (that gives x^(1-eps)).

**Verification of convergence.** Oliveira e Silva (~2^62.3), Barina 2021 (2^68), **Barina 2025 (all n < 2^71)**, J. Supercomput. 81.
Angeltveit, arXiv:2602.10466 (Feb 2026): an algorithm 50-100x faster; verified to 2^60 on one GPU; projects 2^75-2^77 as feasible with
Barina-scale resources; not yet done.

**Cycles.**
- Steiner 1977 (no 1-cycle), Simons 2005 (no 2-cycle), Simons–de Weger 2005 (no m-cycle, m <= 68), Hercher, J. Integer Seq. 26 (2023)
  (no m-cycle, m <= 91; corrigendum 14 June 2026). m = number of local minima.
- Length: a cycle with K odd elements and period N has alpha < N/K < alpha + log2(1 + 1/(3 X0)) when all n <= X0 converge, so (K, N) is
  the simplest fraction in a shrinking interval (Eliahou 1993: period >= 17,087,915 from X0 = 2^40). Hercher's Theorem 27 improves the
  interval by the factor 3/4; his Corollary 29 (five weeks of computer search) shows X0 >= 3*2^69 suffices for K >= 1.375e11.
  With Barina's 2^71: **K >= 137,528,045,312, period >= 217,976,794,617 (T), 355,504,839,929 (3n+1 steps)**: the best value in print
  (Wikipedia "as of 2025"). Angeltveit: 2^75 plus Hercher's techniques would give 2,302,268,119,908.
  We recomputed this whole ladder from one exact ruler (REPORT.md, part A).

**Undecidability.** Conway 1972: generalized Collatz maps (FRACTRAN) are Turing-complete, so their halting question is undecidable;
Kurtz–Simon 2007: the generalized "every orbit reaches 1" question is Pi^0_2-complete. Any proof must use arithmetic special to 3x+1.

**Structure.** 3-adic and 2-adic conjugacies (Lagarias 1985, Bernstein–Lagarias 1996); the parity-vector bijection mod 2^k (Terras);
3x-1 and 5x+1 have nontrivial cycles (and 5x+1 probably divergent orbits): a correct argument must fail for them.

## 2026 claims (not peer-reviewed; read from their pages, not checked unless REPORT.md says so)

**Predecessor density** (this line moved past every x^gamma target in 2026):
- [2026 claim] Mazur, ProofAtlas, manuscript v2.1 of 6 Sep 2026, "Positive-density Collatz convergence in logarithmic time": explicit
  c > 0 and X0 such that for every X >= X0 at least cX integers n < X reach **1** within 10.46 ln n steps. Listed as "Lean formalization
  checked, acceptance review open". This alone settles pi_1(x) >> x, i.e. every exponent target below 1.
- [2026 claim] Mazur, ProofAtlas, "Natural-density Collatz descent in logarithmic time" (density-one descent within 436 log N steps,
  accepted there, Lean checked); a Lean formalization of Tao's almost-bounded orbits (397 files, 124k lines); a power-saving bound for
  logarithmic-time descent.
- [2026 claim] Mazur, ProofAtlas, 6 Sep 2026 ("Positive lower density of Collatz predecessors"; Codex-assisted): for every a > 0 with
  3 not dividing a, at least c(a) X starts below X reach a, for X >= X0(a). Lean 4, page reports no sorry and the standard axioms;
  "not a cold rebuild and not an independent LeanChecker run". Constants not effective. Supporting result on the same page: a counterexample
  would force the non-convergent starts to have positive lower density, so **density-one convergence would imply the conjecture**.
- [2026 claim] Mazur, ProofAtlas: "Certified x^0.90 lower bounds" (LP level 18; Lean with two `native_decide` checks per instance).
- [2026 claim] rStation r/collatz, paper 10 v2 (21 Oct): a uniform pi_a(x) >= c x / a, conditional on an averaged joint 3-adic mixing
  estimate (J) taken from rStation papers 5 and 6, which use Tao's estimates. Paper 14 v3 (22 Oct): lambda_k for k = 11..18 (Table 1),
  integer certificates; pi_a(x) >= (x/a)^0.90327 / 6417; lambda_k -> 2 with 2 - lambda_k = O(1/k), conditional.
- [2026 claim] Daley k = 23 (0.9295, as cited); dpalmqvist/kollatz (GitHub, RESULTS.md read): certified 0.9251 at k = 22, two-sided
  brackets of width 2e-5 to 3e-4 for k <= 22, explicit bounded-spread bounds such as pi_a(x) >= (x/a)^0.8480/77.41 for all x >= a,
  Lean-checked k = 18-20; msharpe248/collatz (k = 17, as cited there);
  seshubonam (GitHub; Zenodo 25542528, 25577054, 23 Dec): k = 24, 0.9333; Müller (Zenodo 21643795): 0.937 at depth 25;
  Allikvere (depth 20), Liñán Reyes, Ni–Yang ("3-adic limit"), "Lean 4 formalisation: asymptotics of the Krasikov–Lagarias constants" (10 Dec).
- [2026 claim, found in the final search] "Two-sided Exact Certificates for the Krasikov–Lagarias Systems" (Zenodo 25252515, 15 Dec;
  datasets 25101833 and 25163458, about 60 GB of certificates): 0.9151 <= beta*_20 <= 0.9152 at level 20, continuous exclusion over
  [0.9152, 1] **without assuming monotonicity in lambda**, checker soundness proved in Lean (the arrays themselves not kernel-evaluated).
  Our caveat about non-monotonicity (REPORT.md, Part B) is handled there by interval certificates.
- [2026 claim, found in the final search] "A proof of the Applegate-Lagarias Conjecture A and the 3x+1 growth exponent conjecture" (Zenodo
  23025918, 29 Sep): pi_a(x) >= c_a x for **every** a not divisible by 3, negative a included (via the 3x-1 map), hence
  log pi_a(x)/log x -> 1. It rests on Mazur's positive-density theorem. The whole argument is said to be formalized in Lean and replayed
  by the kernel. Abstract only read.
- [2026 claim, found in the final search] "Explicit Collatz predecessor bounds and inverse paths" (Zenodo 25600855, 24 Dec, R130): explicit
  onset Q = 2^764137 and density 1/(2^425280 B) for first entry into every odd b <= B prime to 3, within 3.476 log(n/B) accelerated
  steps. Dual-kernel replay (leanchecker 15 h, nanoda) reported. **This takes T6** (effective constants), with astronomically weak values.
- [2026 claim] Zenodo 24143728 (11 Nov): uniform linear predecessor counts for every target prime to 3, and >> X^0.8968 convergent starts
  with stopping time >= 7.65 log n (exact C++ verifier, Lean for 56 of 60 assertions). Abstract only read.

**Cycles:**
- [2026 claim] Gu (Zenodo 25225225, 15 Dec, v6): every nontrivial cycle has at least **170 local minima**.
- [2026 claim] seshubonam (23 Dec): no m-cycle for m <= 136; **period >= 13,982,847,799,782 (3n+1 steps), K >= 5,409,303,924,479**
  by a "Syracuse-wave rotating-cut theorem"; Zenodo 25670625 ("A rotating-cut method and a new lower bound for the length of Collatz
  cycles", 26 Dec) and 25671542 ("Certificates for 224 runs of equal halving counts", 27 Dec). Their K is exactly a rung of the
  continued-fraction ladder (rung 6 after 2.30T: 890,638,885,193 + 6 * 753,110,839,881), which our ruler confirms is consistent.
- [2026 claim] Levchenko, Zenodo 25670625 (v3 = document v1.4, 26 Dec; code at Zenodo 25588935): rotating cut on x - 2 plus Bonam's
  variable stopping rule, floor 2^71: **K >= 11,571,718,688,839 odd terms, N >= 18,340,740,190,704 (T), 29,912,458,879,543 (3n+1 steps)**.
  The finite run and the 2^71 floor are external inputs; Lean 4.19 checks the deduction from them. This is the largest claim we found.
  Our ruler: the pair (K, N) is Diophantine-possible (N = ceil(K alpha), N - K alpha = 1.9e-14 < K delta(2^71) = 2.4e-9).
- [2026 claim] Many December 2026 Zenodo preprints on runs of unit valuations inside hypothetical cycles; "A Farey mediant refinement of
  the Diophantine lower bound on Collatz cycle lengths" (Sep); "Transcendental lower bounds on the cycle length" (Jul). Not read.

## BARRIERS (why each method stops)

1. **Density methods** (Terras, Korec, Tao) control the exceptional set in (log) density only. They cannot exclude one bad orbit, and any
   method blind to the arithmetic would also "prove" 5x+1 converges, which is false for its cycles.
2. **Krasikov–Lagarias ladder.** 3^(k-1) variables (k = 24 took ~117 GiB); lambda_k creeps up like 2 - 2.2/k; even lambda_k -> 2 gives
   only x^(1-eps), never all n. In 2026 it was overtaken: positive density was claimed by another route.
3. **Verification** costs grow with X0; a cycle-length bound moves only when X0 crosses a continued-fraction threshold
   (the rung after 355.5e9 needs X0 ~ 2^75.0 even with Hercher's 3/4; the one after 2.30T needs ~2^77.9). Each rung is a
   factor 1.6-13 in X0, i.e. years of cluster time, for a gain in the cycle length that says nothing about cycles in general.
4. **Linear forms in logarithms** (Simons–de Weger, Hercher, Gu): exclude m-cycles for m below a bound that grows slowly with X0 and
   computation; m is unbounded, so the method can never exclude all cycles.
5. **Conway**: the generalized problem is undecidable, so no argument uniform over affine maps can work.
6. **Heuristic gap**: the random-walk drift log2(3/4) < 0 is a statement about typical 2-adic digits; turning it into a statement about
   every digit string is the conjecture itself.

## CORE

Rule out, for every start, (A) a nontrivial cycle and (B) a divergent orbit. Every method above either handles almost all n or handles
bounded families (bounded n, bounded m, bounded K). If the 2026 claims (Mazur) are right, the core has an exact restatement:
the set of n that reach 1 has (upper) natural density 1. Positive density of that set, with explicit constants, is claimed; density
one is the whole conjecture. Nobody has a route from one to the other, and none of the 2026 work suggests one.

## TARGETS (typed; reach = can it be done in one focused week here; significance on the engine's 0-3 scale)

| # | type | target | reach | significance | prior art found |
|---|---|---|---|---|---|
| T1 | record | KL exponent beyond depth 25 (gamma > 0.937) | no: > 100 GiB RAM, cluster | 0 (moot: pi_1(x) >> x with explicit constants is claimed, Lean-checked) | rStation, dpalmqvist, Daley, seshubonam, Müller, Mazur |
| T2 | audit (record) | independent exact re-certification of lambda_k, k <= 16 (+ numerical 17-18) against KL 2003 Table 2 and rStation Table 1 | yes, hours | 0 as mathematics; catches errors in unreviewed tables | the tables; dpalmqvist/kollatz brackets (width ~5e-5, k <= 22); Zenodo 25252515 (level 20) |
| T3 | record | next cycle-length rung, K >= 890,638,885,193 (2,302,268,119,908 steps), by verification | no: needs X0 ~ 2^75 (GPU-years) | 1 | Angeltveit (planned); exceeded by the 13.98T claim |
| T4 | audit | one exact ruler for the whole cycle-length ladder (Eliahou, Hercher's 3781*2^60 and 2836*2^60, Barina+Hercher 355.5e9, Angeltveit 2.30T, seshubonam's 13.98T rung) | yes, an hour | 0; a ruler for every future cycle-length claim | Eliahou, Hercher, Angeltveit |
| T5 | record | m-cycles beyond 170 (Gu) or 136 | perhaps a week; needs Laurent-type linear-form bounds and Hercher's machinery | 1 | Gu, seshubonam |
| T6 | explicit | effective c(a), X0(a) in Mazur's positive density | weeks; needs the Lean development | 2, but improving astronomically weak constants is 1 | Zenodo 25600855 (24 Dec): explicit, Q = 2^764137, Lean-replayed; found only in the final search |
| T7 | proof | lambda_k -> 2 unconditionally (the KL method reaches every exponent < 1) | no | 1 (moot: the growth exponent 1 is claimed by Zenodo 23025918 by another route) | rStation paper 14 (conditional) |
| T8 | audit (Lean) | check that Mazur's Lean theorem states what the page says (statement identity, independent kernel replay) | 1-2 days, needs the source downloaded (user approval) | high if a gap is found | the page itself |
| T9 | core | (A) or (B) | no | 3 | — |

We attacked T2 and T4 (REPORT.md). T3 and T1 are out of reach here.
- T6 turned out to be taken (final search).
- T8, the Lean audit of the claimed positive-density theorem and of Zenodo 23025918 built on it, is the most useful next step.
- T5 needs a week of new machinery.
